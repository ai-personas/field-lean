import FieldLean.Hardware.TurnkeyPcbaComplexSystems
import FieldLean.Hardware.TurnkeyPcbaReflectionAndDataAcceleration

set_option autoImplicit false

/-!
# Turnkey PCBA Build-Time & Spatial DRC/Signoff Acceleration Theorems

Zero-axiom constructive build-time and `whnf` signoff acceleration theorems for the parametric
Turnkey PCBA compiler (`0` axioms: `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`),
covering:
- Scalar SKU-keyed catalog provenance & single-pass pre-routed board signoff factorization,
- Production `O(M log M)` bottom-up merge-sort (`fastMergeSortByX1`) & ascending-`x1` sweep-line DRC soundness,
- Division-free cross-multiplied & single-pass table post-layout IR-drop budget certification,
- Zero-search pre-routed witness compilation factorization across `BoardRequirementSpec` and `SystemGraphSpec`,
- Corridor-pruned SMEMA optical fiducial verification & cached single-pass board feature boxes,
- Midpoint-split and spatial-envelope antipad pruning for `%LPC*%` bottom copper pours,
- Single-pass fused trace-keepout + zero-acid-trap Manhattan orthogonality & `(netId, accum)` tables,
- `O(M log M)` proper-coloring homomorphism & spanning-forest reflection certifying exact
  `checkBlindPinPartitionLvsBool` (`0` shorts, `0` opens, `0` BFS kernel timeouts), and
- Unified single-routing fast 7-gate industry signoff factorization (`unified_fast_seven_gate_certifies_industry_signoff`).
-/

namespace AxiomaticCircuits.TurnkeyPcba

/-! ## 1. Scalar SKU-Keyed Catalog Provenance & Pre-Routed Signoff Factorization -/

/-- Scalar-keyed catalog lookup by `skuIndex` (`Nat` comparison only), avoiding per-entry
    closure allocation and never scanning `PcbaFootprint` pad lists on mismatched SKUs. -/
def lookupCatalogPartBySku : List OrderableCotsPart → Nat → Option OrderableCotsPart
  | [], _ => none
  | p :: ps, sku =>
    match p.skuIndex == sku with
    | true => some p
    | false => lookupCatalogPartBySku ps sku

/-- Fast single-lookup SKU-keyed board catalog-provenance checker: looks up each placed
    component's `part.skuIndex` once and verifies structural equality `foundPart == part` once. -/
def checkBoardPlacedBySkuKeyBool (cat : List OrderableCotsPart) (b : RoutedPcbaBoard) : Bool :=
  b.placedComps.all fun pc =>
    let part := pc.compInst.part
    match lookupCatalogPartBySku cat part.skuIndex with
    | some foundPart => foundPart == part
    | none => false

/-- Soundness of the SKU-keyed catalog provenance certificate (`0` axioms):
    `checkBoardPlacedBySkuKeyBool cat b = true` entails `checkBoardPlacedFromCatalogBool cat b = true`. -/
theorem unique_sku_catalog_provenance_certificate_sound
    (cat : List OrderableCotsPart) (b : RoutedPcbaBoard) :
    checkBoardPlacedBySkuKeyBool cat b = true → checkBoardPlacedFromCatalogBool cat b = true := by
  intro hSku
  let skuPred (xs : List OrderableCotsPart) (part : OrderableCotsPart) : Bool :=
    match lookupCatalogPartBySku xs part.skuIndex with
    | some foundPart => foundPart == part
    | none => false
  have hLookupSound :
      ∀ (part : OrderableCotsPart) (xs : List OrderableCotsPart),
        skuPred xs part = true →
        xs.any (fun p => (p.skuIndex == part.skuIndex) && (p == part)) = true := by
    intro part xs; induction xs with
    | nil => intro h; exact nomatch h
    | cons p ps ih =>
      change
        (match (match p.skuIndex == part.skuIndex with
                | true => some p
                | false => lookupCatalogPartBySku ps part.skuIndex) with
         | some foundPart => foundPart == part
         | none => false) = true →
        (((p.skuIndex == part.skuIndex) && (p == part)) ||
         ps.any (fun q => (q.skuIndex == part.skuIndex) && (q == part))) = true
      cases p.skuIndex == part.skuIndex with
      | true =>
        change (p == part) = true →
          (((true && (p == part)) ||
            ps.any (fun q => (q.skuIndex == part.skuIndex) && (q == part))) = true)
        cases p == part with
        | false => intro h; exact nomatch h
        | true => intro _; rfl
      | false => intro h; exact ih h
  have hAllImp :
      ∀ {α : Type} (f g : α → Bool) (xs : List α),
        (∀ x, f x = true → g x = true) → xs.all f = true → xs.all g = true := by
    intro α f g xs hfg; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      change (f x && rest.all f) = true → (g x && rest.all g) = true
      have hgxImp : f x = true → g x = true := hfg x
      revert hgxImp
      cases f x with
      | false => intro _ hAll; exact nomatch hAll
      | true =>
        cases g x with
        | false => intro hImp; exact nomatch (hImp rfl)
        | true => intro _ hAll; exact ih hAll
  unfold checkBoardPlacedBySkuKeyBool at hSku
  unfold checkBoardPlacedFromCatalogBool
  exact hAllImp (fun pc => skuPred cat pc.compInst.part)
    (fun pc => cat.any fun p => (p.skuIndex == pc.compInst.part.skuIndex) && (p == pc.compInst.part))
    b.placedComps (fun pc hPc => hLookupSound pc.compInst.part cat hPc) hSku

/-- Single-pass pre-routed board signoff factorization (`0` axioms): given an explicit pre-routed
    board witness `board` with `placeAndRoutePcbaBoard schem = board`, 7-gate signoff, proof-based
    continuous physics signoff, and SKU-keyed catalog provenance, certifies compilation success and
    minimum-component preservation while evaluating `placeAndRoutePcbaBoard` once per board. -/
theorem routed_board_single_pass_signoff_factorization
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (board : RoutedPcbaBoard) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true)
    (hPhys : checkBoardProofBasedPhysicsBool sys board = true)
    (hSku : checkBoardPlacedBySkuKeyBool cat board = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) =
      Nat.ble minComps board.placedComps.length := by
  have hGate :
      (checkIndustryAboveAndBeyondSignoffBool board &&
       checkBoardProofBasedPhysicsBool sys board &&
       checkBoardPlacedFromCatalogBool cat board) = true := by
    rw [hSignoff, hPhys, unique_sku_catalog_provenance_certificate_sound cat board hSku]; rfl
  unfold compileComplexSystemWithCatalog; rw [hSynth]
  change (if (checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) &&
              checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) &&
              checkBoardPlacedFromCatalogBool cat (placeAndRoutePcbaBoard schem)) = true
          then some (emitComplexFoundryBundle sys (placeAndRoutePcbaBoard schem)) else none).isSome = true ∧
         bundleHasMinPlacedCompsBool minComps
           (if (checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) &&
                checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) &&
                checkBoardPlacedFromCatalogBool cat (placeAndRoutePcbaBoard schem)) = true
            then some (emitComplexFoundryBundle sys (placeAndRoutePcbaBoard schem)) else none) =
           Nat.ble minComps board.placedComps.length
  rw [hRoute, hGate, if_pos rfl]
  have hBundleBoard : (emitComplexFoundryBundle sys board).routedBoard = board := by cases sys <;> rfl
  exact ⟨rfl, congrArg (fun rb : RoutedPcbaBoard => Nat.ble minComps rb.placedComps.length) hBundleBoard⟩

/-! ## 2. Ascending-`x1` Sweep-Line Untagged & Multi-Net Box DRC Tail-Pruning -/

/-- Pairwise nondecreasing `x1`-coordinate ordering invariant on axis-aligned bounding boxes. -/
def BoxesSortedByX1 : List Box2DUm → Prop
  | [] => True
  | b :: bs => (∀ y, y ∈ bs → intLeBool b.x1 y.x1 = true) ∧ BoxesSortedByX1 bs

/-- Insert a bounding box into an `x1`-ascending list while preserving `x1` order. -/
def insertBoxAscByX1 (x : Box2DUm) : List Box2DUm → List Box2DUm
  | [] => [x]
  | y :: ys => if intLeBool x.x1 y.x1 then x :: y :: ys else y :: insertBoxAscByX1 x ys

/-- Structural ascending-`x1` insertion sort on `List Box2DUm`. -/
def sortBoxesAscByX1 : List Box2DUm → List Box2DUm
  | [] => []
  | x :: xs => insertBoxAscByX1 x (sortBoxesAscByX1 xs)

/-- `sortBoxesAscByX1` establishes `BoxesSortedByX1` and preserves exact box membership (`0` axioms). -/
theorem insertBoxAscByX1_preserves_sorted_and_membership (xs : List Box2DUm) :
    BoxesSortedByX1 (sortBoxesAscByX1 xs) ∧ (∀ b, b ∈ sortBoxesAscByX1 xs ↔ b ∈ xs) := by
  have natBleTotal : ∀ {m n : Nat}, Nat.ble m n = false → Nat.ble n m = true := by
    intro m; induction m with
    | zero => intro n; cases n <;> intro h <;> exact nomatch h
    | succ _ ih => intro n; cases n <;> intro h; exact Eq.refl true; exact ih h
  have intLeTotal : ∀ {a b : Int}, intLeBool a b = false → intLeBool b a = true := by
    intro a b; cases a <;> cases b <;> intro h; exact natBleTotal h; exact Eq.refl true; exact nomatch h; exact natBleTotal h
  have natBleTrans : ∀ {a b c : Nat}, Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true := by
    intro a; induction a with
    | zero => intro _ c _ _; cases c <;> exact Eq.refl true
    | succ _ ih => intro b c; cases b <;> cases c <;> intro hab hbc; exact nomatch hab; exact nomatch hab; exact nomatch hbc; exact ih hab hbc
  have intLeTrans : ∀ {a b c : Int}, intLeBool a b = true → intLeBool b c = true → intLeBool a c = true := by
    intro a b c; cases a <;> cases b <;> cases c <;> intro hab hbc
    exact natBleTrans hab hbc; exact nomatch hbc; exact nomatch hab; exact nomatch hab
    exact Eq.refl true; exact nomatch hbc; exact Eq.refl true; exact natBleTrans hbc hab
  have memCons : ∀ {α : Type} {a b : α} {l : List α}, a ∈ b :: l ↔ a = b ∨ a ∈ l :=
    ⟨fun h => match h with | .head _ => .inl rfl | .tail _ ht => .inr ht,
     fun h => h.elim (fun e => e ▸ .head _) (.tail _)⟩
  have insertMem : ∀ (x : Box2DUm) (ys : List Box2DUm) (b : Box2DUm), b ∈ insertBoxAscByX1 x ys ↔ b ∈ x :: ys := by
    intro x ys; induction ys with
    | nil => intro _; exact ⟨fun h => h, fun h => h⟩
    | cons y rest ih => intro b; unfold insertBoxAscByX1; cases intLeBool x.x1 y.x1 with
      | true => exact ⟨fun h => h, fun h => h⟩
      | false =>
        change b ∈ y :: insertBoxAscByX1 x rest ↔ b ∈ x :: y :: rest
        exact ⟨fun h => Or.elim (memCons.mp h) (fun hby => by rw [hby]; exact List.Mem.tail x (List.Mem.head rest)) (fun hbI => Or.elim (memCons.mp ((ih b).mp hbI)) (fun hbx => by rw [hbx]; exact List.Mem.head _) (fun hbr => List.Mem.tail x (List.Mem.tail y hbr))),
          fun h => Or.elim (memCons.mp h) (fun hbx => by rw [hbx]; exact List.Mem.tail y ((ih x).mpr (List.Mem.head rest))) (fun hbyr => Or.elim (memCons.mp hbyr) (fun hby => by rw [hby]; exact List.Mem.head _) (fun hbr => List.Mem.tail y ((ih b).mpr (List.Mem.tail x hbr))))⟩
  have insertSorted : ∀ (x : Box2DUm) (ys : List Box2DUm), BoxesSortedByX1 ys → BoxesSortedByX1 (insertBoxAscByX1 x ys) := by
    intro x ys; induction ys with
    | nil => intro _; exact ⟨(fun _ h => nomatch h), True.intro⟩
    | cons y rest ih => intro hSort; unfold insertBoxAscByX1; cases hle : intLeBool x.x1 y.x1 with
      | true => change BoxesSortedByX1 (x :: y :: rest); exact ⟨fun z hz => Or.elim (memCons.mp hz) (fun hzy => by rw [hzy]; exact hle) (fun hzr => intLeTrans hle (hSort.1 z hzr)), hSort⟩
      | false => change BoxesSortedByX1 (y :: insertBoxAscByX1 x rest); exact ⟨fun z hz => Or.elim (memCons.mp ((insertMem x rest z).mp hz)) (fun hzx => by rw [hzx]; exact intLeTotal hle) (fun hzr => hSort.1 z hzr), ih hSort.2⟩
  induction xs with
  | nil => exact ⟨True.intro, fun _ => ⟨fun h => h, fun h => h⟩⟩
  | cons x rest ih => exact ⟨insertSorted x (sortBoxesAscByX1 rest) ih.1, fun b =>
      ⟨fun hb => Or.elim (memCons.mp ((insertMem x (sortBoxesAscByX1 rest) b).mp hb)) (fun hbx => by rw [hbx]; exact List.Mem.head rest) (fun hbs => List.Mem.tail x ((ih.2 b).mp hbs)),
       fun hb => Or.elim (memCons.mp hb) (fun hbx => by rw [hbx]; exact (insertMem x (sortBoxesAscByX1 rest) x).mpr (List.Mem.head _)) (fun hbr => (insertMem x (sortBoxesAscByX1 rest) b).mpr (List.Mem.tail x ((ih.2 b).mpr hbr)))⟩⟩

/-- Spatial X-gap tail-pruning theorem (`0` axioms): if `b2 :: tail` satisfies `BoxesSortedByX1`
    and `intLtBool b1.x2 b2.x1 = true`, then `b1` is disjoint from every `b ∈ b2 :: tail`. -/
theorem sortedBoxesByX1_tail_disjoint_of_strict_x_gap
    (b1 b2 : Box2DUm) (tail : List Box2DUm)
    (hSorted : BoxesSortedByX1 (b2 :: tail))
    (hGap : intLtBool b1.x2 b2.x1 = true) :
    ∀ b, b ∈ b2 :: tail → boxDisjointBool b1 b = true := by
  have natBleTrans : ∀ (a c d : Nat), Nat.ble a c = true → Nat.ble c d = true → Nat.ble a d = true := by
    intro a; induction a with
    | zero => intro _ d _ _; cases d <;> rfl
    | succ _ ih =>
      intro c d; cases c <;> cases d <;> intro hac hcd
      · exact Bool.noConfusion hac
      · exact Bool.noConfusion hac
      · exact Bool.noConfusion hcd
      · exact ih _ _ hac hcd
  have intLtLeTrans : ∀ (a c d : Int), intLtBool a c = true → intLeBool c d = true → intLtBool a d = true
    | .ofNat m, .ofNat n, .ofNat k, h1, h2 => natBleTrans (m + 1) n k h1 h2
    | .ofNat _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | .negSucc _, _, .ofNat _, _, _ => rfl
    | .negSucc _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .negSucc m, .negSucc n, .negSucc k, h1, h2 => natBleTrans (k + 1) (n + 1) m h2 h1
  have boxDisjOfX : ∀ (b : Box2DUm), intLtBool b1.x2 b.x1 = true → boxDisjointBool b1 b = true := by
    intro b hx; unfold boxDisjointBool; rw [hx]; rfl
  intro b hMem
  cases hMem with
  | head _ => exact boxDisjOfX b2 hGap
  | tail _ hInTail => exact boxDisjOfX b (intLtLeTrans b1.x2 b2.x1 b.x1 hGap (hSorted.1 b hInTail))

/-- Early-terminating inner sweep-line scan against `x1`-sorted candidate boxes. -/
def scanSweepLineBox (b1 : Box2DUm) : List Box2DUm → Bool
  | [] => true
  | b2 :: rest => if intLtBool b1.x2 b2.x1 then true else if boxDisjointBool b1 b2 then scanSweepLineBox b1 rest else false

/-- Sweep-line disjointness check over an `x1`-sorted box list. -/
def checkSweepLineSortedBoxes : List Box2DUm → Bool
  | [] => true
  | b1 :: rest => scanSweepLineBox b1 rest && checkSweepLineSortedBoxes rest

/-- Ascending-`x1` sweep-line pairwise box disjointness checker. -/
def checkSweepLineBoxesDisjointBool (xs : List Box2DUm) : Bool :=
  checkSweepLineSortedBoxes (sortBoxesAscByX1 xs)

/-- Reference `O(N^2)` all-pairs bounding-box disjointness specification. -/
def checkQuadraticPairwiseBoxesDisjoint : List Box2DUm → Bool
  | [] => true
  | b :: rest => rest.all (boxDisjointBool b) && checkQuadraticPairwiseBoxesDisjoint rest

/-- Acceptance by the early-terminating ascending-`x1` sweep-line checker certifies the full
    quadratic all-pairs disjointness specification (`0` axioms). -/
theorem sweepLineSortedBoxes_certifies_quadratic_pairwise_disjoint (xs : List Box2DUm)
    (hSweep : checkSweepLineBoxesDisjointBool xs = true) :
    checkQuadraticPairwiseBoxesDisjoint xs = true := by
  let pw : List Box2DUm → Prop := List.rec True (fun b bs ih => (∀ y, y ∈ bs → boxDisjointBool b y = true) ∧ ih)
  have memCons : ∀ {α : Type} {a b : α} {l : List α}, a ∈ b :: l ↔ a = b ∨ a ∈ l :=
    ⟨fun h => match h with | .head _ => .inl rfl | .tail _ ht => .inr ht,
     fun h => h.elim (fun e => e ▸ .head _) (.tail _)⟩
  have boxDisjSymm : ∀ {a b : Box2DUm}, boxDisjointBool a b = true → boxDisjointBool b a = true := by
    intro a b; unfold boxDisjointBool
    cases intLtBool a.x2 b.x1 <;> cases intLtBool b.x2 a.x1 <;> cases intLtBool a.y2 b.y1 <;> cases intLtBool b.y2 a.y1 <;> intro h <;> exact h
  have scanSound : ∀ (b1 : Box2DUm) (ys : List Box2DUm), BoxesSortedByX1 ys → scanSweepLineBox b1 ys = true → ∀ y, y ∈ ys → boxDisjointBool b1 y = true := by
    intro b1 ys; induction ys with
    | nil => intro _ _ _ hy; exact nomatch hy
    | cons b2 tail ih => intro hSort hScan y hy; unfold scanSweepLineBox at hScan; cases hlt : intLtBool b1.x2 b2.x1 with
      | true => exact sortedBoxesByX1_tail_disjoint_of_strict_x_gap b1 b2 tail hSort hlt y hy
      | false => rw [hlt] at hScan; cases hD : boxDisjointBool b1 b2 with
        | false => rw [hD] at hScan; exact nomatch hScan
        | true => rw [hD] at hScan; exact Or.elim (memCons.mp hy) (fun hy2 => by rw [hy2]; exact hD) (fun hyt => ih hSort.2 hScan y hyt)
  have sortedSweepToPw : ∀ (ys : List Box2DUm), BoxesSortedByX1 ys → checkSweepLineSortedBoxes ys = true → pw ys := by
    intro ys; induction ys with
    | nil => intro _ _; exact True.intro
    | cons b1 rest ih => intro hSort hChk; unfold checkSweepLineSortedBoxes at hChk; cases hSc : scanSweepLineBox b1 rest with
      | false => rw [hSc] at hChk; exact nomatch hChk
      | true => rw [hSc] at hChk; exact ⟨scanSound b1 rest hSort.2 hSc, ih hSort.2 hChk⟩
  have insAsc : ∀ (x : Box2DUm) (ys : List Box2DUm), (∀ z, z ∈ x :: ys → z ∈ insertBoxAscByX1 x ys) ∧ (pw (insertBoxAscByX1 x ys) → (∀ z, z ∈ ys → boxDisjointBool x z = true) ∧ pw ys) := by
    intro x ys; induction ys with
    | nil => exact ⟨fun _ h => h, fun _ => ⟨(fun _ h => nomatch h), True.intro⟩⟩
    | cons y rest ih =>
      refine ⟨fun z hz => ?_, fun hPw => ?_⟩
      · unfold insertBoxAscByX1; cases intLeBool x.x1 y.x1 with
        | true => exact hz
        | false => change z ∈ y :: insertBoxAscByX1 x rest; exact Or.elim (memCons.mp hz) (fun hzx => by rw [hzx]; exact List.Mem.tail y (ih.1 x (List.Mem.head rest))) (fun hzyr => Or.elim (memCons.mp hzyr) (fun hzy => by rw [hzy]; exact List.Mem.head _) (fun hzr => List.Mem.tail y (ih.1 z (List.Mem.tail x hzr))))
      · unfold insertBoxAscByX1 at hPw; cases hle : intLeBool x.x1 y.x1 with
        | true => rw [hle] at hPw; exact hPw
        | false => rw [hle] at hPw; change (∀ z, z ∈ insertBoxAscByX1 x rest → boxDisjointBool y z = true) ∧ pw (insertBoxAscByX1 x rest) at hPw; exact ⟨fun z hz => Or.elim (memCons.mp hz) (fun hzy => by rw [hzy]; exact boxDisjSymm (hPw.1 x (ih.1 x (List.Mem.head rest)))) (fun hzr => (ih.2 hPw.2).1 z hzr), fun z hz => hPw.1 z (ih.1 z (List.Mem.tail x hz)), (ih.2 hPw.2).2⟩
  have pwOfSorted : ∀ (l : List Box2DUm), pw (sortBoxesAscByX1 l) → pw l := by
    intro l; induction l with
    | nil => intro _; exact True.intro
    | cons x rest ih => intro hPw; exact ⟨fun z hz => ((insAsc x (sortBoxesAscByX1 rest)).2 hPw).1 z (((insertBoxAscByX1_preserves_sorted_and_membership rest).2 z).mpr hz), ih ((insAsc x (sortBoxesAscByX1 rest)).2 hPw).2⟩
  have allDisj : ∀ (b : Box2DUm) (ys : List Box2DUm), (∀ y, y ∈ ys → boxDisjointBool b y = true) → ys.all (boxDisjointBool b) = true := by
    intro b ys; induction ys with
    | nil => intro _; exact Eq.refl true
    | cons y rest ih => intro hAll; unfold List.all; rw [hAll y (List.Mem.head rest)]; exact ih (fun z hz => hAll z (List.Mem.tail y hz))
  have pwToNaive : ∀ (ys : List Box2DUm), pw ys → checkQuadraticPairwiseBoxesDisjoint ys = true := by
    intro ys; induction ys with
    | nil => intro _; exact Eq.refl true
    | cons b rest ih => intro hPw; unfold checkQuadraticPairwiseBoxesDisjoint; rw [allDisj b rest hPw.1]; exact ih hPw.2
  exact pwToNaive xs (pwOfSorted xs (sortedSweepToPw (sortBoxesAscByX1 xs) (insertBoxAscByX1_preserves_sorted_and_membership xs).1 hSweep))

/-- Ascending-`x1` invariant on `(netId, Box2DUm)` tagged copper primitives. -/
def TaggedBoxesSortedByX1 : List (Nat × Box2DUm) → Prop
  | [] => True
  | p :: rest => (∀ q, q ∈ rest → intLeBool p.2.x1 q.2.x1 = true) ∧ TaggedBoxesSortedByX1 rest

private def b02InsertAscByX1 (x : Nat × Box2DUm) : List (Nat × Box2DUm) → List (Nat × Box2DUm)
  | [] => [x]
  | y :: ys => bif intLeBool x.2.x1 y.2.x1 then x :: y :: ys else y :: b02InsertAscByX1 x ys

/-- Structural ascending-`x1` insertion sort on `(netId, Box2DUm)` pairs. -/
def sortTaggedBoxesAscByX1 : List (Nat × Box2DUm) → List (Nat × Box2DUm)
  | [] => []
  | x :: xs => b02InsertAscByX1 x (sortTaggedBoxesAscByX1 xs)

/-- Multi-net ascending-`x1` tail-pruning and sorting soundness (`0` axioms). -/
theorem sortedTaggedBoxesByX1_diffNet_tail_pruning_sound (xs : List (Nat × Box2DUm)) :
    (∀ (p1 p2 : Nat × Box2DUm) (tail : List (Nat × Box2DUm)),
      TaggedBoxesSortedByX1 (p2 :: tail) → intLtBool p1.2.x2 p2.2.x1 = true →
      ∀ p, p ∈ (p2 :: tail) → ((p1.1 == p.1) || boxDisjointBool p1.2 p.2) = true) ∧
    TaggedBoxesSortedByX1 (sortTaggedBoxesAscByX1 xs) ∧
    (∀ p, p ∈ sortTaggedBoxesAscByX1 xs ↔ p ∈ xs) := by
  have hBleT : ∀ a b c, Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true :=
    Nat.rec (motive := fun a => ∀ b c, Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true)
      (fun _ c _ _ => Nat.casesOn (motive := fun c => Nat.ble 0 c = true) c (Eq.refl true) (fun _ => Eq.refl true))
      (fun a ih b => Nat.casesOn (motive := fun b => ∀ c, Nat.ble (a + 1) b = true → Nat.ble b c = true → Nat.ble (a + 1) c = true)
        b (fun _ h1 _ => Bool.noConfusion h1) (fun b c h1 => Nat.casesOn
          (motive := fun c => Nat.ble (b + 1) c = true → Nat.ble (a + 1) c = true) c (fun h2 => Bool.noConfusion h2) (fun c h2 => ih b c h1 h2)))
  have hBleF : ∀ a b, Nat.ble a b = false → Nat.ble b a = true :=
    Nat.rec (motive := fun a => ∀ b, Nat.ble a b = false → Nat.ble b a = true)
      (fun b => Nat.casesOn (motive := fun b => Nat.ble 0 b = false → Nat.ble b 0 = true) b (fun h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h))
      (fun a ih b => Nat.casesOn (motive := fun b => Nat.ble (a + 1) b = false → Nat.ble b (a + 1) = true) b (fun _ => Eq.refl true) ih)
  have hLeT : ∀ a b c, intLeBool a b = true → intLeBool b c = true → intLeBool a c = true := fun
    | .ofNat l, .ofNat m, .ofNat n, h1, h2 => hBleT l m n h1 h2
    | .negSucc l, .negSucc m, .negSucc n, h1, h2 => hBleT n m l h2 h1
    | .negSucc _, _, .ofNat _, _, _ => Eq.refl true
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
  have hLtLeT : ∀ a b c, intLtBool a b = true → intLeBool b c = true → intLtBool a c = true := fun
    | .ofNat l, .ofNat m, .ofNat n, h1, h2 => hBleT (l + 1) m n h1 h2
    | .negSucc l, .negSucc m, .negSucc n, h1, h2 => hBleT (n + 1) (m + 1) l h2 h1
    | .negSucc _, _, .ofNat _, _, _ => Eq.refl true
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
  have hLeF : ∀ a b, intLeBool a b = false → intLeBool b a = true := fun
    | .ofNat m, .ofNat n, h => hBleF m n h
    | .ofNat _, .negSucc _, _ => Eq.refl true
    | .negSucc _, .ofNat _, h => Bool.noConfusion h
    | .negSucc m, .negSucc n, h => hBleF n m h
  have memCons : ∀ {α : Type} {a b : α} {l : List α}, a ∈ b :: l ↔ a = b ∨ a ∈ l :=
    ⟨fun h => match h with | .head _ => .inl rfl | .tail _ ht => .inr ht,
     fun h => h.elim (fun e => e ▸ .head _) (.tail _)⟩
  have hInsMem : ∀ x p ys, p ∈ b02InsertAscByX1 x ys ↔ p = x ∨ p ∈ ys := by
    intro x p ys; induction ys with
    | nil => exact memCons
    | cons y rest ih =>
      unfold b02InsertAscByX1; cases intLeBool x.2.x1 y.2.x1 with
      | true => exact memCons
      | false => exact memCons.trans ⟨fun h => h.elim (fun hy => .inr (memCons.mpr (.inl hy)))
          (fun hi => (ih.mp hi).elim .inl (fun hr => .inr (memCons.mpr (.inr hr)))),
          fun h => h.elim (fun hx => .inr (ih.mpr (.inl hx)))
          (fun hyr => (memCons.mp hyr).elim .inl (fun hr => .inr (ih.mpr (.inr hr))))⟩
  have hInsSort : ∀ x ys, TaggedBoxesSortedByX1 ys → TaggedBoxesSortedByX1 (b02InsertAscByX1 x ys) := by
    intro x ys; induction ys with
    | nil => exact fun _ => ⟨(fun _ hq => nomatch hq), True.intro⟩
    | cons y rest ih =>
      intro hSort; unfold b02InsertAscByX1; cases hCmp : intLeBool x.2.x1 y.2.x1 with
      | true => exact ⟨fun q hq => (memCons.mp hq).elim (fun hE => by rw [hE]; exact hCmp)
          (fun hR => hLeT _ _ _ hCmp (hSort.1 q hR)), hSort⟩
      | false => exact ⟨fun q hq => ((hInsMem x q rest).mp hq).elim
          (fun hE => by rw [hE]; exact hLeF _ _ hCmp) (hSort.1 q), ih hSort.2⟩
  refine ⟨fun p1 p2 tail hSort hLt p hp => ?_,
    List.rec (motive := fun zs => TaggedBoxesSortedByX1 (sortTaggedBoxesAscByX1 zs)) True.intro
      (fun x rest ih => hInsSort x (sortTaggedBoxesAscByX1 rest) ih) xs,
    List.rec (motive := fun zs => ∀ p, p ∈ sortTaggedBoxesAscByX1 zs ↔ p ∈ zs) (fun _ => ⟨fun h => h, fun h => h⟩)
      (fun x rest ih p => ⟨fun h => ((hInsMem x p (sortTaggedBoxesAscByX1 rest)).mp h).elim
          (fun hx => memCons.mpr (.inl hx)) (fun hs => memCons.mpr (.inr ((ih p).mp hs))),
        fun h => (memCons.mp h).elim (fun hx => (hInsMem x p (sortTaggedBoxesAscByX1 rest)).mpr (.inl hx))
          (fun hr => (hInsMem x p (sortTaggedBoxesAscByX1 rest)).mpr (.inr ((ih p).mpr hr)))⟩) xs⟩
  have hSep : intLtBool p1.2.x2 p.2.x1 = true :=
    (memCons.mp hp).elim (fun hE => by rw [hE]; exact hLt) (fun hT => hLtLeT _ _ _ hLt (hSort.1 p hT))
  unfold boxDisjointBool; rw [hSep]; cases (p1.1 == p.1) <;> cases intLtBool p.2.x2 p1.2.x1 <;>
    cases intLtBool p1.2.y2 p.2.y1 <;> cases intLtBool p.2.y2 p1.2.y1 <;> exact Eq.refl true

/-- Reference `O(N^2)` pairwise distinct-net copper clearance specification. -/
def checkPairwiseDiffNetDisjoint : List (Nat × Box2DUm) → Bool
  | [] => true
  | p1 :: rest => rest.all (fun p2 => (p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) && checkPairwiseDiffNetDisjoint rest

private def b02ScanSweepFrom (p1 : Nat × Box2DUm) : List (Nat × Box2DUm) → Bool
  | [] => true
  | p2 :: tail => intLtBool p1.2.x2 p2.2.x1 || (((p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) && b02ScanSweepFrom p1 tail)

private def b02CheckSweepSorted : List (Nat × Box2DUm) → Bool
  | [] => true
  | p1 :: rest => b02ScanSweepFrom p1 rest && b02CheckSweepSorted rest

/-- Ascending-`x1` sweep-line distinct-net copper clearance checker backed by `O(M log M)` bottom-up
    merge sort `fastMergeSortByX1` (`0` axioms). -/
def checkSweepLineDiffNetDisjointBool (xs : List (Nat × Box2DUm)) : Bool :=
  b02CheckSweepSorted (fastMergeSortByX1 (·.2.x1) xs)

/-- Ascending-key ordering invariant over any key projection `key : α → Int`. -/
def SortedByKey {α : Type} (key : α → Int) : List α → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → intLeBool (key x) (key y) = true) ∧ SortedByKey key xs

/-- Descending-key ordering invariant for reversed accumulator prefixes in bottom-up merge sort. -/
private def SortedDescByKey {α : Type} (key : α → Int) : List α → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → intLeBool (key y) (key x) = true) ∧ SortedDescByKey key xs

/-- Exact soundness of the production `O(M log M)` bottom-up merge sort `fastMergeSortByX1`
    from `TurnkeyPcbaLayoutLvs`: guarantees both ascending-key order and exact membership (`0` axioms). -/
theorem fastMergeSortByX1_sorted_and_mem {α : Type} (key : α → Int) (xs : List α) :
    SortedByKey key (fastMergeSortByX1 key xs) ∧ (∀ a, a ∈ fastMergeSortByX1 key xs ↔ a ∈ xs) := by
  have hLeRefl := indexedBlindPrim_envelope_and_coord_laws.2.2.1
  have hLeTotal := indexedBlindPrim_envelope_and_coord_laws.2.2.2.1
  have hLeTrans := indexedBlindPrim_envelope_and_coord_laws.2.2.2.2
  have memRevAux : ∀ (ls acc : List α) (a : α), a ∈ List.reverseAux ls acc ↔ (a ∈ ls ∨ a ∈ acc) := by
    intro ls; induction ls with
    | nil => intro _ _; exact ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr ha => ha⟩
    | cons h tl ih =>
      intro acc a; exact ⟨
        fun ha => match (ih (h :: acc) a).1 ha with
          | .inl htl => Or.inl (.tail h htl)
          | .inr (.head _) => Or.inl (.head tl)
          | .inr (.tail _ hA) => Or.inr hA,
        fun ha => match ha with
          | .inl (.head _) => (ih (a :: acc) a).2 (Or.inr (.head acc))
          | .inl (.tail _ htl) => (ih (h :: acc) a).2 (Or.inl htl)
          | .inr hA => (ih (h :: acc) a).2 (Or.inr (.tail h hA))⟩
  have memAppend : ∀ (ls rs : List α) (a : α), a ∈ ls ++ rs ↔ (a ∈ ls ∨ a ∈ rs) := by
    intro ls; induction ls with
    | nil => intro _ _; exact ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr hr => hr⟩
    | cons h tl ih =>
      intro rs a; exact ⟨
        fun ha => match ha with
          | .head _ => Or.inl (.head tl)
          | .tail _ htl => match (ih rs a).1 htl with | .inl hl => Or.inl (.tail h hl) | .inr hr => Or.inr hr,
        fun ha => match ha with
          | .inl (.head _) => .head (tl ++ rs)
          | .inl (.tail _ hl) => .tail h ((ih rs a).2 (Or.inl hl))
          | .inr hr => .tail h ((ih rs a).2 (Or.inr hr))⟩
  have lenRevAux : ∀ (ls acc : List α), (List.reverseAux ls acc).length = ls.length + acc.length := by
    intro ls; induction ls with
    | nil => intro acc; exact (Nat.zero_add acc.length).symm
    | cons _ tl ih =>
      intro acc
      change (List.reverseAux tl (_ :: acc)).length = (tl.length + 1) + acc.length
      rw [ih]
      change tl.length + (acc.length + 1) = (tl.length + 1) + acc.length
      rw [Nat.add_comm acc.length 1, ← Nat.add_assoc]
  have revAuxSorted : ∀ (acc tail : List α),
      SortedDescByKey key acc → SortedByKey key tail →
      (∀ u, u ∈ acc → ∀ v, v ∈ tail → intLeBool (key u) (key v) = true) →
      SortedByKey key (List.reverseAux acc tail) := by
    intro acc; induction acc with
    | nil => intro _ _ hT _; exact hT
    | cons x rest ih =>
      intro tail hAcc hTail hCross
      refine ih (x :: tail) hAcc.2 ⟨fun v hv => hCross x (.head rest) v hv, hTail⟩ ?_
      intro u hu v hv
      cases hv with
      | head _ => exact hAcc.1 u hu
      | tail _ hvT => exact hCross u (.tail x hu) v hvT
  have hMergeSpec : ∀ (fuel : Nat) (ls rs acc : List α),
      (∀ a, a ∈ mergeAscByKeyPlain key fuel ls rs acc ↔ (a ∈ acc ∨ a ∈ ls ∨ a ∈ rs)) ∧
      (SortedByKey key ls → SortedByKey key rs → SortedDescByKey key acc →
        (∀ u, u ∈ acc → ∀ v, (v ∈ ls ∨ v ∈ rs) → intLeBool (key u) (key v) = true) →
        ls.length + rs.length ≤ fuel →
        SortedByKey key (mergeAscByKeyPlain key fuel ls rs acc) ∧
        (mergeAscByKeyPlain key fuel ls rs acc).length = acc.length + ls.length + rs.length) := by
    intro fuel; induction fuel with
    | zero =>
      intro ls rs acc
      refine ⟨fun a => ?_, fun hLs hRs hAcc hCross hLen => ?_⟩
      · dsimp only [mergeAscByKeyPlain]
        refine (memRevAux acc (ls ++ rs) a).trans ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | inl ha => exact Or.inl ha
          | inr hlr => exact Or.inr ((memAppend ls rs a).1 hlr)
        · cases h with
          | inl ha => exact Or.inl ha
          | inr hlr => exact Or.inr ((memAppend ls rs a).2 hlr)
      · cases ls with
        | nil =>
          cases rs with
          | nil =>
            dsimp only [mergeAscByKeyPlain]
            exact ⟨revAuxSorted acc [] hAcc True.intro (fun _ _ _ hn => nomatch hn),
                   by change (List.reverseAux acc []).length = acc.length + 0 + 0
                      rw [lenRevAux acc []]; rfl⟩
          | cons _ _ => exact nomatch hLen
        | cons _ lTail =>
          change (lTail.length + 1) + rs.length ≤ 0 at hLen
          rw [Nat.succ_add] at hLen; exact nomatch hLen
    | succ f ih =>
      intro ls rs acc
      cases ls with
      | nil =>
        refine ⟨fun a => ?_, fun _ hRs hAcc hCross _ => ?_⟩
        · dsimp only [mergeAscByKeyPlain]
          refine (memRevAux acc rs a).trans ⟨fun h => ?_, fun h => ?_⟩
          · cases h with | inl ha => exact Or.inl ha | inr hr => exact Or.inr (Or.inr hr)
          · cases h with | inl ha => exact Or.inl ha | inr hlr => cases hlr with | inl hn => exact nomatch hn | inr hr => exact Or.inr hr
        · dsimp only [mergeAscByKeyPlain]
          exact ⟨revAuxSorted acc rs hAcc hRs (fun u hu v hv => hCross u hu v (Or.inr hv)),
                 by change (List.reverseAux acc rs).length = acc.length + 0 + rs.length
                    rw [Nat.add_zero]; exact lenRevAux acc rs⟩
      | cons x lRest =>
        cases rs with
        | nil =>
          refine ⟨fun a => ?_, fun hLs _ hAcc hCross _ => ?_⟩
          · dsimp only [mergeAscByKeyPlain]
            refine (memRevAux acc (x :: lRest) a).trans ⟨fun h => ?_, fun h => ?_⟩
            · cases h with | inl ha => exact Or.inl ha | inr hl => exact Or.inr (Or.inl hl)
            · cases h with | inl ha => exact Or.inl ha | inr hlr => cases hlr with | inl hl => exact Or.inr hl | inr hn => exact nomatch hn
          · dsimp only [mergeAscByKeyPlain]
            exact ⟨revAuxSorted acc (x :: lRest) hAcc hLs (fun u hu v hv => hCross u hu v (Or.inl hv)),
                   by change (List.reverseAux acc (x :: lRest)).length = acc.length + (x :: lRest).length + 0
                      rw [Nat.add_zero]; exact lenRevAux acc (x :: lRest)⟩
        | cons y rRest =>
          dsimp only [mergeAscByKeyPlain]
          cases hCmp : intLeBool (key x) (key y) with
          | true =>
            rw [if_pos rfl]
            have hRec := ih lRest (y :: rRest) (x :: acc)
            refine ⟨fun a => (hRec.1 a).trans ⟨fun h => ?_, fun h => ?_⟩, fun hLs hRs hAcc hCross hLen => ?_⟩
            · cases h with
              | inl hxa =>
                cases hxa with
                | head _ => exact Or.inr (Or.inl (.head lRest))
                | tail _ ha => exact Or.inl ha
              | inr hlr =>
                cases hlr with
                | inl hl => exact Or.inr (Or.inl (.tail x hl))
                | inr hr => exact Or.inr (Or.inr hr)
            · cases h with
              | inl ha => exact Or.inl (.tail x ha)
              | inr hlr =>
                cases hlr with
                | inl hxl =>
                  cases hxl with
                  | head _ => exact Or.inl (.head acc)
                  | tail _ hl => exact Or.inr (Or.inl hl)
                | inr hr => exact Or.inr (Or.inr hr)
            · have hAccNext : SortedDescByKey key (x :: acc) :=
                ⟨fun u hu => hCross u hu x (Or.inl (.head lRest)), hAcc⟩
              have hCrossNext : ∀ u, u ∈ x :: acc → ∀ v, (v ∈ lRest ∨ v ∈ y :: rRest) → intLeBool (key u) (key v) = true := by
                intro u hu v hv
                cases hu with
                | head _ =>
                  cases hv with
                  | inl hvl => exact hLs.1 v hvl
                  | inr hvr =>
                    cases hvr with
                    | head _ => exact hCmp
                    | tail _ hvrr => exact hLeTrans _ _ _ hCmp (hRs.1 v hvrr)
                | tail _ huA =>
                  cases hv with
                  | inl hvl => exact hCross u huA v (Or.inl (.tail x hvl))
                  | inr hvr => exact hCross u huA v (Or.inr hvr)
              have hLenNext : lRest.length + (y :: rRest).length ≤ f := by
                change (lRest.length + 1) + (y :: rRest).length ≤ f + 1 at hLen
                rw [Nat.succ_add] at hLen
                exact Nat.le_of_succ_le_succ hLen
              have hOut := hRec.2 hLs.2 hRs hAccNext hCrossNext hLenNext
              refine ⟨hOut.1, ?_⟩
              rw [hOut.2]
              change (acc.length + 1) + lRest.length + (y :: rRest).length =
                acc.length + (lRest.length + 1) + (y :: rRest).length
              rw [Nat.add_assoc acc.length 1 lRest.length, Nat.add_comm 1 lRest.length, ← Nat.add_assoc]
          | false =>
            rw [if_neg Bool.noConfusion]
            have hCmpYX : intLeBool (key y) (key x) = true := hLeTotal _ _ hCmp
            have hRec := ih (x :: lRest) rRest (y :: acc)
            refine ⟨fun a => (hRec.1 a).trans ⟨fun h => ?_, fun h => ?_⟩, fun hLs hRs hAcc hCross hLen => ?_⟩
            · cases h with
              | inl hya =>
                cases hya with
                | head _ => exact Or.inr (Or.inr (.head rRest))
                | tail _ ha => exact Or.inl ha
              | inr hlr =>
                cases hlr with
                | inl hl => exact Or.inr (Or.inl hl)
                | inr hr => exact Or.inr (Or.inr (.tail y hr))
            · cases h with
              | inl ha => exact Or.inl (.tail y ha)
              | inr hlr =>
                cases hlr with
                | inl hl => exact Or.inr (Or.inl hl)
                | inr hyr =>
                  cases hyr with
                  | head _ => exact Or.inl (.head acc)
                  | tail _ hr => exact Or.inr (Or.inr hr)
            · have hAccNext : SortedDescByKey key (y :: acc) :=
                ⟨fun u hu => hCross u hu y (Or.inr (.head rRest)), hAcc⟩
              have hCrossNext : ∀ u, u ∈ y :: acc → ∀ v, (v ∈ x :: lRest ∨ v ∈ rRest) → intLeBool (key u) (key v) = true := by
                intro u hu v hv
                cases hu with
                | head _ =>
                  cases hv with
                  | inl hvl =>
                    cases hvl with
                    | head _ => exact hCmpYX
                    | tail _ hvll => exact hLeTrans _ _ _ hCmpYX (hLs.1 v hvll)
                  | inr hvr => exact hRs.1 v hvr
                | tail _ huA =>
                  cases hv with
                  | inl hvl => exact hCross u huA v (Or.inl hvl)
                  | inr hvr => exact hCross u huA v (Or.inr (.tail y hvr))
              have hLenNext : (x :: lRest).length + rRest.length ≤ f := by
                change (x :: lRest).length + (rRest.length + 1) ≤ f + 1 at hLen
                exact Nat.le_of_succ_le_succ hLen
              have hOut := hRec.2 hLs hRs.2 hAccNext hCrossNext hLenNext
              refine ⟨hOut.1, ?_⟩
              rw [hOut.2]
              change (acc.length + 1) + (x :: lRest).length + rRest.length =
                acc.length + (x :: lRest).length + (rRest.length + 1)
              rw [Nat.add_assoc acc.length 1 (x :: lRest).length, Nat.add_comm 1 (x :: lRest).length,
                  ← Nat.add_assoc, Nat.add_assoc (acc.length + (x :: lRest).length) 1 rRest.length,
                  Nat.add_comm 1 rRest.length, ← Nat.add_assoc]
  have memRevAuxList : ∀ (ls acc : List (List α)) (c : List α), c ∈ List.reverseAux ls acc ↔ (c ∈ ls ∨ c ∈ acc) := by
    intro ls; induction ls with
    | nil => intro _ _; exact ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr ha => ha⟩
    | cons h tl ih =>
      intro acc c; exact ⟨
        fun hc => match (ih (h :: acc) c).1 hc with
          | .inl htl => Or.inl (.tail h htl)
          | .inr (.head _) => Or.inl (.head tl)
          | .inr (.tail _ hA) => Or.inr hA,
        fun hc => match hc with
          | .inl (.head _) => (ih (c :: acc) c).2 (Or.inr (.head acc))
          | .inl (.tail _ htl) => (ih (h :: acc) c).2 (Or.inl htl)
          | .inr hA => (ih (h :: acc) c).2 (Or.inr (.tail h hA))⟩
  have lenRevAuxList : ∀ (ls acc : List (List α)), (List.reverseAux ls acc).length = ls.length + acc.length := by
    intro ls; induction ls with
    | nil => intro acc; exact (Nat.zero_add acc.length).symm
    | cons _ tl ih =>
      intro acc
      change (List.reverseAux tl (_ :: acc)).length = (tl.length + 1) + acc.length
      rw [ih]
      change tl.length + (acc.length + 1) = (tl.length + 1) + acc.length
      rw [Nat.add_comm acc.length 1, ← Nat.add_assoc]
  have hPassSpec : ∀ (n pairFuel cap : Nat) (chunks acc : List (List α)),
      chunks.length ≤ n →
      (∀ a, (∃ c, c ∈ mergePassByKeyPlain key pairFuel chunks acc ∧ a ∈ c) ↔
            ((∃ c, c ∈ acc ∧ a ∈ c) ∨ (∃ c, c ∈ chunks ∧ a ∈ c))) ∧
      ((∀ c, c ∈ chunks → SortedByKey key c ∧ c.length ≤ cap) →
       (∀ c, c ∈ acc → SortedByKey key c ∧ c.length ≤ cap + cap) →
       cap + cap ≤ pairFuel →
       (∀ c, c ∈ mergePassByKeyPlain key pairFuel chunks acc → SortedByKey key c ∧ c.length ≤ cap + cap) ∧
       (mergePassByKeyPlain key pairFuel chunks acc).length + (mergePassByKeyPlain key pairFuel chunks acc).length ≤
         2 * acc.length + chunks.length + 1) := by
    intro n; induction n with
    | zero =>
      intro pairFuel cap chunks acc hLen
      cases chunks with
      | nil =>
        dsimp only [mergePassByKeyPlain]
        refine ⟨fun a => ⟨fun ⟨c, hc, ha⟩ => ?_, fun h => ?_⟩, fun _ hAcc _ => ?_⟩
        · cases (memRevAuxList acc [] c).1 hc with
          | inl hca => exact Or.inl ⟨c, hca, ha⟩
          | inr hn => exact nomatch hn
        · cases h with
          | inl hl => rcases hl with ⟨c, hca, ha⟩; exact ⟨c, (memRevAuxList acc [] c).2 (Or.inl hca), ha⟩
          | inr hr => rcases hr with ⟨_, hn, _⟩; exact nomatch hn
        · refine ⟨fun c hc => ?_, ?_⟩
          · cases (memRevAuxList acc [] c).1 hc with
            | inl hca => exact hAcc c hca
            | inr hn => exact nomatch hn
          · rw [lenRevAuxList acc [], Nat.add_zero, Nat.two_mul, Nat.add_zero]
            exact Nat.le_step (Nat.le_refl _)
      | cons _ _ => exact nomatch hLen
    | succ m ih =>
      intro pairFuel cap chunks acc hLen
      cases chunks with
      | nil =>
        exact ih pairFuel cap [] acc (Nat.zero_le m)
      | cons c1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only [mergePassByKeyPlain]
          refine ⟨fun a => ⟨fun ⟨c, hc, ha⟩ => ?_, fun h => ?_⟩, fun hCh hAcc _ => ?_⟩
          · cases (memRevAuxList (c1 :: acc) [] c).1 hc with
            | inl hca =>
              cases hca with
              | head _ => exact Or.inr ⟨c1, .head [], ha⟩
              | tail _ hA => exact Or.inl ⟨c, hA, ha⟩
            | inr hn => exact nomatch hn
          · cases h with
            | inl hl => rcases hl with ⟨c, hca, ha⟩; exact ⟨c, (memRevAuxList (c1 :: acc) [] c).2 (Or.inl (.tail c1 hca)), ha⟩
            | inr hr =>
              rcases hr with ⟨c, hcc, ha⟩
              cases hcc with
              | head _ => exact ⟨c1, (memRevAuxList (c1 :: acc) [] c1).2 (Or.inl (.head acc)), ha⟩
              | tail _ hn => exact nomatch hn
          · refine ⟨fun c hc => ?_, ?_⟩
            · cases (memRevAuxList (c1 :: acc) [] c).1 hc with
              | inl hca =>
                cases hca with
                | head _ =>
                  have h1 := hCh c1 (.head [])
                  exact ⟨h1.1, Nat.le_trans h1.2 (Nat.le_add_right cap cap)⟩
                | tail _ hA => exact hAcc c hA
              | inr hn => exact nomatch hn
            · rw [lenRevAuxList (c1 :: acc) [], Nat.add_zero]
              change (acc.length + 1) + (acc.length + 1) ≤ 2 * acc.length + 1 + 1
              rw [Nat.two_mul, Nat.add_assoc acc.length 1 (acc.length + 1),
                  Nat.add_comm 1 (acc.length + 1), ← Nat.add_assoc, Nat.add_assoc acc.length acc.length 1]
              exact Nat.le_refl _
        | cons c2 rest =>
          have hRestLe : rest.length ≤ m := Nat.le_trans (Nat.le_step (Nat.le_refl _)) (Nat.le_of_succ_le_succ hLen)
          let merged := mergeAscByKeyPlain key pairFuel c1 c2 []
          have hM := hMergeSpec pairFuel c1 c2 []
          have hRec := ih pairFuel cap rest (merged :: acc) hRestLe
          dsimp only [mergePassByKeyPlain]
          refine ⟨fun a => (hRec.1 a).trans ⟨fun h => ?_, fun h => ?_⟩, fun hCh hAcc hFuel => ?_⟩
          · cases h with
            | inl hl =>
              rcases hl with ⟨c, hca, ha⟩
              cases hca with
              | head _ =>
                cases (hM.1 a).1 ha with
                | inl hn => exact nomatch hn
                | inr hlr =>
                  cases hlr with
                  | inl h1 => exact Or.inr ⟨c1, .head (c2 :: rest), h1⟩
                  | inr h2 => exact Or.inr ⟨c2, .tail c1 (.head rest), h2⟩
              | tail _ hA => exact Or.inl ⟨c, hA, ha⟩
            | inr hr => rcases hr with ⟨c, hcr, ha⟩; exact Or.inr ⟨c, .tail c1 (.tail c2 hcr), ha⟩
          · cases h with
            | inl hl => rcases hl with ⟨c, hca, ha⟩; exact Or.inl ⟨c, .tail merged hca, ha⟩
            | inr hr =>
              rcases hr with ⟨c, hcc, ha⟩
              cases hcc with
              | head _ => exact Or.inl ⟨merged, .head acc, (hM.1 a).2 (Or.inr (Or.inl ha))⟩
              | tail _ h2 =>
                cases h2 with
                | head _ => exact Or.inl ⟨merged, .head acc, (hM.1 a).2 (Or.inr (Or.inr ha))⟩
                | tail _ hr' => exact Or.inr ⟨c, hr', ha⟩
          · have h1 := hCh c1 (.head (c2 :: rest))
            have h2 := hCh c2 (.tail c1 (.head rest))
            have hSumLe : c1.length + c2.length ≤ pairFuel :=
              Nat.le_trans (Nat.add_le_add h1.2 h2.2) hFuel
            have hMS := hM.2 h1.1 h2.1 True.intro (fun _ hn _ _ => nomatch hn) hSumLe
            have hMLen : merged.length ≤ cap + cap := by
              rw [hMS.2]; change 0 + c1.length + c2.length ≤ cap + cap
              rw [Nat.zero_add]; exact Nat.add_le_add h1.2 h2.2
            have hAccNext : ∀ c, c ∈ merged :: acc → SortedByKey key c ∧ c.length ≤ cap + cap := by
              intro c hc
              cases hc with
              | head _ => exact ⟨hMS.1, hMLen⟩
              | tail _ hA => exact hAcc c hA
            have hOut := hRec.2 (fun c hc => hCh c (.tail c1 (.tail c2 hc))) hAccNext hFuel
            refine ⟨hOut.1, Nat.le_trans hOut.2 ?_⟩
            change 2 * (acc.length + 1) + rest.length + 1 ≤ 2 * acc.length + (rest.length + 1 + 1) + 1
            rw [Nat.mul_succ, Nat.add_assoc (2 * acc.length) 2 rest.length, Nat.add_comm 2 rest.length,
                ← Nat.add_assoc]
            exact Nat.le_refl _
  have hRoundsZ : ∀ (pf : Nat) (cs : List (List α)),
      mergeRoundsByKeyGo key 0 pf cs = cs.foldr (· ++ ·) [] := by
    intro _ cs; cases cs with | nil => rfl | cons _ r => cases r <;> rfl
  have hRoundsSpec : ∀ (rFuel pairFuel cap : Nat) (chunks : List (List α)),
      (∀ a, a ∈ mergeRoundsByKeyGo key rFuel pairFuel chunks ↔ ∃ c, c ∈ chunks ∧ a ∈ c) ∧
      ((∀ c, c ∈ chunks → SortedByKey key c ∧ c.length ≤ cap) →
       cap + cap ≤ pairFuel →
       chunks.length ≤ rFuel + 1 →
       SortedByKey key (mergeRoundsByKeyGo key rFuel pairFuel chunks)) := by
    intro rFuel; induction rFuel with
    | zero =>
      intro pairFuel cap chunks
      rw [hRoundsZ]
      have hFoldMem : ∀ (cs : List (List α)) (a : α),
          a ∈ cs.foldr (· ++ ·) [] ↔ ∃ c, c ∈ cs ∧ a ∈ c := by
        intro cs; induction cs with
        | nil => intro _; exact ⟨(fun h => nomatch h), (fun ⟨_, hn, _⟩ => nomatch hn)⟩
        | cons c rest ihc =>
          intro a
          refine (memAppend c (rest.foldr (· ++ ·) []) a).trans ⟨fun h => ?_, fun h => ?_⟩
          · cases h with
            | inl ha => exact ⟨c, .head rest, ha⟩
            | inr hr =>
              rcases (ihc a).1 hr with ⟨c', hc', ha'⟩
              exact ⟨c', .tail c hc', ha'⟩
          · rcases h with ⟨c', hc', ha'⟩
            cases hc' with
            | head _ => exact Or.inl ha'
            | tail _ htl => exact Or.inr ((ihc a).2 ⟨c', htl, ha'⟩)
      refine ⟨hFoldMem chunks, fun hCh _ hLen => ?_⟩
      cases chunks with
      | nil => exact True.intro
      | cons c1 rest1 =>
        cases rest1 with
        | nil =>
          have hAppNil : ∀ (ls : List α), ls ++ [] = ls := by
            intro ls; induction ls with | nil => rfl | cons h t ih => exact congrArg (h :: ·) ih
          change SortedByKey key (c1 ++ [])
          rw [hAppNil c1]
          exact (hCh c1 (.head [])).1
        | cons _ _ => exact nomatch (Nat.le_of_succ_le_succ hLen)
    | succ rf ih =>
      intro pairFuel cap chunks
      cases chunks with
      | nil =>
        dsimp only [mergeRoundsByKeyGo]
        exact ⟨(fun _ => ⟨(fun h => nomatch h), (fun ⟨_, hn, _⟩ => nomatch hn)⟩), (fun _ _ _ => True.intro)⟩
      | cons c1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only [mergeRoundsByKeyGo]
          refine ⟨fun a => ⟨fun ha => ⟨c1, .head [], ha⟩, fun ⟨c, hc, ha⟩ => ?_⟩, fun hCh _ _ => (hCh c1 (.head [])).1⟩
          cases hc with | head _ => exact ha | tail _ hn => exact nomatch hn
        | cons c2 rest =>
          let nextChunks := mergePassByKeyPlain key pairFuel (c1 :: c2 :: rest) []
          have hP := hPassSpec (c1 :: c2 :: rest).length pairFuel cap (c1 :: c2 :: rest) [] (Nat.le_refl _)
          have hRec := ih (pairFuel + pairFuel) (cap + cap) nextChunks
          dsimp only [mergeRoundsByKeyGo]
          rw [mergePassByKeyGo_eq_plain]
          refine ⟨fun a => (hRec.1 a).trans ((hP.1 a).trans ⟨fun h => ?_, fun h => Or.inr h⟩), fun hCh hFuel hLen => ?_⟩
          · cases h with | inl hl => rcases hl with ⟨_, hn, _⟩; exact nomatch hn | inr hr => exact hr
          · have hPS := hP.2 hCh (fun _ hn => nomatch hn) hFuel
            have hFuelNext : (cap + cap) + (cap + cap) ≤ pairFuel + pairFuel :=
              Nat.add_le_add hFuel hFuel
            have hNextLen : nextChunks.length ≤ rf + 1 := by
              have hDouble : nextChunks.length + nextChunks.length ≤ (c1 :: c2 :: rest).length + 1 := by
                have h0 := hPS.2
                change nextChunks.length + nextChunks.length ≤ 2 * 0 + (c1 :: c2 :: rest).length + 1 at h0
                rw [Nat.mul_zero, Nat.zero_add] at h0
                exact h0
              have hStepLe : nextChunks.length + nextChunks.length ≤ rf + 2 + 1 :=
                Nat.le_trans hDouble (Nat.succ_le_succ hLen)
              -- If nextChunks.length ≥ rf + 2 then 2 * nextChunks.length ≥ 2*rf + 4 > rf + 3!
              cases Nat.lt_or_ge rf nextChunks.length with
              | inr hLe => exact Nat.le_trans hLe (Nat.le_step (Nat.le_refl _))
              | inl hGt =>
                -- rf + 1 ≤ nextChunks.length; check nextChunks.length = rf + 1 vs ≥ rf + 2
                cases Nat.lt_or_ge (rf + 1) nextChunks.length with
                | inr hLe1 => exact hLe1
                | inl hGt1 =>
                  have hGe2 : rf + 2 ≤ nextChunks.length := hGt1
                  have hSumGe : (rf + 2) + (rf + 2) ≤ nextChunks.length + nextChunks.length :=
                    Nat.add_le_add hGe2 hGe2
                  have hContr : (rf + 2) + (rf + 2) ≤ rf + 3 := Nat.le_trans hSumGe hStepLe
                  have hCancel : ∀ (a b c : Nat), a + b ≤ a + c → b ≤ c := by
                    intro a; induction a with
                    | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
                    | succ a ih => intro b c h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih b c (Nat.le_of_succ_le_succ h)
                  have hNorm : rf + (rf + 4) ≤ rf + 3 := by
                    rw [Nat.add_assoc rf 2 (rf + 2), Nat.add_comm 2 (rf + 2), Nat.add_assoc rf 2 2] at hContr
                    exact hContr
                  have hBad : rf + 4 ≤ 3 := hCancel rf (rf + 4) 3 hNorm
                  have hBad0 : 4 ≤ 3 := Nat.le_trans (Nat.le_add_left 4 rf) hBad
                  exact nomatch (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hBad0)))
            exact hRec.2 hPS.1 hFuelNext hNextLen
  have hLenTR : ∀ (acc : Nat) (ls : List α), listLenSortTR acc ls = acc + ls.length :=
    fun acc ls => listLenSortTR_eq_add_length acc ls
  have hMapLen : ∀ (ls : List α), (ls.map (fun x => [x])).length = ls.length := by
    intro ls; induction ls with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  have hMapMem : ∀ (ls : List α) (a : α), (∃ c, c ∈ ls.map (fun x => [x]) ∧ a ∈ c) ↔ a ∈ ls := by
    intro ls; induction ls with
    | nil => intro _; exact ⟨(fun ⟨_, hn, _⟩ => nomatch hn), (fun h => nomatch h)⟩
    | cons h tl ih =>
      intro a
      refine ⟨fun ⟨c, hc, ha⟩ => ?_, fun ha => ?_⟩
      · cases hc with
        | head _ =>
          cases ha with
          | head _ => exact .head tl
          | tail _ hn => exact nomatch hn
        | tail _ htl => exact .tail h ((ih a).1 ⟨c, htl, ha⟩)
      · cases ha with
        | head _ => exact ⟨[h], .head _, .head []⟩
        | tail _ htl =>
          rcases (ih a).2 htl with ⟨c, hc, ha'⟩
          exact ⟨c, .tail [h] hc, ha'⟩
  have hMapSorted : ∀ (ls : List α) (c : List α),
      c ∈ ls.map (fun x => [x]) → SortedByKey key c ∧ c.length ≤ 1 := by
    intro ls; induction ls with
    | nil => intro _ hn; exact nomatch hn
    | cons _ tl ih =>
      intro c hc
      cases hc with
      | head _ => exact ⟨⟨(fun _ hn => nomatch hn), True.intro⟩, Nat.le_refl 1⟩
      | tail _ htl => exact ih c htl
  unfold fastMergeSortByX1
  rw [hLenTR 0 xs, Nat.zero_add]
  have hR := hRoundsSpec xs.length 2 1 (xs.map fun x => [x])
  refine ⟨hR.2 (hMapSorted xs) (Nat.le_refl 2) ?_, fun a => (hR.1 a).trans (hMapMem xs a)⟩
  rw [hMapLen xs]; exact Nat.le_step (Nat.le_refl xs.length)

/-- **Production Sweep-Line Copper DRC Soundness (`0` axioms)**:
    Acceptance by the actual production `O(M log M)` bottom-up merge-sort sweep-line DRC checker
    `checkTaggedLayerDisjoint` from `TurnkeyPcbaLayoutLvs` certifies both universal pairwise
    distinct-net geometric disjointness and the quadratic reference predicate `checkPairwiseDiffNetDisjoint`. -/
theorem productionSweepLine_certifies_pairwise_diffNet_drc (items : List (Nat × Box2DUm))
    (hSweep : checkTaggedLayerDisjoint items = true) :
    (∀ p q, p ∈ items → q ∈ items → ((p.1 == q.1) || boxDisjointBool p.2 q.2) = true) ∧
    checkPairwiseDiffNetDisjoint items = true := by
  have hSortedMem := fastMergeSortByX1_sorted_and_mem (fun p : Nat × Box2DUm => p.2.x1) items
  have hNatBleTrans : ∀ (a b c : Nat), Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true := by
    intro a; induction a with
    | zero => intro _ c _ _; cases c <;> rfl
    | succ _ ih =>
      intro b c h1 h2; cases b with
      | zero => exact Bool.noConfusion h1
      | succ b0 => cases c with | zero => exact Bool.noConfusion h2 | succ c0 => exact ih b0 c0 h1 h2
  have hIntLtLeTrans : ∀ (a b c : Int), intLtBool a b = true → intLeBool b c = true → intLtBool a c = true := fun
    | .ofNat l, .ofNat m, .ofNat n, h1, h2 => hNatBleTrans (l + 1) m n h1 h2
    | .negSucc l, .negSucc m, .negSucc n, h1, h2 => hNatBleTrans (n + 1) (m + 1) l h2 h1
    | .negSucc _, _, .ofNat _, _, _ => rfl
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
  have hBeqRefl : ∀ n : Nat, (n == n) = true := fun _ => decide_eq_true rfl
  have hBeqSymm : ∀ a c : Nat, (a == c) = (c == a) := fun a c => by
    cases h1 : (a == c) with
    | true => rw [(of_decide_eq_true h1 : a = c), hBeqRefl c]
    | false =>
      cases h2 : (c == a) with
      | false => rfl
      | true => rw [(of_decide_eq_true h2 : c = a), hBeqRefl a] at h1; exact Bool.noConfusion h1
  have hPairSymm : ∀ p1 p2 : Nat × Box2DUm,
      ((p1.1 == p2.1) || boxDisjointBool p1.2 p2.2) = ((p2.1 == p1.1) || boxDisjointBool p2.2 p1.2) := by
    intro p1 p2; rw [hBeqSymm p1.1 p2.1, boxDisjointBool_symm p1.2 p2.2]
  have hScanSound : ∀ (nid : Nat) (bx : Box2DUm) (ys : List (Nat × Box2DUm)),
      SortedByKey (fun p : Nat × Box2DUm => p.2.x1) ys →
      scanSweepLineFrom nid bx ys = true →
      ∀ q, q ∈ ys → ((nid == q.1) || boxDisjointBool bx q.2) = true := by
    intro nid bx ys; induction ys with
    | nil => intro _ _ _ hq; exact nomatch hq
    | cons nb2 tail ih =>
      intro hSort hScan q hq
      unfold scanSweepLineFrom at hScan
      cases hLt : intLtBool bx.x2 nb2.2.x1 with
      | true =>
        have hSep : intLtBool bx.x2 q.2.x1 = true := by
          cases hq with
          | head _ => exact hLt
          | tail _ hqt => exact hIntLtLeTrans bx.x2 nb2.2.x1 q.2.x1 hLt (hSort.1 q hqt)
        have hDisj : boxDisjointBool bx q.2 = true := by unfold boxDisjointBool; rw [hSep]; rfl
        rw [hDisj]; cases (nid == q.1) <;> rfl
      | false =>
        rw [hLt] at hScan
        cases hChk : ((nid == nb2.1) || boxDisjointBool bx nb2.2) with
        | false => rw [hChk] at hScan; exact nomatch hScan
        | true =>
          rw [hChk] at hScan
          cases hq with
          | head _ => exact hChk
          | tail _ hqt => exact ih hSort.2 hScan q hqt
  have hSortedSound : ∀ (ys : List (Nat × Box2DUm)),
      SortedByKey (fun p : Nat × Box2DUm => p.2.x1) ys →
      checkSweepLineSortedPlain ys = true →
      ∀ p q, p ∈ ys → q ∈ ys → ((p.1 == q.1) || boxDisjointBool p.2 q.2) = true := by
    intro ys; induction ys with
    | nil => intro _ _ _ _ hp _; exact nomatch hp
    | cons nb rest ih =>
      intro hSort hSw p q hp hq
      unfold checkSweepLineSortedPlain at hSw
      cases hSc : scanSweepLineFrom nb.1 nb.2 rest with
      | false => rw [hSc] at hSw; exact nomatch hSw
      | true =>
        rw [hSc] at hSw
        cases hp with
        | head _ =>
          cases hq with
          | head _ => rw [hBeqRefl nb.1]; rfl
          | tail _ hqr => exact hScanSound nb.1 nb.2 rest hSort.2 hSc q hqr
        | tail _ hpr =>
          cases hq with
          | head _ =>
            rw [hPairSymm p nb]
            exact hScanSound nb.1 nb.2 rest hSort.2 hSc p hpr
          | tail _ hqr => exact ih hSort.2 hSw p q hpr hqr
  have hAllPairs : ∀ p q, p ∈ items → q ∈ items → ((p.1 == q.1) || boxDisjointBool p.2 q.2) = true := by
    intro p q hp hq
    unfold checkTaggedLayerDisjoint sortTaggedAscByX1Go at hSweep
    rw [checkSweepLineSorted_eq_plain] at hSweep
    exact hSortedSound (fastMergeSortByX1 (·.2.x1) items) hSortedMem.1 hSweep p q
      ((hSortedMem.2 p).2 hp) ((hSortedMem.2 q).2 hq)
  have hAllOfForall : ∀ (f : (Nat × Box2DUm) → Bool) (zs : List (Nat × Box2DUm)),
      (∀ z, z ∈ zs → f z = true) → zs.all f = true := by
    intro f zs; induction zs with
    | nil => intro _; rfl
    | cons z rest ih =>
      intro hf; change (f z && rest.all f) = true
      rw [hf z (.head rest), ih (fun w hw => hf w (.tail z hw))]; rfl
  have hQuadOfPairs : ∀ (zs : List (Nat × Box2DUm)),
      (∀ p q, p ∈ zs → q ∈ zs → ((p.1 == q.1) || boxDisjointBool p.2 q.2) = true) →
      checkPairwiseDiffNetDisjoint zs = true := by
    intro zs; induction zs with
    | nil => intro _; rfl
    | cons p1 rest ih =>
      intro hP; unfold checkPairwiseDiffNetDisjoint
      rw [hAllOfForall _ rest (fun p2 hp2 => hP p1 p2 (.head rest) (.tail p1 hp2)),
          ih (fun a c ha hc => hP a c (.tail p1 ha) (.tail p1 hc))]
      rfl
  exact ⟨hAllPairs, hQuadOfPairs items hAllPairs⟩

/-- Acceptance by `checkSweepLineDiffNetDisjointBool` (now backed by `O(M log M)` bottom-up merge sort
    `fastMergeSortByX1`) certifies the quadratic distinct-net DRC specification (`0` axioms). -/
theorem sweepLineDiffNetDisjoint_certifies_quadratic_diffNet_drc (xs : List (Nat × Box2DUm)) :
    checkSweepLineDiffNetDisjointBool xs = true → checkPairwiseDiffNetDisjoint xs = true := by
  have hScanEq : ∀ (p1 : Nat × Box2DUm) (ys : List (Nat × Box2DUm)),
      b02ScanSweepFrom p1 ys = scanSweepLineFrom p1.1 p1.2 ys := by
    intro p1 ys; induction ys with
    | nil => rfl
    | cons p2 tail ih =>
      unfold b02ScanSweepFrom scanSweepLineFrom
      cases intLtBool p1.2.x2 p2.2.x1 with
      | true => rfl
      | false =>
        cases (p1.1 == p2.1) with
        | true => exact ih
        | false =>
          cases boxDisjointBool p1.2 p2.2 with
          | true => exact ih
          | false => rfl
  have hSweepEq : ∀ ys : List (Nat × Box2DUm), b02CheckSweepSorted ys = checkSweepLineSortedPlain ys := by
    intro ys; induction ys with
    | nil => rfl
    | cons p1 rest ih =>
      unfold b02CheckSweepSorted checkSweepLineSortedPlain
      rw [hScanEq p1 rest, ih]
      cases scanSweepLineFrom p1.1 p1.2 rest <;> rfl
  intro hSw
  unfold checkSweepLineDiffNetDisjointBool at hSw
  rw [hSweepEq, ← checkSweepLineSorted_eq_plain] at hSw
  exact (productionSweepLine_certifies_pairwise_diffNet_drc xs hSw).2

/-- Exact inner active-window comparison count of the ascending-`x1` sweep-line scanner from `p1`. -/
def scanSweepStepsFrom (p1 : Nat × Box2DUm) : List (Nat × Box2DUm) → Nat
  | [] => 0
  | p2 :: tail =>
    if intLtBool p1.2.x2 p2.2.x1 then 1
    else 1 + scanSweepStepsFrom p1 tail

/-- Total active-window comparison count of the ascending-`x1` sweep-line DRC scan over a sorted list. -/
def sweepLineScanSteps : List (Nat × Box2DUm) → Nat
  | [] => 0
  | p1 :: rest => scanSweepStepsFrom p1 rest + sweepLineScanSteps rest

/-- Exact number of `x`-overlapping pairs `(p1, p2)` with `p2 ∈ tail` (`¬ (p1.x2 < p2.x1)`). -/
def xOverlapPairsFrom (p1 : Nat × Box2DUm) : List (Nat × Box2DUm) → Nat
  | [] => 0
  | p2 :: tail => (if intLtBool p1.2.x2 p2.2.x1 then 0 else 1) + xOverlapPairsFrom p1 tail

/-- Total ordered `x`-overlap count `K_x` across a sorted box list. -/
def xOverlapPairCount : List (Nat × Box2DUm) → Nat
  | [] => 0
  | p1 :: rest => xOverlapPairsFrom p1 rest + xOverlapPairCount rest

/-- **Theorem (`productionSweepLine_output_sensitive_step_bound`)**:
    Exact output-sensitive complexity bound of the ascending-`x1` sweep-line DRC scan (`0` axioms):
    For any sorted list `ys` (in particular `ys := fastMergeSortByX1 (·.2.x1) xs`), the sweep phase
    performs at most `ys.length + K_x` active-window comparisons (where `K_x = xOverlapPairCount ys`),
    certifying exact output-sensitive `O(M log M + K_x)` runtime rather than an unqualified worst-case
    `O(M log M)` claim. -/
theorem productionSweepLine_output_sensitive_step_bound (ys : List (Nat × Box2DUm)) :
    sweepLineScanSteps ys ≤ ys.length + xOverlapPairCount ys := by
  have hRow : ∀ (p1 : Nat × Box2DUm) (tail : List (Nat × Box2DUm)),
      scanSweepStepsFrom p1 tail ≤ 1 + xOverlapPairsFrom p1 tail := by
    intro p1 tail; induction tail with
    | nil => exact Nat.zero_le 1
    | cons p2 rest ih =>
      unfold scanSweepStepsFrom xOverlapPairsFrom
      cases intLtBool p1.2.x2 p2.2.x1 with
      | true => rw [if_pos rfl, if_pos rfl, Nat.zero_add]; exact Nat.le_add_right 1 _
      | false =>
        rw [if_neg Bool.noConfusion, if_neg Bool.noConfusion]
        exact Nat.add_le_add_left ih 1
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons p1 rest ih =>
    unfold sweepLineScanSteps xOverlapPairCount
    have hSum := Nat.add_le_add (hRow p1 rest) ih
    have hRhsEq : (1 + xOverlapPairsFrom p1 rest) + (rest.length + xOverlapPairCount rest) =
        (rest.length + 1) + (xOverlapPairsFrom p1 rest + xOverlapPairCount rest) := by
      rw [Nat.add_assoc 1 (xOverlapPairsFrom p1 rest),
          ← Nat.add_assoc (xOverlapPairsFrom p1 rest) rest.length (xOverlapPairCount rest),
          Nat.add_comm (xOverlapPairsFrom p1 rest) rest.length,
          Nat.add_assoc rest.length (xOverlapPairsFrom p1 rest) (xOverlapPairCount rest),
          ← Nat.add_assoc 1 rest.length, Nat.add_comm 1 rest.length]
    rw [hRhsEq] at hSum
    exact hSum

/-! ## 3. Division-Free Cross-Multiplied Post-Layout IR-Drop Signoff -/

/-- Cross-multiplied division-free upper-bound transfer (`0` axioms) over `Nat.ble`. -/
theorem nat_mul_div_le_of_cross_mul_le (i r b k : Nat) (hk : 1 ≤ k)
    (hCross : Nat.ble (i * r) (b * k) = true) : Nat.ble (i * (r / k)) b = true := by
  have bleToLe : ∀ (x y : Nat), Nat.ble x y = true → x ≤ y := by
    intro x; induction x with
    | zero => intro y _; exact Nat.zero_le y
    | succ x ih =>
      intro y h; cases y with
      | zero => exact Bool.noConfusion h
      | succ y => exact Nat.succ_le_succ (ih y h)
  have leToBle : ∀ (x y : Nat), x ≤ y → Nat.ble x y = true := by
    intro x; induction x with
    | zero =>
      intro y _; cases y with
      | zero => rfl
      | succ _ => rfl
    | succ x ih =>
      intro y h; cases y with
      | zero => exact absurd h (Nat.not_succ_le_zero x)
      | succ y => exact ih y (Nat.le_of_succ_le_succ h)
  have addLeCancel : ∀ (c u v : Nat), u + c ≤ v + c → u ≤ v := by
    intro c; induction c with
    | zero => intro u v h; exact h
    | succ c ih => intro u v h; exact ih u v (Nat.le_of_succ_le_succ h)
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k0 =>
    have mulCancelRight : ∀ (x y : Nat), x * (k0 + 1) ≤ y * (k0 + 1) → x ≤ y := by
      intro x; induction x with
      | zero => intro y _; exact Nat.zero_le y
      | succ x ih =>
        intro y h; cases y with
        | zero =>
          have hNorm : (x + 1) * (k0 + 1) ≤ 0 * (k0 + 1) := h
          rw [Nat.zero_mul (k0 + 1)] at hNorm
          exact absurd hNorm (Nat.not_succ_le_zero ((x + 1) * k0 + x))
        | succ y =>
          have hNorm : (x + 1) * (k0 + 1) ≤ (y + 1) * (k0 + 1) := h
          have hx : (x + 1) * (k0 + 1) = x * (k0 + 1) + (k0 + 1) := Nat.succ_mul x (k0 + 1)
          have hy : (y + 1) * (k0 + 1) = y * (k0 + 1) + (k0 + 1) := Nat.succ_mul y (k0 + 1)
          rw [hx, hy] at hNorm
          exact Nat.succ_le_succ (ih y (addLeCancel (k0 + 1) (x * (k0 + 1)) (y * (k0 + 1)) hNorm))
    have hCrossLe : i * r ≤ b * (k0 + 1) := bleToLe (i * r) (b * (k0 + 1)) hCross
    have hAddSub : ∀ m n : Nat, m ≤ n → m + (n - m) = n := by
      intro m; induction m with
      | zero => intro n _; rw [Nat.zero_add]; exact Nat.sub_zero n
      | succ m0 ih =>
        intro n hle; cases n with
        | zero => exact nomatch hle
        | succ n0 =>
          rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]
          exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
    have hDivMulF : ∀ fuel x : Nat, x ≤ fuel → x / (k0 + 1) * (k0 + 1) ≤ x := by
      intro fuel; induction fuel with
      | zero =>
        intro x hx
        have hLt : x < k0 + 1 := Nat.le_trans (Nat.succ_le_succ hx) (Nat.succ_le_succ (Nat.zero_le k0))
        rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.zero_mul]
        exact Nat.zero_le x
      | succ f ih =>
        intro x hx; cases Nat.lt_or_ge x (k0 + 1) with
        | inl hLt =>
          rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.zero_mul]
          exact Nat.zero_le x
        | inr hGe =>
          have hSubLe : x - (k0 + 1) ≤ f := by
            cases x with
            | zero => exact nomatch hGe
            | succ x0 =>
              rw [Nat.succ_sub_succ_eq_sub x0 k0]
              exact Nat.le_trans (Nat.sub_le x0 k0) (Nat.le_of_succ_le_succ hx)
          rw [Nat.div_eq, if_pos ⟨Nat.zero_lt_succ k0, hGe⟩,
              _root_.FieldLean.Core.uNat_add_mul, Nat.one_mul,
              Nat.add_comm _ (k0 + 1)]
          have hStep := Nat.add_le_add_left (ih (x - (k0 + 1)) hSubLe) (k0 + 1)
          rw [hAddSub (k0 + 1) x hGe] at hStep
          exact hStep
    have hDivMul : r / (k0 + 1) * (k0 + 1) ≤ r := hDivMulF r r (Nat.le_refl r)
    have hScaled : i * (r / (k0 + 1) * (k0 + 1)) ≤ i * r := Nat.mul_le_mul_left i hDivMul
    have hAssoc : i * (r / (k0 + 1)) * (k0 + 1) = i * (r / (k0 + 1) * (k0 + 1)) :=
      _root_.FieldLean.Core.uNatSemiring.mul_assoc i (r / (k0 + 1)) (k0 + 1)
    have hChain : i * (r / (k0 + 1)) * (k0 + 1) ≤ b * (k0 + 1) := by
      rw [hAssoc]; exact Nat.le_trans hScaled hCrossLe
    exact leToBle (i * (r / (k0 + 1))) b (mulCancelRight (i * (r / (k0 + 1))) b hChain)

/-- Division-free cross-multiplied post-layout IR-drop signoff predicate (`Bool`) certifying
    the exact **full 2-branch SPICE pin-to-pin resistance** `2 * netStarBranchResMohm b n.netId`! -/
def checkDivisionFreeIrDropBudgetBool (b : RoutedPcbaBoard) : Bool :=
  b.schem.nets.all fun n =>
    if n.netId == 0 then true
    else
      let rTot := netExtractedTraceResMohm b n.netId
      let pinCnt := (b.worldPads.filter (fun p => p.netId == n.netId)).length
      let denom := if Nat.ble pinCnt 1 then 1 else pinCnt
      let budgetUv := if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15
      Nat.ble (n.iPeakMa * 4) budgetUv &&
      Nat.ble (n.iPeakMa * 2 * (rTot + denom - 1)) (budgetUv * denom)

/-- Soundness bridge (`0` axioms): `checkDivisionFreeIrDropBudgetBool` certifies Gate 7
    (`checkPostLayoutIrDropBudgetBool`) with exact 2-branch SPICE star-branch coherence! -/
theorem divisionFreeIrDropBudget_certifies_postLayoutIrDropBudget (b : RoutedPcbaBoard)
    (hDivFree : checkDivisionFreeIrDropBudgetBool b = true) :
    checkPostLayoutIrDropBudgetBool b = true := by
  have splitBool : ∀ {P : Prop} (c : Bool), (c = true → P) → (c = false → P) → P :=
    fun c ht hf => match c with | true => ht rfl | false => hf rfl
  have ifTrue : ∀ {α : Type} (c : Bool) (x y : α), c = true → (if c then x else y) = x :=
    fun c _ _ h => match c, h with | true, _ => rfl | false, h => Bool.noConfusion h
  have ifFalse : ∀ {α : Type} (c : Bool) (x y : α), c = false → (if c then x else y) = y :=
    fun c _ _ h => match c, h with | true, h => Bool.noConfusion h | false, _ => rfl
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  have listAllImp : ∀ {α : Type} (xs : List α) (p q : α → Bool),
      (∀ x, p x = true → q x = true) → xs.all p = true → xs.all q = true := by
    intro α xs p q hImp; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hAll
      have hP : (x :: xs).all p = (p x && xs.all p) := rfl
      have hQ : (x :: xs).all q = (q x && xs.all q) := rfl
      rw [hP] at hAll; rw [hQ]
      exact splitBool (p x)
        (fun hT => by rw [hT] at hAll; rw [hImp x hT]; exact ih hAll)
        (fun hF => by rw [hF] at hAll; exact Bool.noConfusion hAll)
  have hMulAssoc : ∀ (a b c : Nat), a * b * c = a * (b * c) :=
    fun a b c => _root_.FieldLean.Core.uNatSemiring.mul_assoc a b c
  have netStep : ∀ (iPeak rTot pinCnt budgetUv : Nat),
      (Nat.ble (iPeak * 4) budgetUv &&
       Nat.ble (iPeak * 2 * (rTot + (if Nat.ble pinCnt 1 then 1 else pinCnt) - 1))
               (budgetUv * (if Nat.ble pinCnt 1 then 1 else pinCnt))) = true →
      Nat.ble (iPeak * (2 * (let raw := if Nat.ble pinCnt 1 then rTot else (rTot + pinCnt - 1) / pinCnt;
                             if Nat.ble 2 raw then raw else 2))) budgetUv = true := by
    intro iPeak rTot pinCnt budgetUv hPair
    have ⟨hFloor, hCross⟩ := hAnd hPair
    let raw := if Nat.ble pinCnt 1 then rTot else (rTot + pinCnt - 1) / pinCnt
    exact splitBool (Nat.ble 2 raw)
      (fun hGe2 => by
        change Nat.ble (iPeak * (2 * (if Nat.ble 2 raw then raw else 2))) budgetUv = true
        rw [ifTrue (Nat.ble 2 raw) raw 2 hGe2]
        dsimp only [raw]
        exact splitBool (Nat.ble pinCnt 1)
          (fun hLe1 => by
            rw [ifTrue (Nat.ble pinCnt 1) 1 pinCnt hLe1, Nat.mul_one budgetUv] at hCross
            rw [ifTrue (Nat.ble pinCnt 1) rTot _ hLe1]
            have hR1 : rTot + 1 - 1 = rTot := rfl
            rw [hR1, hMulAssoc] at hCross
            exact hCross)
          (fun hGt1 => by
            rw [ifFalse (Nat.ble pinCnt 1) 1 pinCnt hGt1] at hCross
            rw [ifFalse (Nat.ble pinCnt 1) rTot _ hGt1]
            cases pinCnt with
            | zero => exact Bool.noConfusion hGt1
            | succ m0 =>
              have hDiv := nat_mul_div_le_of_cross_mul_le (iPeak * 2) (rTot + (m0 + 1) - 1) budgetUv (m0 + 1)
                (Nat.succ_le_succ (Nat.zero_le m0)) hCross
              rw [hMulAssoc] at hDiv
              exact hDiv))
      (fun hLt2 => by
        change Nat.ble (iPeak * (2 * (if Nat.ble 2 raw then raw else 2))) budgetUv = true
        rw [ifFalse (Nat.ble 2 raw) raw 2 hLt2]
        exact hFloor)
  refine listAllImp b.schem.nets _ _ ?_ hDivFree; intro n hNet
  exact splitBool (n.netId == 0)
    (fun hZero => ifTrue (n.netId == 0) true _ hZero)
    (fun hNonZero => by
      rw [ifFalse (n.netId == 0) _ _ hNonZero] at hNet
      rw [ifFalse (n.netId == 0) _ _ hNonZero]
      unfold netBranchTraceResMohm netStarBranchResMohm
      exact netStep n.iPeakMa (netExtractedTraceResMohm b n.netId)
        (b.worldPads.filter (fun p => p.netId == n.netId)).length
        (if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15) hNet)

/-! ## 4. Zero-Search Pre-Routed Witness Factorization for Layout & Base-Board Signoff -/

/-- Factor `synthesizeAndRouteTurnkeyBoard` through pre-evaluated `schem` and `board`
    witnesses once the combined DRC + blind-LVS gate holds (`0` axioms, `0` `decide`). -/
theorem synthesizeAndRouteTurnkeyBoard_of_preRouted_gate
    (spec : BoardRequirementSpec) (schem : SynthesizedSchematic) (board : RoutedPcbaBoard)
    (hSynth : synthesizeBoardSchematic spec = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hGate : checkPcbaDrcAndBlindLvsBool board = true) :
    synthesizeAndRouteTurnkeyBoard spec = some board ∧
    (synthesizeAndRouteTurnkeyBoard spec).isSome = true := by
  have hEval : synthesizeAndRouteTurnkeyBoard spec = some board := by
    unfold synthesizeAndRouteTurnkeyBoard
    rw [hSynth]; dsimp only
    change (if checkPcbaDrcAndBlindLvsBool (placeAndRoutePcbaBoard schem) = true
            then some (placeAndRoutePcbaBoard schem) else none) = some board
    rw [hRoute, hGate]
    exact if_pos rfl
  refine ⟨hEval, ?_⟩
  rw [hEval]; rfl

/-- Eliminates full-candidate `decide` re-evaluation by factoring `synthesizeAndRouteTurnkeyBoard`
    into pre-routed `schem`/`board` witnesses with split DRC and blind 3D LVS (`0` axioms). -/
theorem synthesizeAndRouteTurnkeyBoard_preRouted_witness_sound
    (spec : BoardRequirementSpec) (schem : SynthesizedSchematic) (board : RoutedPcbaBoard)
    (hSynth : synthesizeBoardSchematic spec = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hDrc : checkMultiLayerCopperDrcBool board = true)
    (hLvs : checkBlindPinPartitionLvsBool
      ((boardToTaggedCuPrims board).map eraseCuNetTag)
      (schem.nets.map (·.netId))
      ((enumeratePadsWithIdx 0 board.worldPads).map (fun (i, p) => (i, p.netId))) = true) :
    synthesizeAndRouteTurnkeyBoard spec = some board ∧
    (synthesizeAndRouteTurnkeyBoard spec).isSome = true := by
  have hBoardSchem : board.schem = schem := by
    rw [← hRoute]; exact placeAndRoutePcbaBoard_schem schem
  have hLvsBoard : checkBlindPinPartitionLvsBool
      ((boardToTaggedCuPrims board).map eraseCuNetTag)
      (board.schem.nets.map (·.netId))
      ((enumeratePadsWithIdx 0 board.worldPads).map (fun (i, p) => (i, p.netId))) = true := by
    rw [hBoardSchem]; exact hLvs
  have hGate : checkPcbaDrcAndBlindLvsBool board = true := by
    change (checkMultiLayerCopperDrcBool board && checkBlindPinPartitionLvsBool
      ((boardToTaggedCuPrims board).map eraseCuNetTag)
      (board.schem.nets.map (·.netId))
      ((enumeratePadsWithIdx 0 board.worldPads).map (fun (i, p) => (i, p.netId)))) = true
    rw [hDrc, hLvsBoard]; rfl
  exact synthesizeAndRouteTurnkeyBoard_of_preRouted_gate spec schem board hSynth hRoute hGate

/-- Direct 4-way electrical, IPC DRC / blind-LVS, and global BOM + feeder cost-optimality
    certification from pre-routed `schem` and `board` witnesses (`0` axioms). -/
theorem synthesizeAndRouteTurnkeyBoard_preRouted_certified
    (spec : BoardRequirementSpec) (schem : SynthesizedSchematic) (board : RoutedPcbaBoard)
    (hSynth : synthesizeBoardSchematic spec = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hDrc : checkMultiLayerCopperDrcBool board = true)
    (hLvs : checkBlindPinPartitionLvsBool
      ((boardToTaggedCuPrims board).map eraseCuNetTag)
      (schem.nets.map (·.netId))
      ((enumeratePadsWithIdx 0 board.worldPads).map (fun (i, p) => (i, p.netId))) = true) :
    synthesizeAndRouteTurnkeyBoard spec = some board ∧
    checkSchemElectricalTargetBool spec board.schem = true ∧
    checkPcbaDrcAndBlindLvsBool board = true ∧
    (∀ cand, cand ∈ enumerateCandidateSchematics spec →
      checkSchemElectricalTargetBool spec cand = true →
      schemTurnkeyCostMicroUsd board.schem ≤ schemTurnkeyCostMicroUsd cand) := by
  have hSound :=
    synthesizeAndRouteTurnkeyBoard_preRouted_witness_sound spec schem board hSynth hRoute hDrc hLvs
  have hCert := synthesizeAndRouteTurnkeyBoard_certified spec board hSound.1
  exact ⟨hSound.1, hCert.1, hCert.2.1, hCert.2.2⟩

/-- General catalog-parametric pre-routed witness compilation soundness across any
    `SystemGraphSpec`, avoiding unshared kernel thunk re-evaluation (`0` axioms, `0` `decide`). -/
theorem complexSystem_preRouted_witness_compiles_with_catalog
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (board : RoutedPcbaBoard)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
              checkBoardProofBasedPhysicsBool sys board &&
              checkBoardPlacedFromCatalogBool cat board) = true) :
    compileComplexSystemWithCatalog cat sys = some (emitComplexFoundryBundle sys board) ∧
    (compileComplexSystemWithCatalog cat sys).isSome = true := by
  have hEval :
      compileComplexSystemWithCatalog cat sys = some (emitComplexFoundryBundle sys board) := by
    unfold compileComplexSystemWithCatalog
    rw [hSynth]; dsimp only
    change (if (checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) &&
                checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) &&
                checkBoardPlacedFromCatalogBool cat (placeAndRoutePcbaBoard schem)) = true
            then some (emitComplexFoundryBundle sys (placeAndRoutePcbaBoard schem))
            else none) = some (emitComplexFoundryBundle sys board)
    rw [hRoute, hGate]
    exact if_pos rfl
  refine ⟨hEval, ?_⟩
  rw [hEval]; rfl

/-- Certifies `(compileComplexSystemWithCatalog cat (.baseBoard spec)).isSome = true` in `O(1)`
    proof nodes (`0` `decide`, `0` axioms) from pre-routed `schem` and `board` witnesses. -/
theorem baseBoard_preRouted_witness_compiles_with_catalog
    (cat : List OrderableCotsPart) (spec : BoardRequirementSpec)
    (schem : SynthesizedSchematic) (board : RoutedPcbaBoard)
    (hSynth : synthesizeComplexSystemWithCatalog cat (.baseBoard spec) = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
              checkBoardProofBasedPhysicsBool (.baseBoard spec) board &&
              checkBoardPlacedFromCatalogBool cat board) = true) :
    (compileComplexSystemWithCatalog cat (.baseBoard spec)).isSome = true :=
  (complexSystem_preRouted_witness_compiles_with_catalog
    cat (.baseBoard spec) schem board hSynth hRoute hGate).2

/-! ## 5. Corridor-Pruned SMEMA Fiducial Gate & Precomputed Single-Pass Feature Boxes -/

/-- Corridor-inclusion pruning (`0` axioms): `feat ⊆ corr` and `fid ∩ corr = ∅` implies `fid ∩ feat = ∅`. -/
theorem boxContained_transmits_boxDisjoint_left (fid feat corr : Box2DUm)
    (hCont : boxContainedBool feat corr = true) (hDisj : boxDisjointBool fid corr = true) :
    boxDisjointBool fid feat = true := by
  have natBle_trans : ∀ (a b c : Nat),
      Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true := by
    intro a; induction a with
    | zero => intro _ c _ _; cases c <;> rfl
    | succ a0 ih =>
      intro b c h1 h2; cases b with
      | zero => exact Bool.noConfusion h1
      | succ b0 =>
        cases c with
        | zero => exact Bool.noConfusion h2
        | succ c0 => exact ih b0 c0 h1 h2
  have intLt_intLe_trans : ∀ (a b c : Int),
      intLtBool a b = true → intLeBool b c = true → intLtBool a c = true := fun
    | .ofNat m, .ofNat n, .ofNat k, h1, h2 => natBle_trans (m + 1) n k h1 h2
    | _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | .negSucc _, _, .ofNat _, _, _ => rfl
    | .negSucc m, .negSucc n, .negSucc k, h1, h2 => natBle_trans (k + 1) (n + 1) m h2 h1
  have intLe_intLt_trans : ∀ (a b c : Int),
      intLeBool a b = true → intLtBool b c = true → intLtBool a c = true := fun
    | .ofNat m, .ofNat n, .ofNat k, h1, h2 => natBle_trans (m + 1) (n + 1) k h1 h2
    | _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | .negSucc _, _, .ofNat _, _, _ => rfl
    | .negSucc m, .negSucc n, .negSucc k, h1, h2 => natBle_trans (k + 1) n m h2 h1
  have band_fst : ∀ {a b : Bool}, (a && b) = true → a = true :=
    fun {a b} h => match a, b, h with
      | true, _, _ => rfl
      | false, _, h0 => Bool.noConfusion h0
  have band_snd : ∀ {a b : Bool}, (a && b) = true → b = true :=
    fun {a b} h => match a, b, h with
      | true, _, h0 => h0
      | false, _, h0 => Bool.noConfusion h0
  have hOr4 : ∀ {d1 d2 d3 d4 g1 g2 g3 g4 : Bool}, (d1 || d2 || d3 || d4) = true →
      (d1 = true → g1 = true) → (d2 = true → g2 = true) →
      (d3 = true → g3 = true) → (d4 = true → g4 = true) → (g1 || g2 || g3 || g4) = true :=
    fun {d1 d2 d3 d4 g1 g2 g3 _} h f1 f2 f3 f4 =>
      match d1, d2, d3, d4, h with
      | true, _, _, _, _ => by rw [f1 rfl]; rfl
      | false, true, _, _, _ => by rw [f2 rfl]; cases g1 <;> rfl
      | false, false, true, _, _ => by rw [f3 rfl]; cases g1 <;> cases g2 <;> rfl
      | false, false, false, true, _ => by rw [f4 rfl]; cases g1 <;> cases g2 <;> cases g3 <;> rfl
      | false, false, false, false, h0 => Bool.noConfusion h0
  unfold boxContainedBool at hCont; unfold boxDisjointBool at hDisj ⊢
  have h123 := band_fst hCont; have h12 := band_fst h123
  exact hOr4 hDisj
    (fun hd1 => intLt_intLe_trans fid.x2 corr.x1 feat.x1 hd1 (band_fst h12))
    (fun hd2 => intLe_intLt_trans feat.x2 corr.x2 fid.x1 (band_snd h12) hd2)
    (fun hd3 => intLt_intLe_trans fid.y2 corr.y1 feat.y1 hd3 (band_snd h123))
    (fun hd4 => intLe_intLt_trans feat.y2 corr.y2 fid.y1 (band_snd hCont) hd4)

private def checkSmemaFeaturesWith (b : RoutedPcbaBoard) (featOk : Box2DUm → Bool) : Bool :=
  (b.placedComps.all fun pc => featOk (placedCourtyardBox pc)) &&
  (b.mountingHoles.all fun mb => featOk mb) &&
  (b.worldPads.all fun p => (p.layerKind == .npthMech) || featOk (worldPadBox p 0)) &&
  (b.traces.all fun t => (t.layer != .topCu) || featOk (traceSegBox t 0)) &&
  (b.vias.all fun v => featOk (viaPadBox v 0)) &&
  (b.silkTopSegs.all fun s => featOk (segBoundingBox s)) &&
  ((topSilkOverlayBoxes b.placedComps).all fun sb => featOk sb)

/-- Corridor-pruned SMEMA fiducial keepout gate (`O(1)` corridor inclusion fast-path). -/
def checkCorridorPrunedSmemaFiducialsBool (b : RoutedPcbaBoard) (corr : Box2DUm) : Bool :=
  strictBoxK (boardEdgeInsetBox b.boardWUm b.boardHUm 1000) fun insetBox =>
  strictBoxK corr fun corrBox =>
  strictBoxListK (smemaFiducialKeepoutBoxes b) fun fidBoxes =>
    let insideAndDisjoint := (fidBoxes.length == 3) &&
      fidBoxes.all (fun fb => boxContainedBool fb insetBox) && checkPairwiseBoxesDisjoint fidBoxes
    if !insideAndDisjoint then false
    else if fidBoxes.all (fun fb => boxDisjointBool fb corrBox) then
      checkSmemaFeaturesWith b fun feat =>
        boxContainedBool feat corrBox || fidBoxes.all (fun fb => boxDisjointBool fb feat)
    else checkSmemaFeaturesWith b fun feat => fidBoxes.all (fun fb => boxDisjointBool fb feat)

/-- Soundness of corridor-pruned SMEMA optical fiducial verification (`Gate 5` accelerator). -/
theorem corridorPrunedSmemaFiducials_certifies_smemaOpticalFiducials
    (b : RoutedPcbaBoard) (corr : Box2DUm)
    (h : checkCorridorPrunedSmemaFiducialsBool b corr = true) :
    checkSmemaOpticalFiducialsBool b = true := by
  have band_fst : ∀ {a c : Bool}, (a && c) = true → a = true :=
    fun {a c} h0 => match a, c, h0 with
      | true, _, _ => rfl
      | false, _, h1 => Bool.noConfusion h1
  have band_snd : ∀ {a c : Bool}, (a && c) = true → c = true :=
    fun {a c} h0 => match a, c, h0 with
      | true, _, h1 => h1
      | false, _, h1 => Bool.noConfusion h1
  have listAll_imp : ∀ {α : Type} {p q : α → Bool},
      (∀ x, p x = true → q x = true) → ∀ (xs : List α), xs.all p = true → xs.all q = true := by
    intro α p q hpq xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hAll; unfold List.all at hAll ⊢
      cases hx : p x with
      | false => rw [hx] at hAll; exact Bool.noConfusion hAll
      | true => rw [hx] at hAll; rw [hpq x hx]; exact ih hAll
  have hNotT : (!true) = false := rfl; have hNotF : (!false) = true := rfl
  have hIteT : ∀ {d : Decidable (true = true)} (x y : Bool), @ite Bool (true = true) d x y = x :=
    fun {d} _ _ => match d with | .isFalse hn => False.elim (hn rfl) | .isTrue _ => rfl
  have hIteF : ∀ {d : Decidable (false = true)} (x y : Bool), @ite Bool (false = true) d x y = y :=
    fun {d} _ _ => match d with | .isFalse _ => rfl | .isTrue hp => Bool.noConfusion hp
  unfold checkCorridorPrunedSmemaFiducialsBool at h; unfold checkSmemaOpticalFiducialsBool
  rw [strictBoxK_eq, strictBoxK_eq] at h
  rw [strictBoxK_eq]
  rw [strictBoxListK_eq] at h ⊢
  dsimp only at h ⊢
  generalize smemaFiducialKeepoutBoxes b = fids at h ⊢
  generalize boardEdgeInsetBox b.boardWUm b.boardHUm 1000 = inset at h ⊢
  generalize ((fids.length == 3) && fids.all (fun fb => boxContainedBool fb inset) &&
      checkPairwiseBoxesDisjoint fids) = pre at h ⊢
  cases pre with
  | false => rw [hNotF, hIteT] at h; exact Bool.noConfusion h
  | true =>
    rw [hNotT, hIteF] at h ⊢
    change checkSmemaFeaturesWith b (fun feat => fids.all (fun fb => boxDisjointBool fb feat)) = true
    cases hCorr : fids.all (fun fb => boxDisjointBool fb corr) with
    | false => rw [hCorr, hIteF] at h; exact h
    | true =>
      rw [hCorr, hIteT] at h
      have hFeat : ∀ feat, (boxContainedBool feat corr ||
          fids.all (fun fb => boxDisjointBool fb feat)) = true →
          fids.all (fun fb => boxDisjointBool fb feat) = true := by
        intro feat hf; cases hIn : boxContainedBool feat corr with
        | false => rw [hIn] at hf; exact hf
        | true =>
          exact listAll_imp
            (fun fb hFb => boxContained_transmits_boxDisjoint_left fb feat corr hIn hFb) fids hCorr
      have hOr : ∀ (c : Bool) (box : Box2DUm),
          (c || (boxContainedBool box corr || fids.all (fun fb => boxDisjointBool fb box))) = true →
          (c || fids.all (fun fb => boxDisjointBool fb box)) = true := by
        intro c box hb; cases c with
        | true => rfl
        | false => exact hFeat box hb
      unfold checkSmemaFeaturesWith at h ⊢; dsimp only at h ⊢
      have h123456 := band_fst h; have h12345 := band_fst h123456
      have h1234 := band_fst h12345; have h123 := band_fst h1234; have h12 := band_fst h123
      rw [listAll_imp (fun pc => hFeat (placedCourtyardBox pc)) b.placedComps (band_fst h12),
          listAll_imp (fun mb => hFeat mb) b.mountingHoles (band_snd h12),
          listAll_imp (fun p => hOr (p.layerKind == .npthMech) (worldPadBox p 0)) b.worldPads (band_snd h123),
          listAll_imp (fun t => hOr (t.layer != .topCu) (traceSegBox t 0)) b.traces (band_snd h1234),
          listAll_imp (fun v => hFeat (viaPadBox v 0)) b.vias (band_snd h12345),
          listAll_imp (fun s => hFeat (segBoundingBox s)) b.silkTopSegs (band_snd h123456),
          listAll_imp (fun sb => hFeat sb) (topSilkOverlayBoxes b.placedComps) (band_snd h)]
      rfl

/-- Precomputed single-pass board feature bounding boxes shared across Gates 3 & 5. -/
structure CachedBoardFeatureBoxes where
  nonMechPadBoxes : List Box2DUm
  allTraceBoxes   : List Box2DUm
  topTraceBoxes   : List Box2DUm
  viaBoxes        : List Box2DUm
  courtyardBoxes  : List Box2DUm

private def extractNonMechPadBoxes : List PlacedWorldPad → List Box2DUm
  | [] => []
  | p :: ps =>
    match p.layerKind == .npthMech with
    | true => extractNonMechPadBoxes ps
    | false => worldPadBox p 0 :: extractNonMechPadBoxes ps

private def extractTraceBoxesSinglePass : List RoutedTraceSeg → List Box2DUm × List Box2DUm
  | [] => ([], [])
  | t :: ts =>
    strictBoxK (traceSegBox t 0) fun tb =>
      match extractTraceBoxesSinglePass ts with
      | (allBs, topBs) =>
        match t.layer != .topCu with
        | true => (tb :: allBs, topBs)
        | false => (tb :: allBs, tb :: topBs)

/-- Extract and `whnf`-normalize all pad, trace, via, and courtyard boxes in one single pass per list. -/
def extractBoardFeatureBoxes (b : RoutedPcbaBoard) : CachedBoardFeatureBoxes :=
  strictListK strictBoxK (extractNonMechPadBoxes b.worldPads) fun nonMechPads =>
  match extractTraceBoxesSinglePass b.traces with
  | (rawAllTraces, rawTopTraces) =>
    strictListK strictBoxK rawAllTraces fun allTraces =>
    strictListK strictBoxK rawTopTraces fun topTraces =>
    strictListK strictBoxK (b.vias.map (fun v => viaPadBox v 0)) fun vias =>
    strictListK strictBoxK (b.placedComps.map placedCourtyardBox) fun courtyards =>
      { nonMechPadBoxes := nonMechPads, allTraceBoxes := allTraces, topTraceBoxes := topTraces
        viaBoxes := vias, courtyardBoxes := courtyards }

private theorem extractBoardFeatureBoxes_eq (b : RoutedPcbaBoard) :
    extractBoardFeatureBoxes b =
      { nonMechPadBoxes := extractNonMechPadBoxes b.worldPads, allTraceBoxes := (extractTraceBoxesSinglePass b.traces).1
        topTraceBoxes := (extractTraceBoxesSinglePass b.traces).2, viaBoxes := b.vias.map (fun v => viaPadBox v 0)
        courtyardBoxes := b.placedComps.map placedCourtyardBox } := by
  unfold extractBoardFeatureBoxes; rw [strictListK_eq strictBoxK strictBoxK_eq]
  cases extractTraceBoxesSinglePass b.traces with
  | mk rawAll rawTop =>
    dsimp only; rw [strictListK_eq strictBoxK strictBoxK_eq, strictListK_eq strictBoxK strictBoxK_eq,
      strictListK_eq strictBoxK strictBoxK_eq, strictListK_eq strictBoxK strictBoxK_eq]

private theorem extractNonMechPadBoxes_all_eq (q : Box2DUm → Bool) (ps : List PlacedWorldPad) :
    (extractNonMechPadBoxes ps).all q = ps.all (fun p => (p.layerKind == .npthMech) || q (worldPadBox p 0)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    dsimp only [extractNonMechPadBoxes, List.all]
    cases p.layerKind == .npthMech with
    | false => exact congrArg (fun r => q (worldPadBox p 0) && r) ih
    | true => exact ih

/-- **Gate 3 (Cached)**: `insetUm` board-edge copper keepout check over `CachedBoardFeatureBoxes`. -/
def checkKeepoutFromCachedBoxes (b : RoutedPcbaBoard) (cache : CachedBoardFeatureBoxes) (insetUm : Nat) : Bool :=
  strictBoxK (boardEdgeInsetBox b.boardWUm b.boardHUm insetUm) fun insetBox =>
    (cache.nonMechPadBoxes.all fun pb => boxContainedBool pb insetBox) &&
    (cache.allTraceBoxes.all fun tb => boxContainedBool tb insetBox) &&
    (cache.viaBoxes.all fun vb => boxContainedBool vb insetBox) &&
    boxContainedBool b.gndPour.pourBox insetBox

/-- Cached single-pass feature boxes produce the exact Gate 3 board-edge copper keepout decision. -/
theorem cachedBoardFeatureBoxes_keepout_eq (b : RoutedPcbaBoard) (insetUm : Nat) :
    checkKeepoutFromCachedBoxes b (extractBoardFeatureBoxes b) insetUm =
      checkBoardEdgeCopperKeepoutBool b insetUm := by
  have hTrAll : ∀ (q : Box2DUm → Bool) (ts : List RoutedTraceSeg),
      (extractTraceBoxesSinglePass ts).1.all q = ts.all (fun t => q (traceSegBox t 0)) := by
    intro q ts; induction ts with
    | nil => rfl
    | cons t rest ih =>
      unfold extractTraceBoxesSinglePass; rw [strictBoxK_eq]; revert ih
      cases extractTraceBoxesSinglePass rest with
      | mk allBs topBs =>
        intro ih; dsimp only; cases t.layer != .topCu <;> exact congrArg (fun r => q (traceSegBox t 0) && r) ih
  have hMapAll : ∀ {α : Type} (f : α → Box2DUm) (q : Box2DUm → Bool) (xs : List α),
      (xs.map f).all q = xs.all (fun x => q (f x)) := by
    intro α f q xs; induction xs with
    | nil => rfl
    | cons x rest ih => exact congrArg (fun r => q (f x) && r) ih
  rw [extractBoardFeatureBoxes_eq]; unfold checkKeepoutFromCachedBoxes checkBoardEdgeCopperKeepoutBool
  rw [strictBoxK_eq, strictBoxK_eq]; dsimp only
  rw [extractNonMechPadBoxes_all_eq, hTrAll, hMapAll (fun v => viaPadBox v 0)]

/-- **Gate 5 (Cached)**: SMEMA optical fiducial keepout check reusing `CachedBoardFeatureBoxes`
    (also checking top silkscreen body outlines & RefDes/Pin-1 overlays against all 3 fiducials!). -/
def checkSmemaFiducialsFromCachedBoxes (b : RoutedPcbaBoard) (cache : CachedBoardFeatureBoxes) : Bool :=
  strictBoxK (boardEdgeInsetBox b.boardWUm b.boardHUm 1000) fun insetBox =>
  strictBoxListK (smemaFiducialKeepoutBoxes b) fun fidBoxes =>
    if !((fidBoxes.length == 3) && fidBoxes.all (fun fb => boxContainedBool fb insetBox) &&
        checkPairwiseBoxesDisjoint fidBoxes) then false
    else
      (cache.courtyardBoxes.all fun cb => fidBoxes.all (fun fb => boxDisjointBool fb cb)) &&
      (b.mountingHoles.all fun mb => fidBoxes.all (fun fb => boxDisjointBool fb mb)) &&
      (cache.nonMechPadBoxes.all fun pb => fidBoxes.all (fun fb => boxDisjointBool fb pb)) &&
      (cache.topTraceBoxes.all fun tb => fidBoxes.all (fun fb => boxDisjointBool fb tb)) &&
      (cache.viaBoxes.all fun vb => fidBoxes.all (fun fb => boxDisjointBool fb vb)) &&
      (b.silkTopSegs.all fun s => let sb := segBoundingBox s; fidBoxes.all (fun fb => boxDisjointBool fb sb)) &&
      ((topSilkOverlayBoxes b.placedComps).all fun sb => fidBoxes.all (fun fb => boxDisjointBool fb sb))

/-- Cached single-pass feature boxes produce the exact Gate 5 SMEMA optical fiducial decision. -/
theorem cachedBoardFeatureBoxes_smemaFiducials_eq (b : RoutedPcbaBoard) :
    checkSmemaFiducialsFromCachedBoxes b (extractBoardFeatureBoxes b) =
      checkSmemaOpticalFiducialsBool b := by
  have hTrTop : ∀ (q : Box2DUm → Bool) (ts : List RoutedTraceSeg),
      (extractTraceBoxesSinglePass ts).2.all q =
        ts.all (fun t => (t.layer != .topCu) || q (traceSegBox t 0)) := by
    intro q ts; induction ts with
    | nil => rfl
    | cons t rest ih =>
      unfold extractTraceBoxesSinglePass; rw [strictBoxK_eq]; revert ih
      cases extractTraceBoxesSinglePass rest with
      | mk allBs topBs =>
        intro ih; dsimp only [List.all]
        cases t.layer != .topCu with
        | false => exact congrArg (fun r => q (traceSegBox t 0) && r) ih
        | true => exact ih
  have hMapAll : ∀ {α : Type} (f : α → Box2DUm) (q : Box2DUm → Bool) (xs : List α),
      (xs.map f).all q = xs.all (fun x => q (f x)) := by
    intro α f q xs; induction xs with
    | nil => rfl
    | cons x rest ih => exact congrArg (fun r => q (f x) && r) ih
  rw [extractBoardFeatureBoxes_eq]; unfold checkSmemaFiducialsFromCachedBoxes checkSmemaOpticalFiducialsBool
  rw [strictBoxK_eq, strictBoxK_eq, strictBoxListK_eq, strictBoxListK_eq]; dsimp only
  rw [hMapAll placedCourtyardBox, extractNonMechPadBoxes_all_eq, hTrTop, hMapAll (fun v => viaPadBox v 0)]

/-! ## 6. Midpoint-Split & Spatial-Envelope Antipad Containment/Disjointness Pruning -/

/-- Unconditional low-`x2` antipad pruning (`0` assumptions on `b`): `ap.x2 < splitX ≤ b.x2` forces `false`. -/
theorem antipadSplitByX2_prunes_low_bucket_unconditionally (splitX : Int) (b ap : Box2DUm)
    (hApLt : intLtBool ap.x2 splitX = true) (hBoxGe : intLeBool splitX b.x2 = true) :
    boxContainedBool b ap = false := by
  have antipadNatBle_false_of_lt_le :
      ∀ (a k c : Nat), Nat.ble (a + 1) k = true → Nat.ble k c = true → Nat.ble c a = false := by
    intro a; induction a with
    | zero =>
      intro k c h1 h2; cases k with
      | zero => exact Bool.noConfusion h1
      | succ _ =>
        cases c with
        | zero => exact Bool.noConfusion h2
        | succ _ => rfl
    | succ a0 ih =>
      intro k c h1 h2; cases k with
      | zero => exact Bool.noConfusion h1
      | succ k0 =>
        cases c with
        | zero => exact Bool.noConfusion h2
        | succ c0 => exact ih k0 c0 h1 h2
  have antipadIntLe_false_of_lt_le :
      ∀ (a s c : Int), intLtBool a s = true → intLeBool s c = true → intLeBool c a = false := fun
    | .ofNat m, .ofNat k, .ofNat n, h1, h2 => antipadNatBle_false_of_lt_le m k n h1 h2
    | .ofNat _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | .negSucc _, .ofNat _, .ofNat _, _, _ => rfl
    | .negSucc _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .negSucc _, .negSucc _, .ofNat _, _, _ => rfl
    | .negSucc m, .negSucc k, .negSucc n, h1, h2 => antipadNatBle_false_of_lt_le n (k + 1) m h2 h1
  have hAnd : ∀ (c1 : Bool), (c1 && false && intLeBool ap.y1 b.y1 && intLeBool b.y2 ap.y2) = false := by
    intro c1; cases c1 <;> rfl
  exact Eq.trans (congrArg (fun c2 => intLeBool ap.x1 b.x1 && c2 && intLeBool ap.y1 b.y1 && intLeBool b.y2 ap.y2)
    (antipadIntLe_false_of_lt_le ap.x2 splitX b.x2 hApLt hBoxGe)) (hAnd (intLeBool ap.x1 b.x1))

/-- Symmetric high-`x1` antipad pruning (`0` assumptions on `b`): `b.x1 ≤ splitX < ap.x1` forces `false`. -/
theorem antipadSplitByX1_prunes_high_bucket_unconditionally (splitX : Int) (b ap : Box2DUm)
    (hApGt : intLtBool splitX ap.x1 = true) (hBoxLe : intLeBool b.x1 splitX = true) :
    boxContainedBool b ap = false := by
  have antipadNatBle_false_of_lt_le :
      ∀ (a k c : Nat), Nat.ble (a + 1) k = true → Nat.ble k c = true → Nat.ble c a = false := by
    intro a; induction a with
    | zero =>
      intro k c h1 h2; cases k with
      | zero => exact Bool.noConfusion h1
      | succ _ =>
        cases c with
        | zero => exact Bool.noConfusion h2
        | succ _ => rfl
    | succ a0 ih =>
      intro k c h1 h2; cases k with
      | zero => exact Bool.noConfusion h1
      | succ k0 =>
        cases c with
        | zero => exact Bool.noConfusion h2
        | succ c0 => exact ih k0 c0 h1 h2
  have antipadIntLe_false_of_le_lt :
      ∀ (a s c : Int), intLeBool a s = true → intLtBool s c = true → intLeBool c a = false := fun
    | .ofNat m, .ofNat k, .ofNat n, h1, h2 => antipadNatBle_false_of_lt_le m (k + 1) n h1 h2
    | .ofNat _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | .negSucc _, .ofNat _, .ofNat _, _, _ => rfl
    | .negSucc _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .negSucc _, .negSucc _, .ofNat _, _, _ => rfl
    | .negSucc m, .negSucc k, .negSucc n, h1, h2 => antipadNatBle_false_of_lt_le n k m h2 h1
  exact congrArg (fun c1 => c1 && intLeBool b.x2 ap.x2 && intLeBool ap.y1 b.y1 && intLeBool b.y2 ap.y2)
    (antipadIntLe_false_of_le_lt b.x1 splitX ap.x1 hBoxLe hApGt)

/-- Three-way spatial antipad partition around `x = splitX` (`lowX2`, `highX1`, and straddling `spanX`). -/
structure SpatialBucketedAntipads where
  splitX : Int
  lowX2  : List Box2DUm
  highX1 : List Box2DUm
  spanX  : List Box2DUm

private def insertSpatialAntipadBucket (ap : Box2DUm) (acc : SpatialBucketedAntipads) : SpatialBucketedAntipads :=
  bif intLtBool ap.x2 acc.splitX then
    { splitX := acc.splitX, lowX2 := ap :: acc.lowX2, highX1 := acc.highX1, spanX := acc.spanX }
  else bif intLtBool acc.splitX ap.x1 then
    { splitX := acc.splitX, lowX2 := acc.lowX2, highX1 := ap :: acc.highX1, spanX := acc.spanX }
  else { splitX := acc.splitX, lowX2 := acc.lowX2, highX1 := acc.highX1, spanX := ap :: acc.spanX }

/-- Partition `aps` around vertical split line `splitX` in a single structural pass. -/
def buildSpatialBucketedAntipads (splitX : Int) : List Box2DUm → SpatialBucketedAntipads
  | [] => { splitX := splitX, lowX2 := [], highX1 := [], spanX := [] }
  | ap :: rest => insertSpatialAntipadBucket ap (buildSpatialBucketedAntipads splitX rest)

/-- Pruned `whnf` containment query skipping `lowX2` when `splitX ≤ b.x2` and `highX1` when `b.x1 ≤ splitX`. -/
def queryBucketedAntipadsContain (buckets : SpatialBucketedAntipads) (b : Box2DUm) : Bool :=
  (bif intLeBool buckets.splitX b.x2 then false else buckets.lowX2.any (fun ap => boxContainedBool b ap)) ||
  (bif intLeBool b.x1 buckets.splitX then false else buckets.highX1.any (fun ap => boxContainedBool b ap)) ||
  buckets.spanX.any (fun ap => boxContainedBool b ap)

private theorem queryBucketedAntipads_insert (ap : Box2DUm) (acc : SpatialBucketedAntipads) (b : Box2DUm) :
    queryBucketedAntipadsContain (insertSpatialAntipadBucket ap acc) b =
      (boxContainedBool b ap || queryBucketedAntipadsContain acc b) := by
  have hCons : ∀ (f : Box2DUm → Bool) (xs : List Box2DUm), (ap :: xs).any f = (f ap || xs.any f) :=
    fun _ _ => rfl
  have hGated : ∀ (g : Bool) (xs : List Box2DUm), (g = true → boxContainedBool b ap = false) →
      (bif g then false else (ap :: xs).any (fun x => boxContainedBool b x)) =
        (boxContainedBool b ap || bif g then false else xs.any (fun x => boxContainedBool b x)) := by
    intro g xs hg
    cases g with
    | false => exact hCons (fun x => boxContainedBool b x) xs
    | true => exact Eq.symm (congrArg (fun p => p || false) (hg rfl))
  cases acc with
  | mk sx l h s =>
    let f : Box2DUm → Bool := fun x => boxContainedBool b x
    let cL : Bool := bif intLeBool sx b.x2 then false else l.any f
    let cH : Bool := bif intLeBool b.x1 sx then false else h.any f
    show queryBucketedAntipadsContain
      (bif intLtBool ap.x2 sx then { splitX := sx, lowX2 := ap :: l, highX1 := h, spanX := s }
       else bif intLtBool sx ap.x1 then { splitX := sx, lowX2 := l, highX1 := ap :: h, spanX := s }
       else { splitX := sx, lowX2 := l, highX1 := h, spanX := ap :: s }) b = (f ap || (cL || cH || s.any f))
    cases hLt2 : intLtBool ap.x2 sx
    case true =>
      have hOr1 : ∀ (p q r t : Bool), ((p || q) || r || t) = (p || (q || r || t)) := by
        intro p q r t; cases p <;> cases q <;> cases r <;> cases t <;> rfl
      exact Eq.trans (congrArg (fun u => u || cH || s.any f) (hGated (intLeBool sx b.x2) l
        (antipadSplitByX2_prunes_low_bucket_unconditionally sx b ap hLt2))) (hOr1 (f ap) cL cH (s.any f))
    case false =>
      cases hLt1 : intLtBool sx ap.x1
      case true =>
        have hOr2 : ∀ (p q r t : Bool), (q || (p || r) || t) = (p || (q || r || t)) := by
          intro p q r t; cases p <;> cases q <;> cases r <;> cases t <;> rfl
        exact Eq.trans (congrArg (fun u => cL || u || s.any f) (hGated (intLeBool b.x1 sx) h
          (antipadSplitByX1_prunes_high_bucket_unconditionally sx b ap hLt1))) (hOr2 (f ap) cL cH (s.any f))
      case false =>
        have hOr3 : ∀ (p q r t : Bool), (q || r || (p || t)) = (p || (q || r || t)) := by
          intro p q r t; cases p <;> cases q <;> cases r <;> cases t <;> rfl
        exact Eq.trans (congrArg (fun u => cL || cH || u) (hCons f s)) (hOr3 (f ap) cL cH (s.any f))

/-- Exact `Bool` equality between midpoint-bucketed antipad query and `aps.any (boxContainedBool b)`. -/
theorem spatialBucketedAntipadContain_eq_any_boxContained (splitX : Int) (aps : List Box2DUm) (b : Box2DUm) :
    queryBucketedAntipadsContain (buildSpatialBucketedAntipads splitX aps) b =
      aps.any (fun ap => boxContainedBool b ap) := by
  have hCons : ∀ (f : Box2DUm → Bool) (a : Box2DUm) (xs : List Box2DUm), (a :: xs).any f = (f a || xs.any f) :=
    fun _ _ _ => rfl
  induction aps with
  | nil =>
    show ((bif intLeBool splitX b.x2 then false else false) || (bif intLeBool b.x1 splitX then false else false) || false) = false
    cases intLeBool splitX b.x2 <;> cases intLeBool b.x1 splitX <;> rfl
  | cons ap rest ih =>
    exact Eq.trans (queryBucketedAntipads_insert ap (buildSpatialBucketedAntipads splitX rest) b)
      (Eq.trans (congrArg (fun r => boxContainedBool b ap || r) ih) (Eq.symm (hCons (fun x => boxContainedBool b x) ap rest)))

/-- If `ap` lies inside bucket `env` and `b` is disjoint from `env`, then `b` and `ap` are bilaterally disjoint. -/
theorem boxDisjointBool_of_antipadEnvelope_disjoint (b ap env : Box2DUm)
    (hIn : boxContainedBool ap env = true) (hDisj : boxDisjointBool b env = true) :
    boxDisjointBool b ap = true ∧ boxDisjointBool ap b = true := by
  have envNatBle_trans :
      ∀ (a k c : Nat), Nat.ble a k = true → Nat.ble k c = true → Nat.ble a c = true := by
    intro a; induction a with
    | zero => intro _ c _ _; cases c <;> rfl
    | succ a0 ih =>
      intro k c hab hbc; cases k with
      | zero => exact Bool.noConfusion hab
      | succ k0 =>
        cases c with
        | zero => exact Bool.noConfusion hbc
        | succ c0 => exact ih k0 c0 hab hbc
  have envIntLt_of_lt_le :
      ∀ (a s c : Int), intLtBool a s = true → intLeBool s c = true → intLtBool a c = true := fun
    | .ofNat m, .ofNat k, .ofNat n, h1, h2 => envNatBle_trans (m + 1) k n h1 h2
    | .ofNat _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | .negSucc _, .ofNat _, .ofNat _, _, _ => rfl
    | .negSucc _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .negSucc _, .negSucc _, .ofNat _, _, _ => rfl
    | .negSucc m, .negSucc k, .negSucc n, h1, h2 => envNatBle_trans (n + 1) (k + 1) m h2 h1
  have envIntLt_of_le_lt :
      ∀ (a s c : Int), intLeBool a s = true → intLtBool s c = true → intLtBool a c = true := fun
    | .ofNat m, .ofNat k, .ofNat n, h1, h2 => envNatBle_trans (m + 1) (k + 1) n h1 h2
    | .ofNat _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .ofNat _, .negSucc _, _, h1, _ => Bool.noConfusion h1
    | .negSucc _, .ofNat _, .ofNat _, _, _ => rfl
    | .negSucc _, .ofNat _, .negSucc _, _, h2 => Bool.noConfusion h2
    | .negSucc _, .negSucc _, .ofNat _, _, _ => rfl
    | .negSucc m, .negSucc k, .negSucc n, h1, h2 => envNatBle_trans (n + 1) k m h2 h1
  have hAnd : ∀ (c1 c2 c3 c4 : Bool), (c1 && c2 && c3 && c4) = true →
      (c1 = true ∧ c2 = true) ∧ (c3 = true ∧ c4 = true) := by
    intro c1 c2 c3 c4 h
    cases c1 with
    | false => exact Bool.noConfusion h
    | true =>
      cases c2 with
      | false => exact Bool.noConfusion h
      | true =>
        cases c3 with
        | false => exact Bool.noConfusion h
        | true => exact ⟨⟨rfl, rfl⟩, ⟨rfl, h⟩⟩
  have hOr : ∀ (d1 d2 d3 d4 e1 e2 e3 e4 : Bool),
      (d1 = true → e1 = true) → (d2 = true → e2 = true) → (d3 = true → e3 = true) →
      (d4 = true → e4 = true) → (d1 || d2 || d3 || d4) = true → (e1 || e2 || e3 || e4) = true := by
    intro d1 d2 d3 d4 e1 e2 e3 e4 f1 f2 f3 f4 hd
    cases d1 with
    | true => exact congrArg (fun u => u || e2 || e3 || e4) (f1 rfl)
    | false =>
      cases d2 with
      | true => exact Eq.trans (congrArg (fun u => e1 || u || e3 || e4) (f2 rfl)) (by cases e1 <;> rfl)
      | false =>
        cases d3 with
        | true => exact Eq.trans (congrArg (fun u => e1 || e2 || u || e4) (f3 rfl)) (by cases e1 <;> cases e2 <;> rfl)
        | false =>
          cases d4 with
          | true => exact Eq.trans (congrArg (fun u => e1 || e2 || e3 || u) (f4 rfl)) (by cases e1 <;> cases e2 <;> cases e3 <;> rfl)
          | false => exact Bool.noConfusion hd
  have hc := hAnd (intLeBool env.x1 ap.x1) (intLeBool ap.x2 env.x2) (intLeBool env.y1 ap.y1) (intLeBool ap.y2 env.y2) hIn
  have hLeft : boxDisjointBool b ap = true :=
    hOr (intLtBool b.x2 env.x1) (intLtBool env.x2 b.x1) (intLtBool b.y2 env.y1) (intLtBool env.y2 b.y1)
      (intLtBool b.x2 ap.x1) (intLtBool ap.x2 b.x1) (intLtBool b.y2 ap.y1) (intLtBool ap.y2 b.y1)
      (fun h => envIntLt_of_lt_le b.x2 env.x1 ap.x1 h hc.1.1) (fun h => envIntLt_of_le_lt ap.x2 env.x2 b.x1 hc.1.2 h)
      (fun h => envIntLt_of_lt_le b.y2 env.y1 ap.y1 h hc.2.1) (fun h => envIntLt_of_le_lt ap.y2 env.y2 b.y1 hc.2.2 h) hDisj
  have hSymm : boxDisjointBool b ap = boxDisjointBool ap b := by
    unfold boxDisjointBool
    cases intLtBool b.x2 ap.x1 <;> cases intLtBool ap.x2 b.x1 <;>
      cases intLtBool b.y2 ap.y1 <;> cases intLtBool ap.y2 b.y1 <;> rfl
  exact ⟨hLeft, hSymm ▸ hLeft⟩

/-- Spatial envelope bucket pairing a bounding box `envelope` with its member `antipads`. -/
structure AntipadSpatialBucket where
  envelope : Box2DUm
  antipads : List Box2DUm

/-- Validity predicate certifying every antipad in each bucket lies inside that bucket's `envelope`. -/
def validAntipadBucketsBool : List AntipadSpatialBucket → Bool
  | [] => true
  | bk :: rest => bk.antipads.all (fun ap => boxContainedBool ap bk.envelope) && validAntipadBucketsBool rest

/-- Flatten a list of spatial antipad buckets into a single antipad list. -/
def flattenAntipadBuckets : List AntipadSpatialBucket → List Box2DUm
  | [] => []
  | bk :: rest => bk.antipads ++ flattenAntipadBuckets rest

/-- Flat overlap check testing whether `b` overlaps at least one antipad in `aps`. -/
def excisedPourTouchesBox (aps : List Box2DUm) (b : Box2DUm) : Bool :=
  aps.any (fun ap => !boxDisjointBool b ap)

/-- Envelope-pruned spatial bucket overlap check skipping entire buckets disjoint from `b`. -/
def bucketedAntipadPruning : List AntipadSpatialBucket → Box2DUm → Bool
  | [], _ => false
  | bk :: rest, b =>
    (bif boxDisjointBool b bk.envelope then false else excisedPourTouchesBox bk.antipads b) || bucketedAntipadPruning rest b

private theorem excisedPourTouchesBox_append (b : Box2DUm) : ∀ (xs ys : List Box2DUm),
    excisedPourTouchesBox (xs ++ ys) b = (excisedPourTouchesBox xs b || excisedPourTouchesBox ys b)
  | [], _ => rfl
  | ap :: rest, ys => by
    have hCons : ∀ (f : Box2DUm → Bool) (a : Box2DUm) (l : List Box2DUm), (a :: l).any f = (f a || l.any f) :=
      fun _ _ _ => rfl
    have hAssoc : ∀ (p q r : Bool), (p || (q || r)) = ((p || q) || r) := by
      intro p q r; cases p <;> cases q <;> cases r <;> rfl
    let f : Box2DUm → Bool := fun x => !boxDisjointBool b x
    exact Eq.trans (hCons f ap (rest ++ ys)) (Eq.trans (congrArg (fun u => f ap || u) (excisedPourTouchesBox_append b rest ys))
      (Eq.trans (hAssoc (f ap) (excisedPourTouchesBox rest b) (excisedPourTouchesBox ys b))
        (congrArg (fun u => u || excisedPourTouchesBox ys b) (Eq.symm (hCons f ap rest)))))

private theorem excisedPourTouchesBox_false_of_disjoint_env (b env : Box2DUm) (hDisj : boxDisjointBool b env = true) :
    ∀ (aps : List Box2DUm), aps.all (fun ap => boxContainedBool ap env) = true → excisedPourTouchesBox aps b = false
  | [], _ => rfl
  | ap :: rest, hAll => by
    have hConsAny : ∀ (f : Box2DUm → Bool) (a : Box2DUm) (l : List Box2DUm), (a :: l).any f = (f a || l.any f) :=
      fun _ _ _ => rfl
    have hConsAll : ∀ (g : Box2DUm → Bool) (a : Box2DUm) (l : List Box2DUm), (a :: l).all g = (g a && l.all g) :=
      fun _ _ _ => rfl
    have hAnd2 : ∀ (p q : Bool), (p && q) = true → p = true ∧ q = true := by
      intro p q h; cases p with | false => exact Bool.noConfusion h | true => exact ⟨rfl, h⟩
    have hSplit := hAnd2 (boxContainedBool ap env) (rest.all (fun x => boxContainedBool x env))
      (Eq.trans (Eq.symm (hConsAll (fun x => boxContainedBool x env) ap rest)) hAll)
    exact Eq.trans (hConsAny (fun x => !boxDisjointBool b x) ap rest) (Eq.trans
      (congrArg (fun u => !u || excisedPourTouchesBox rest b) (boxDisjointBool_of_antipadEnvelope_disjoint b ap env hSplit.1 hDisj).1)
      (excisedPourTouchesBox_false_of_disjoint_env b env hDisj rest hSplit.2))

/-- Exact `Bool` equivalence between envelope-pruned spatial bucket scan and flat `excisedPourTouchesBox`. -/
theorem bucketedAntipadPruning_eq_excisedPourTouchesBox (b : Box2DUm) :
    ∀ (buckets : List AntipadSpatialBucket), validAntipadBucketsBool buckets = true →
      bucketedAntipadPruning buckets b = excisedPourTouchesBox (flattenAntipadBuckets buckets) b
  | [], _ => rfl
  | bk :: rest, hValid => by
    have hAnd2 : ∀ (p q : Bool), (p && q) = true → p = true ∧ q = true := by
      intro p q h; cases p with | false => exact Bool.noConfusion h | true => exact ⟨rfl, h⟩
    have hSplit := hAnd2 (bk.antipads.all (fun ap => boxContainedBool ap bk.envelope)) (validAntipadBucketsBool rest) hValid
    have hHead : (bif boxDisjointBool b bk.envelope then false else excisedPourTouchesBox bk.antipads b) =
        excisedPourTouchesBox bk.antipads b := by
      cases hD : boxDisjointBool b bk.envelope
      case false => rfl
      case true => exact Eq.symm (excisedPourTouchesBox_false_of_disjoint_env b bk.envelope hD bk.antipads hSplit.1)
    exact Eq.trans (congrArg (fun u => u || bucketedAntipadPruning rest b) hHead)
      (Eq.trans (congrArg (fun v => excisedPourTouchesBox bk.antipads b || v)
        (bucketedAntipadPruning_eq_excisedPourTouchesBox b rest hSplit.2))
        (Eq.symm (excisedPourTouchesBox_append b bk.antipads (flattenAntipadBuckets rest))))

/-! ## 7. Single-Pass Trace Fold-Fusion & Per-Net Resistance/Pin-Count Association Tables -/

/-- Single-pass fused Gate-3 trace-keepout + Gate-6 zero-acid-trap Manhattan orthogonality check. -/
def checkFusedTraceKeepoutAndAcidTrapBool (b : RoutedPcbaBoard) (insetUm : Nat) : Bool :=
  let insetBox := boardEdgeInsetBox b.boardWUm b.boardHUm insetUm
  b.traces.all fun t =>
    boxContainedBool (traceSegBox t 0) insetBox &&
    (((t.x1Um == t.x2Um) || (t.y1Um == t.y2Um)) &&
     !((t.x1Um == t.x2Um) && (t.y1Um == t.y2Um)) && Nat.ble 250 t.widthUm)

/-- Single-pass trace-keepout + Manhattan orthogonality fusion equals the 2-pass conjunction (`0` axioms). -/
theorem fusedTraceKeepoutAndOrthogonal_eq_conj (b : RoutedPcbaBoard) (insetUm : Nat) :
    checkFusedTraceKeepoutAndAcidTrapBool b insetUm =
      (b.traces.all (fun t => boxContainedBool (traceSegBox t 0) (boardEdgeInsetBox b.boardWUm b.boardHUm insetUm)) &&
       checkZeroAcidTrapOrthogonalTracesBool b) := by
  have hAllConj : ∀ (p q : RoutedTraceSeg → Bool) (xs : List RoutedTraceSeg),
      xs.all (fun t => p t && q t) = (xs.all p && xs.all q) := by
    intro p q xs; induction xs with
    | nil => rfl
    | cons x rest ih =>
      change ((p x && q x) && rest.all (fun t => p t && q t)) = ((p x && rest.all p) && (q x && rest.all q))
      rw [ih]; cases p x <;> cases q x <;> cases rest.all p <;> cases rest.all q <;> rfl
  exact hAllConj (fun t => boxContainedBool (traceSegBox t 0) (boardEdgeInsetBox b.boardWUm b.boardHUm insetUm))
    (fun t => ((t.x1Um == t.x2Um) || (t.y1Um == t.y2Um)) &&
      !((t.x1Um == t.x2Um) && (t.y1Um == t.y2Um)) && Nat.ble 250 t.widthUm) b.traces

/-- Accumulate `delta` into bucket `nid` of a compact `(netId, total)` association table. -/
def addNetTableBucket (nid delta : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(nid, delta)]
  | (k, v) :: rest =>
    if k == nid then (k, v + delta) :: rest else (k, v) :: addNetTableBucket nid delta rest

/-- Lookup per-net accumulated resistance (mΩ) or pin count in a `(netId, total)` table (`0` default). -/
def lookupNetResMohm : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k, v) :: rest, nid => if k == nid then v else lookupNetResMohm rest nid

/-- Single-pass per-net copper trace resistance table builder over `traces` (`1` scan total). -/
def buildNetTraceResTable (traces : List RoutedTraceSeg) : List (Nat × Nat) :=
  traces.foldl (fun tbl t => addNetTableBucket t.netId (traceSegResistanceMohm t) tbl) []

/-- Single-pass per-net pad/pin-count association table builder over `pads` (`1` scan total). -/
def buildNetPinCountTable (pads : List PlacedWorldPad) : List (Nat × Nat) :=
  pads.foldl (fun tbl p => addNetTableBucket p.netId 1 tbl) []

/-- Single-pass `(netId, accum)` table construction matches `netExtractedTraceResMohm` & pad counts (`0` axioms). -/
theorem singlePassNetResTable_lookup_eq_netExtractedTraceResMohm (b : RoutedPcbaBoard) (nid : Nat) :
    lookupNetResMohm (buildNetTraceResTable b.traces) nid = netExtractedTraceResMohm b nid ∧
    lookupNetResMohm (buildNetPinCountTable b.worldPads) nid =
      (b.worldPads.filter (fun p => p.netId == nid)).length := by
  have hBeqRefl : ∀ (a : Nat), (a == a) = true := fun _ => decide_eq_true rfl
  have hBeqEq : ∀ (a c : Nat), (a == c) = true → a = c := fun _ _ h => of_decide_eq_true h
  have hLookupAdd : ∀ (tId delta qId : Nat) (tbl : List (Nat × Nat)),
      lookupNetResMohm (addNetTableBucket tId delta tbl) qId =
        if tId == qId then lookupNetResMohm tbl qId + delta else lookupNetResMohm tbl qId := by
    intro tId delta qId tbl; induction tbl with
    | nil =>
      change (if tId == qId then delta else 0) = (if tId == qId then 0 + delta else 0); rw [Nat.zero_add]
    | cons kv rest ih =>
      cases kv with
      | mk k v =>
        change lookupNetResMohm (if k == tId then (k, v + delta) :: rest
            else (k, v) :: addNetTableBucket tId delta rest) qId =
          if tId == qId then (if k == qId then v else lookupNetResMohm rest qId) + delta
          else (if k == qId then v else lookupNetResMohm rest qId)
        cases hkt : (k == tId) with
        | true =>
          change (if k == qId then v + delta else lookupNetResMohm rest qId) =
            if tId == qId then (if k == qId then v else lookupNetResMohm rest qId) + delta
            else (if k == qId then v else lookupNetResMohm rest qId)
          rw [hBeqEq k tId hkt]; cases (tId == qId) <;> rfl
        | false =>
          change (if k == qId then v else lookupNetResMohm (addNetTableBucket tId delta rest) qId) =
            if tId == qId then (if k == qId then v else lookupNetResMohm rest qId) + delta
            else (if k == qId then v else lookupNetResMohm rest qId)
          rw [ih]; cases hkq : (k == qId) with
          | false => cases (tId == qId) <;> rfl
          | true =>
            cases htq : (tId == qId) with
            | false => rfl
            | true => rw [hBeqEq k qId hkq, hBeqEq tId qId htq, hBeqRefl qId] at hkt; exact nomatch hkt
  have hFoldBucket : ∀ {α : Type} (keyOf valOf : α → Nat) (qId : Nat) (xs : List α) (tbl : List (Nat × Nat)),
      lookupNetResMohm (xs.foldl (fun acc x => addNetTableBucket (keyOf x) (valOf x) acc) tbl) qId =
        (xs.filter (fun x => keyOf x == qId)).foldl (fun acc x => acc + valOf x) (lookupNetResMohm tbl qId) := by
    intro α keyOf valOf qId xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro tbl
      change lookupNetResMohm (rest.foldl (fun acc y => addNetTableBucket (keyOf y) (valOf y) acc)
          (addNetTableBucket (keyOf x) (valOf x) tbl)) qId =
        (match keyOf x == qId with
         | true => x :: rest.filter (fun y => keyOf y == qId)
         | false => rest.filter (fun y => keyOf y == qId)).foldl (fun acc y => acc + valOf y) (lookupNetResMohm tbl qId)
      rw [ih (addNetTableBucket (keyOf x) (valOf x) tbl), hLookupAdd (keyOf x) (valOf x) qId tbl]
      cases (keyOf x == qId) <;> rfl
  have hAddOneRight : ∀ (a m : Nat), (a + 1) + m = a + (m + 1) := fun a m => by
    induction m with
    | zero => rfl
    | succ _ ih => exact congrArg Nat.succ ih
  have hFoldOnes : ∀ (ys : List PlacedWorldPad) (acc : Nat), ys.foldl (fun c _ => c + 1) acc = acc + ys.length := by
    intro ys; induction ys with
    | nil => intro _; rfl
    | cons _ rest ih =>
      intro acc; change rest.foldl (fun c _ => c + 1) (acc + 1) = acc + (rest.length + 1)
      rw [ih (acc + 1)]; exact hAddOneRight acc rest.length
  refine ⟨hFoldBucket (fun t : RoutedTraceSeg => t.netId) traceSegResistanceMohm nid b.traces [], ?_⟩
  have hPin := hFoldBucket (fun p : PlacedWorldPad => p.netId) (fun _ => 1) nid b.worldPads []
  change lookupNetResMohm (buildNetPinCountTable b.worldPads) nid =
    (b.worldPads.filter (fun p => p.netId == nid)).foldl (fun c _ => c + 1) 0 at hPin
  rw [hPin, hFoldOnes (b.worldPads.filter (fun p => p.netId == nid)) 0, Nat.zero_add]

end AxiomaticCircuits.TurnkeyPcba
