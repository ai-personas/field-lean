import FieldLean.Hardware.TurnkeyPcbaComplexSystems

set_option autoImplicit false

/-!
# Turnkey PCBA Kernel-Reflection Trees, Bitpacked SKU Words, Difference Lists & Witness-Vector Acceleration

Zero-axiom constructive `whnf` build-time acceleration theorems for `O(N log N)` sorted `Nat`
distinctness, logarithmic-depth balanced Boolean conjunction reflection trees, trailing-zero-stripped
`CompactSkuWord` bitmasks, scalar-first short-circuit schematic filtering, `O(1)` function-space
difference-list serialization, positional witness-vector catalog membership (`O(N)` vs `O(N^2)`),
`O(1)`-stack tail-recursive list combinators, and scalar-guarded unique-key record equality (`0` axioms).
-/

namespace AxiomaticCircuits.TurnkeyPcba

/-- Linear-time (`O(N)`) adjacent strict-ascending check on `List Nat` via kernel `Nat.ble`. -/
def isStrictlyAscendingNatBool : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictlyAscendingNatBool (b :: rest)

/-- Duplicate-preserving ordered insertion into `List Nat` via kernel `Nat.ble`. -/
def insertNatAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => cond (Nat.ble x y) (x :: y :: ys) (y :: insertNatAsc x ys)

/-- Structural duplicate-preserving ascending sort on `List Nat`. -/
def sortNatAsc : List Nat → List Nat
  | [] => []
  | x :: xs => insertNatAsc x (sortNatAsc xs)

private def countNat (a : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => cond (Nat.beq a y) (countNat a ys + 1) (countNat a ys)

private theorem strictlyAscendingNatBool_count_bridge :
    (∀ (ys : List Nat) (a : Nat), isStrictlyAscendingNatBool ys = true → Nat.ble (countNat a ys) 1 = true) ∧
    (∀ (zs : List Nat), (∀ (a : Nat), Nat.ble (countNat a zs) 1 = true) → allDistinctNat zs = true) ∧
    (∀ (zs : List Nat) (a : Nat), countNat a (sortNatAsc zs) = countNat a zs) := by
  have hAndL (u v : Bool) : (u && v) = true → u = true := match u with | false => fun h => nomatch h | true => fun _ => rfl
  have hAndR (u v : Bool) : (u && v) = true → v = true := match u with | false => fun h => nomatch h | true => fun h => h
  have hBeqRefl (a : Nat) : Nat.beq a a = true := by induction a with | zero => rfl | succ _ iha => exact iha
  have hBleOne (n : Nat) : Nat.ble (n + 1) 1 = true → n = 0 := match n with | 0 => fun _ => rfl | _ + 1 => fun h => nomatch h
  have hCnt (a y : Nat) (zs : List Nat) {q : Bool} (h : Nat.beq a y = q) :
      countNat a (y :: zs) = cond q (countNat a zs + 1) (countNat a zs) :=
    congrArg (fun b => cond b (countNat a zs + 1) (countNat a zs)) h
  have hTrans (a : Nat) : ∀ (b c : Nat),
      Nat.ble (a + 1) b = true → Nat.ble (b + 1) c = true → Nat.ble (a + 1) c = true := by
    induction a with
    | zero => intro _ c; exact match c with | 0 => fun _ h => nomatch h | 1 => fun _ _ => rfl | _ + 2 => fun _ _ => rfl
    | succ _ iha =>
      intro b c; exact match b, c with
        | 0, _ => fun h _ => nomatch h | _ + 1, 0 => fun _ h => nomatch h | b' + 1, c' + 1 => iha b' c'
  have hLtNe (a : Nat) : ∀ (b : Nat), Nat.ble (a + 1) b = true → Nat.beq a b = false := by
    induction a with
    | zero => intro b; exact match b with | 0 => fun h => nomatch h | _ + 1 => fun _ => rfl
    | succ _ iha => intro b; exact match b with | 0 => fun h => nomatch h | b' + 1 => iha b'
  have hEqOfBeq (a : Nat) : ∀ (b : Nat), Nat.beq a b = true → a = b := by
    induction a with
    | zero => intro b; exact match b with | 0 => fun _ => rfl | _ + 1 => fun h => nomatch h
    | succ _ iha => intro b; exact match b with | 0 => fun h => nomatch h | b' + 1 => fun h => congrArg Nat.succ (iha b' h)
  have hLtZero (ys : List Nat) (a : Nat) : ∀ (b : Nat), Nat.ble (a + 1) b = true →
      isStrictlyAscendingNatBool (b :: ys) = true → countNat a (b :: ys) = 0 := by
    induction ys with
    | nil => intro b hab _; exact hCnt a b [] (hLtNe a b hab)
    | cons c rest ih =>
      intro b hab hAsc; change (Nat.ble (b + 1) c && isStrictlyAscendingNatBool (c :: rest)) = true at hAsc
      exact Eq.trans (hCnt a b (c :: rest) (hLtNe a b hab)) (ih c (hTrans a b c hab (hAndL _ _ hAsc)) (hAndR _ _ hAsc))
  have hAscCount (ys : List Nat) (a : Nat) :
      isStrictlyAscendingNatBool ys = true → Nat.ble (countNat a ys) 1 = true := by
    induction ys with
    | nil => intro _; rfl
    | cons b ys' ih =>
      cases ys' with
      | nil => intro _; dsimp only [countNat]; cases Nat.beq a b with | true => rfl | false => rfl
      | cons c rest =>
        intro hAsc; change (Nat.ble (b + 1) c && isStrictlyAscendingNatBool (c :: rest)) = true at hAsc
        cases hEq : Nat.beq a b with
        | false => exact Eq.trans (congrArg (fun n => Nat.ble n 1) (hCnt a b (c :: rest) hEq)) (ih (hAndR _ _ hAsc))
        | true =>
          have hZ := Eq.trans (congrArg (fun u => countNat u (c :: rest)) (hEqOfBeq a b hEq))
            (hLtZero rest b c (hAndL _ _ hAsc) (hAndR _ _ hAsc))
          exact congrArg (fun n => Nat.ble n 1) (Eq.trans (hCnt a b (c :: rest) hEq) (congrArg (fun n => n + 1) hZ))
  have hZeroNotEl (ys : List Nat) (a : Nat) : countNat a ys = 0 → ys.contains a = false := by
    induction ys with
    | nil => intro _; rfl
    | cons y rest ih =>
      intro hC
      dsimp only [countNat] at hC
      cases hNat : Nat.beq a y with
      | true => rw [hNat] at hC; exact nomatch hC
      | false =>
        rw [hNat] at hC
        change ((a == y) || rest.contains a) = false
        cases hBeq : (a == y) with
        | false => exact ih hC
        | true => rw [(of_decide_eq_true hBeq : a = y), hBeqRefl y] at hNat; exact nomatch hNat
  have hCountDist (zs : List Nat) :
      (∀ (a : Nat), Nat.ble (countNat a zs) 1 = true) → allDistinctNat zs = true := by
    induction zs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hBd
      have hS0 := Eq.symm (hCnt x x rest (hBeqRefl x))
      have hZero := hBleOne (countNat x rest) (Eq.trans (congrArg (fun n => Nat.ble n 1) hS0) (hBd x))
      have hTlBd : ∀ (a : Nat), Nat.ble (countNat a rest) 1 = true := fun a =>
        match hAx : Nat.beq a x with
        | false => Eq.trans (congrArg (fun n => Nat.ble n 1) (Eq.symm (hCnt a x rest hAx))) (hBd a)
        | true =>
          have hC := Eq.symm (hCnt a x rest hAx)
          congrArg (fun n => Nat.ble n 1) (hBleOne _ (Eq.trans (congrArg (fun n => Nat.ble n 1) hC) (hBd a)))
      cases rest with
      | nil => rfl
      | cons y ys =>
        exact Eq.trans (congrArg (fun q => !q && allDistinctNat (y :: ys)) (hZeroNotEl (y :: ys) x hZero)) (ih hTlBd)
  have hCountIns (ys : List Nat) (a x : Nat) : countNat a (insertNatAsc x ys) = countNat a (x :: ys) := by
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      dsimp only [insertNatAsc]; cases Nat.ble x y with
      | true => rfl
      | false =>
        refine Eq.trans (congrArg (fun n => cond (Nat.beq a y) (n + 1) n) ih) ?_
        dsimp only [countNat]; cases Nat.beq a x with
        | true => cases Nat.beq a y with | true => rfl | false => rfl
        | false => cases Nat.beq a y with | true => rfl | false => rfl
  have hCountSort (zs : List Nat) (a : Nat) : countNat a (sortNatAsc zs) = countNat a zs := by
    induction zs with
    | nil => rfl
    | cons x rest ih => exact Eq.trans (hCountIns (sortNatAsc rest) a x) (congrArg (fun n => cond (Nat.beq a x) (n + 1) n) ih)
  exact ⟨hAscCount, hCountDist, hCountSort⟩

/-- Any `List Nat` passing `isStrictlyAscendingNatBool` has pairwise distinct elements (`0` axioms). -/
theorem strictlyAscendingNatBool_implies_allDistinctNat (xs : List Nat) :
    isStrictlyAscendingNatBool xs = true → allDistinctNat xs = true :=
  fun hAsc => strictlyAscendingNatBool_count_bridge.2.1 xs (fun a => strictlyAscendingNatBool_count_bridge.1 xs a hAsc)

/-- Verifying `isStrictlyAscendingNatBool` on duplicate-preserving `sortNatAsc xs` certifies `allDistinctNat xs = true`. -/
theorem sortedNatStrictAdjacent_certifies_allDistinctNat (xs : List Nat) :
    isStrictlyAscendingNatBool (sortNatAsc xs) = true → allDistinctNat xs = true :=
  fun hSort => strictlyAscendingNatBool_count_bridge.2.1 xs fun a =>
    Eq.trans (congrArg (fun n => Nat.ble n 1) (Eq.symm (strictlyAscendingNatBool_count_bridge.2.2 xs a)))
      (strictlyAscendingNatBool_count_bridge.1 (sortNatAsc xs) a hSort)

end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits.TurnkeyPcba

/-! ## Logarithmic-Depth Balanced Boolean Conjunction Tree Reflection (`0` Axioms) -/

/-- One pairwise conjunction round over `List Bool`, halving length (`N ↦ ⌈N / 2⌉`). -/
def pairConjStep : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b1 :: b2 :: rest => (b1 && b2) :: pairConjStep rest

/-- Fuel-bounded logarithmic-depth balanced Boolean conjunction tree evaluator (`0` axioms).
    Iterates `pairConjStep` for `fuel` rounds and falls back to `rem.all (fun b => b)` at `0`. -/
def evalBalancedBoolTreeAux : Nat → List Bool → Bool
  | 0, rem => rem.all (fun b => b)
  | _ + 1, [] => true
  | _ + 1, [b] => b
  | fuel + 1, b1 :: b2 :: rest =>
      evalBalancedBoolTreeAux fuel (pairConjStep (b1 :: b2 :: rest))

/-- Total logarithmic-depth balanced Boolean conjunction tree evaluator (`0` axioms). -/
def evalBalancedBoolTree (bs : List Bool) : Bool :=
  evalBalancedBoolTreeAux bs.length bs

/-- Pairwise conjunction round soundness & strict ceiling-halving (`0` axioms). -/
theorem pairConjStep_preserves_list_all_id (bs : List Bool) :
    (pairConjStep bs).all (fun b => b) = bs.all (fun b => b) ∧
    (∀ (b1 b2 : Bool) (rest : List Bool),
      (pairConjStep (b1 :: b2 :: rest)).length < (b1 :: b2 :: rest).length) ∧
    (pairConjStep bs).length + (pairConjStep bs).length ≤ bs.length + 1 := by
  have hSuccLe : ∀ {n m : Nat}, n ≤ m → n + 1 ≤ m + 1 := fun {_ _} h => by
    induction h with
    | refl => exact Nat.le.refl
    | step _ ih => exact Nat.le.step ih
  have hSuccAdd : ∀ (a b : Nat), (a + 1) + b = (a + b) + 1 := fun a b => by
    induction b with
    | zero => rfl
    | succ _ ih => exact congrArg (fun n : Nat => n + 1) ih
  have hPairAll : ∀ (b1 b2 : Bool) (r : List Bool),
      (pairConjStep r).all (fun b => b) = r.all (fun b => b) →
      (pairConjStep (b1 :: b2 :: r)).all (fun b => b) = (b1 :: b2 :: r).all (fun b => b) :=
    fun b1 b2 _ h =>
      match b1, b2 with
      | false, false => rfl
      | false, true  => rfl
      | true,  false => rfl
      | true,  true  => h
  let P : List Bool → Prop := fun xs =>
    (pairConjStep xs).all (fun b => b) = xs.all (fun b => b) ∧
    (pairConjStep xs).length ≤ xs.length ∧
    (pairConjStep xs).length + (pairConjStep xs).length ≤ xs.length + 1
  have hStep : ∀ (xs : List Bool), P xs ∧ (∀ (b0 : Bool), P (b0 :: xs)) := fun xs => by
    induction xs with
    | nil =>
      exact ⟨⟨rfl, Nat.le.refl, Nat.le.step Nat.le.refl⟩, fun _ => ⟨rfl, Nat.le.refl, Nat.le.refl⟩⟩
    | cons b2 rest ih =>
      refine ⟨ih.2 b2, fun b1 =>
        ⟨hPairAll b1 b2 rest ih.1.1, Nat.le.step (hSuccLe ih.1.2.1), ?_⟩⟩
      have hEq := congrArg (fun n : Nat => n + 1)
        (hSuccAdd (pairConjStep rest).length (pairConjStep rest).length)
      exact Eq.ndrec (motive := fun k => k ≤ ((rest.length + 1) + 1) + 1)
        (hSuccLe (hSuccLe ih.1.2.2)) hEq.symm
  exact ⟨(hStep bs).1.1, fun _ _ rest => hSuccLe (hSuccLe (hStep rest).1.2.1), (hStep bs).1.2.2⟩

/-- Logarithmic-depth balanced Boolean conjunction tree equivalence & reflection (`0` axioms). -/
theorem evalBalancedBoolTree_eq_list_all_and_reflects.{w}
    {α : Type w} (xs : List α) (p : α → Bool) :
    evalBalancedBoolTree (xs.map p) = xs.all p ∧
    (evalBalancedBoolTree (xs.map p) = true ↔ ∀ x, x ∈ xs → p x = true) := by
  have hAux : ∀ (fuel : Nat) (bs : List Bool),
      evalBalancedBoolTreeAux fuel bs = bs.all (fun b => b) := fun fuel => by
    induction fuel with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro bs
      cases bs with
      | nil => rfl
      | cons b1 rest1 =>
        cases rest1 with
        | nil => cases b1 <;> rfl
        | cons b2 rest =>
          exact Eq.trans (ih (pairConjStep (b1 :: b2 :: rest)))
            (pairConjStep_preserves_list_all_id (b1 :: b2 :: rest)).1
  have hMapAll : ∀ (ys : List α), (ys.map p).all (fun b => b) = ys.all p := fun ys => by
    induction ys with
    | nil => rfl
    | cons hd tl ih => exact congrArg (fun r => p hd && r) ih
  have hAnd : ∀ (a b : Bool),
      ((a && b) = true → a = true ∧ b = true) ∧ (a = true → b = true → (a && b) = true) :=
    fun a b =>
      match a, b with
      | false, false => ⟨fun h => ⟨h, h⟩, fun ha _ => ha⟩
      | false, true  => ⟨fun h => ⟨h, rfl⟩, fun ha _ => ha⟩
      | true,  false => ⟨fun h => ⟨rfl, h⟩, fun _ hb => hb⟩
      | true,  true  => ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have hAllReflect : ∀ (ys : List α), (ys.all p = true ↔ ∀ x, x ∈ ys → p x = true) := fun ys => by
    induction ys with
    | nil =>
      refine Iff.intro (fun _ _ hMem => ?_) (fun _ => rfl)
      cases hMem
    | cons hd tl ih =>
      refine Iff.intro (fun hAll x hMem => ?_) (fun hForall => ?_)
      · have hHd : p hd = true := ((hAnd (p hd) (tl.all p)).1 hAll).1
        have hTl : ∀ z, z ∈ tl → p z = true := ih.mp ((hAnd (p hd) (tl.all p)).1 hAll).2
        cases hMem
        · assumption
        · apply hTl
          assumption
      · exact (hAnd (p hd) (tl.all p)).2 (hForall hd (by apply List.Mem.head))
          (ih.mpr (fun z hz => hForall z (by apply List.Mem.tail; exact hz)))
  have hTreeEq : evalBalancedBoolTree (xs.map p) = xs.all p :=
    Eq.trans (hAux (xs.map p).length (xs.map p)) (hMapAll xs)
  exact ⟨hTreeEq, Iff.intro (fun h => (hAllReflect xs).mp (Eq.trans hTreeEq.symm h))
    (fun h => Eq.trans hTreeEq ((hAllReflect xs).mpr h))⟩

end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits.TurnkeyPcba
/-- Canonical trailing-zero-stripped binary bitmask word (`0` `WellFounded` thunks in `whnf`). -/
inductive CompactSkuWord where
  | zero : CompactSkuWord
  | bit0 : CompactSkuWord → CompactSkuWord
  | bit1 : CompactSkuWord → CompactSkuWord
deriving Repr
def mkBit0 : CompactSkuWord → CompactSkuWord
  | .zero => .zero
  | w => .bit0 w
def encodeSkuMaskWord : SkuMask → CompactSkuWord
  | [] => .zero
  | false :: bs => mkBit0 (encodeSkuMaskWord bs)
  | true :: bs => .bit1 (encodeSkuMaskWord bs)
def decodeSkuMaskWord : CompactSkuWord → SkuMask
  | .zero => []
  | .bit0 w => false :: decodeSkuMaskWord w
  | .bit1 w => true :: decodeSkuMaskWord w
def testSkuWord : CompactSkuWord → Nat → Bool
  | .zero => fun _ => false
  | .bit0 w => fun
    | 0 => false
    | k + 1 => testSkuWord w k
  | .bit1 w => fun
    | 0 => true
    | k + 1 => testSkuWord w k
def wordUnion : CompactSkuWord → CompactSkuWord → CompactSkuWord
  | .zero, w2 => w2
  | .bit0 w1, .zero => .bit0 w1
  | .bit1 w1, .zero => .bit1 w1
  | .bit0 w1, .bit0 w2 => mkBit0 (wordUnion w1 w2)
  | .bit0 w1, .bit1 w2 => .bit1 (wordUnion w1 w2)
  | .bit1 w1, .bit0 w2 => .bit1 (wordUnion w1 w2)
  | .bit1 w1, .bit1 w2 => .bit1 (wordUnion w1 w2)
/-- Structural bitpacked feeder setup fee (`CompactSkuWord` recursed first for `O(1)` `.zero` stop). -/
def wordFeederFeeAux : CompactSkuWord → List Nat → Nat
  | .zero, _ => 0
  | .bit0 _, [] => 0
  | .bit0 w, _ :: ws => wordFeederFeeAux w ws
  | .bit1 _, [] => 0
  | .bit1 w, fee :: ws => fee + wordFeederFeeAux w ws
/-- `O(activePrefix)` bitpacked feeder setup fee (`O(1)` termination when `.zero` is reached). -/
def wordFeederFee (feeTable : List Nat) (w : CompactSkuWord) : Nat :=
  wordFeederFeeAux w feeTable
private theorem wordUnion_zero_left (w : CompactSkuWord) : wordUnion .zero w = w := by cases w <;> rfl
private theorem wordUnion_zero_right (w : CompactSkuWord) : wordUnion w .zero = w := by cases w <;> rfl
private theorem testSkuWord_mkBit0 (w : CompactSkuWord) (k : Nat) :
    testSkuWord (mkBit0 w) k = testSkuWord (.bit0 w) k := by cases w <;> cases k <;> rfl
private theorem wordFeederFee_mkBit0 (fees : List Nat) (w : CompactSkuWord) :
    wordFeederFee fees (mkBit0 w) = wordFeederFee fees (.bit0 w) := by cases w <;> cases fees <;> rfl
/-- Compact binary `CompactSkuWord` preserves bit queries, unions, and `skuMaskEquiv` (`0` axioms). -/
theorem compactBitMask_encode_decode_skuMaskEquiv (m : SkuMask) (w1 w2 : CompactSkuWord) :
    (∀ k : Nat, testSkuWord (encodeSkuMaskWord m) k = skuMaskTest m k) ∧
    (∀ k : Nat, testSkuWord (wordUnion w1 w2) k = (testSkuWord w1 k || testSkuWord w2 k)) ∧
    skuMaskEquiv (decodeSkuMaskWord (encodeSkuMaskWord m)) m := by
  have hEnc : ∀ (ms : SkuMask) (k : Nat), testSkuWord (encodeSkuMaskWord ms) k = skuMaskTest ms k := by
    intro ms; induction ms with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro k; cases b with
      | false => exact (testSkuWord_mkBit0 (encodeSkuMaskWord bs) k).trans (by cases k <;> first | rfl | exact ih _)
      | true => cases k <;> first | rfl | exact ih _
  have hUnion : ∀ (u1 u2 : CompactSkuWord) (k : Nat),
      testSkuWord (wordUnion u1 u2) k = (testSkuWord u1 k || testSkuWord u2 k) := by
    intro u1; induction u1 with
    | zero => intro u2 k; rw [wordUnion_zero_left]; cases testSkuWord u2 k <;> rfl
    | bit0 u1' ih =>
      intro u2 k; cases u2 with
      | zero =>
        cases k with
        | zero => rfl
        | succ k0 => dsimp only [wordUnion, testSkuWord]; cases testSkuWord u1' k0 <;> rfl
      | bit0 u2' => exact (testSkuWord_mkBit0 (wordUnion u1' u2') k).trans (by cases k <;> first | rfl | exact ih u2' _)
      | bit1 u2' => cases k <;> first | rfl | exact ih u2' _
    | bit1 u1' ih =>
      intro u2 k; cases u2 with
      | zero =>
        cases k with
        | zero => rfl
        | succ k0 => dsimp only [wordUnion, testSkuWord]; cases testSkuWord u1' k0 <;> rfl
      | bit0 u2' => cases k <;> first | rfl | exact ih u2' _
      | bit1 u2' => cases k <;> first | rfl | exact ih u2' _
  have hDec : ∀ (w : CompactSkuWord) (k : Nat), skuMaskTest (decodeSkuMaskWord w) k = testSkuWord w k := by
    intro w; induction w with
    | zero => intro _; rfl
    | bit0 _ ih => intro k; cases k <;> first | rfl | exact ih _
    | bit1 _ ih => intro k; cases k <;> first | rfl | exact ih _
  exact ⟨hEnc m, hUnion w1 w2, fun k => (hDec (encodeSkuMaskWord m) k).trans (hEnc m k)⟩
private theorem wordUnion_encodeSkuMaskWord (m1 m2 : SkuMask) :
    wordUnion (encodeSkuMaskWord m1) (encodeSkuMaskWord m2) = encodeSkuMaskWord (skuMaskUnion m1 m2) := by
  induction m1 generalizing m2 with
  | nil => exact wordUnion_zero_left (encodeSkuMaskWord m2)
  | cons x xs ih =>
    cases m2 with
    | nil => exact wordUnion_zero_right (encodeSkuMaskWord (x :: xs))
    | cons y ys =>
      cases x <;> cases y <;>
        (dsimp only [encodeSkuMaskWord, skuMaskUnion]
         rw [← ih ys]
         cases encodeSkuMaskWord xs <;> cases encodeSkuMaskWord ys <;> rfl)
/-- `wordFeederFee` short-circuits in `O(1)` at `.zero` and equals `skuFeederFee` (`0` axioms). -/
theorem compactSkuWordFeederFee_eq_skuFeederFee (fees : List Nat) (m m1 m2 : SkuMask) :
    wordFeederFee fees (encodeSkuMaskWord m) = skuFeederFee fees m ∧
    wordFeederFee fees (wordUnion (encodeSkuMaskWord m1) (encodeSkuMaskWord m2)) =
      skuFeederFee fees (skuMaskUnion m1 m2) := by
  have hFee : ∀ (fs : List Nat) (ms : SkuMask), wordFeederFee fs (encodeSkuMaskWord ms) = skuFeederFee fs ms := by
    intro fs ms; induction ms generalizing fs with
    | nil => cases fs <;> rfl
    | cons b bs ih =>
      cases b with
      | false =>
        refine (wordFeederFee_mkBit0 fs (encodeSkuMaskWord bs)).trans ?_
        cases fs with
        | nil => rfl
        | cons _ ws => exact (ih ws).trans (Nat.zero_add (skuFeederFee ws bs)).symm
      | true =>
        cases fs with
        | nil => rfl
        | cons fee ws => exact congrArg (fun n => fee + n) (ih ws)
  exact ⟨hFee fees m, (congrArg (wordFeederFee fees) (wordUnion_encodeSkuMaskWord m1 m2)).trans (hFee fees _)⟩
end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits.TurnkeyPcba

/-- Scalar-first structural validator hoisting `O(1)` non-empty and fast GND/category guards ahead of `O(N^2)` scans. -/
def checkScalarFirstSchematicIntegrityBool (tAmbC : Nat) (s : SynthesizedSchematic) : Bool :=
  !s.nets.isEmpty && !s.components.isEmpty &&
  (match s.nets.find? (fun n => n.netId == 0) with | some n => (n.netName == "GND") && (n.vPeakMv == 0) | none => false) &&
  (s.components.any fun c => match c.part.category with | .screwTerm2P | .gpioHeader4P => true | _ => false) &&
  (s.components.any fun c => match c.part.category with | .ptcResetFuse _ _ | .tvsClampDiode _ _ | .dualEsdDiode _ => true | _ => false) &&
  (s.components.any fun c => match c.part.category with | .capacitorC0g _ _ | .capacitorMlccX _ _ _ => true | _ => false) &&
  allDistinctNat (s.nets.map (·.netId)) && allDistinctStr (s.nets.map (·.netName)) && allDistinctStr (s.components.map (·.refDes)) &&
  s.components.all (checkCompInstDeratingAndPinsBool (s.nets.map (·.netId)) tAmbC) &&
  (s.costVal == partsListTurnkeyCost (s.components.map (·.part))) &&
  checkLdoEsrDampingStabilityBool s

/-- Scalar-first structural reordering preserves exact `Bool` equality with `checkSchematicStructuralIntegrityBool` (`0` axioms). -/
theorem scalarFirstSchematicIntegrity_eq_structuralIntegrity (tAmbC : Nat) (s : SynthesizedSchematic) :
    checkScalarFirstSchematicIntegrityBool tAmbC s = checkSchematicStructuralIntegrityBool tAmbC s := by
  have hAndFalse : ∀ (b : Bool), (b && false) = false := fun b => by cases b <;> rfl
  have hPair : ∀ (x a b : Bool), ((x && a) && b) = (x && (a && b)) := fun x a b => by cases x <;> cases a <;> cases b <;> rfl
  have h3 : ∀ (x a b c : Bool), (((x && a) && b) && c) = (x && ((a && b) && c)) := fun x a b c => by cases x <;> cases a <;> cases b <;> cases c <;> rfl
  have h4 : ∀ (x a b c d : Bool), ((((x && a) && b) && c) && d) = (x && (((a && b) && c) && d)) :=
    fun x a b c d => by cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hComm : ∀ (a b : Bool), (a && b) = (b && a) := fun a b => by cases a <;> cases b <;> rfl
  have hReorder : ∀ (g0 hc hp hcap un1 un2 ur der cc esr : Bool),
      (((((((((g0 && hc) && hp) && hcap) && un1) && un2) && ur) && der) && cc) && esr) =
        ((((((((g0 && (un1 && un2)) && ur) && der) && cc) && hc) && hp) && hcap) && esr) := by
    intro g0 hc hp hcap un1 un2 ur der cc esr
    refine congrArg (fun z => z && esr) ?_
    cases g0 with
    | false => rfl
    | true =>
      let f := (hc && hp) && hcap; let d := (((un1 && un2) && ur) && der) && cc
      calc (((((f && un1) && un2) && ur) && der) && cc)
        _ = ((((f && (un1 && un2)) && ur) && der) && cc) := congrArg (fun z => (((z && ur) && der) && cc)) (hPair f un1 un2)
        _ = (f && d) := h4 f (un1 && un2) ur der cc
        _ = (d && f) := hComm f d
        _ = (((d && hc) && hp) && hcap) := (h3 d hc hp hcap).symm
  cases s with
  | mk _ _ nets comps _ _ _ _ _ _ _ =>
    unfold checkScalarFirstSchematicIntegrityBool checkSchematicStructuralIntegrityBool
    cases nets with
    | nil => rfl
    | cons _ _ =>
      cases comps with
      | nil =>
        have h1 : ∀ (a b c : Bool), (a && false && b && c) = false := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
        have h2 : ∀ (a b c d : Bool), (a && false && b && c && d) = false := fun a b c d => by cases a <;> cases b <;> cases c <;> cases d <;> rfl
        exact (h2 _ _ _ _).symm
      | cons _ _ => exact hReorder _ _ _ _ _ _ _ _ _ _

/-- Deferred input-catalog SKU membership check across `s.components`. -/
def checkSchemComponentsInCatalogBool (cat : List OrderableCotsPart) (s : SynthesizedSchematic) : Bool :=
  let catSkus := cat.map (·.skuIndex); s.components.all (fun c => catSkus.contains c.part.skuIndex)

/-- Scalar-first complex-system validator running multi-stage electrical & aggregate-load checks first,
    then scalar-first structural integrity (including `AMS1117` ESR damping), deferring catalog SKU scans. -/
def checkScalarFirstComplexValidBool (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (s : SynthesizedSchematic) : Bool :=
  checkSystemGraphElectricalTargetBool s sys &&
  checkSystemAggregateCurrentBudgetBool sys s &&
  checkScalarFirstSchematicIntegrityBool (systemMaxAmbientTempC sys) s &&
  checkSchemComponentsInCatalogBool cat s

/-- Scalar-first complex validity equals `checkComplexSchemValidWithCatalogBool` and preserves `List.filter` (`0` axioms). -/
theorem scalarFirstComplexValid_eq_complexSchemValid_and_filter_eq
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (cands : List SynthesizedSchematic) :
    (∀ s : SynthesizedSchematic,
      checkScalarFirstComplexValidBool cat sys s = checkComplexSchemValidWithCatalogBool cat sys s) ∧
    cands.filter (checkScalarFirstComplexValidBool cat sys) =
      cands.filter (checkComplexSchemValidWithCatalogBool cat sys) := by
  have hSwapLast : ∀ (a b c d : Bool), (((a && b) && c) && d) = (((a && b) && d) && c) :=
    fun a b c d => by cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hPointwise : ∀ s : SynthesizedSchematic,
      checkScalarFirstComplexValidBool cat sys s = checkComplexSchemValidWithCatalogBool cat sys s := by
    intro s
    unfold checkScalarFirstComplexValidBool checkComplexSchemValidWithCatalogBool checkSchemComponentsInCatalogBool
    rw [scalarFirstSchematicIntegrity_eq_structuralIntegrity (systemMaxAmbientTempC sys) s]
    exact hSwapLast _ _ _ _
  have hFilter : ∀ (f g : SynthesizedSchematic → Bool), (∀ x, f x = g x) →
      ∀ (xs : List SynthesizedSchematic), xs.filter f = xs.filter g := by
    intro f g hfg xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      change cond (f x) (x :: xs.filter f) (xs.filter f) = cond (g x) (x :: xs.filter g) (xs.filter g)
      rw [hfg x, ih]
  exact ⟨hPointwise, hFilter _ _ hPointwise cands⟩

end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits.TurnkeyPcba

/-- Function-space difference list for `O(1)` chunk composition and right-append in `whnf`. -/
abbrev DList (α : Type) : Type := List α → List α
def dlistEmpty {α : Type} : DList α := fun tail => tail
def dlistOfList {α : Type} (xs : List α) : DList α := fun tail => List.reverseAux xs.reverse tail
def dlistComp {α : Type} (d1 d2 : DList α) : DList α := fun tail => d1 (d2 tail)
def dlistSnoc {α : Type} (d : DList α) (x : α) : DList α := fun tail => d (x :: tail)
def dlistToList {α : Type} (d : DList α) : List α := d []
abbrev DListValid {α : Type} (d : DList α) : Prop := ∀ k : List α, d k = d [] ++ k

/-- Zero-axiom difference-list `dlistToList` homomorphism for `dlistComp` and `O(1)` `dlistSnoc`. -/
theorem dlistAppend_toList_homomorphism_and_snoc {α : Type} :
    (DListValid (α := α) dlistEmpty ∧ dlistToList (α := α) dlistEmpty = []) ∧
    (∀ xs : List α, DListValid (dlistOfList xs) ∧ dlistToList (dlistOfList xs) = xs) ∧
    (∀ d1 d2 : DList α, DListValid d1 → DListValid d2 →
      DListValid (dlistComp d1 d2) ∧
      dlistToList (dlistComp d1 d2) = dlistToList d1 ++ dlistToList d2) ∧
    (∀ (d : DList α) (x : α), DListValid d →
      DListValid (dlistSnoc d x) ∧
      dlistToList (dlistSnoc d x) = dlistToList d ++ [x]) := by
  have hAppendNil : ∀ (xs : List α), xs ++ [] = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (fun ys => x :: ys) ih
  have hAppendAssoc : ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
    intro xs ys zs; induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (fun ys => x :: ys) ih
  have hRevRevAux : ∀ (xs acc tail : List α),
      List.reverseAux (List.reverseAux xs acc) tail = List.reverseAux acc (xs ++ tail) := by
    intro xs; induction xs with
    | nil => intro acc tail; rfl
    | cons x xs ih => intro acc tail; exact ih (x :: acc) tail
  have hEmpty : DListValid (α := α) dlistEmpty ∧ dlistToList (α := α) dlistEmpty = [] :=
    ⟨fun _ => rfl, rfl⟩
  have hOfList : ∀ xs : List α, DListValid (dlistOfList xs) ∧ dlistToList (dlistOfList xs) = xs := by
    intro xs
    have hToList : dlistToList (dlistOfList xs) = xs :=
      Eq.trans (hRevRevAux xs [] []) (hAppendNil xs)
    exact ⟨fun k => Eq.trans (hRevRevAux xs [] k) (congrArg (fun ys => ys ++ k) hToList.symm), hToList⟩
  have hComp : ∀ d1 d2 : DList α, DListValid d1 → DListValid d2 →
      DListValid (dlistComp d1 d2) ∧
      dlistToList (dlistComp d1 d2) = dlistToList d1 ++ dlistToList d2 := by
    intro d1 d2 hd1 hd2
    refine ⟨?_, hd1 (d2 [])⟩
    intro k
    calc
      dlistComp d1 d2 k = d1 (d2 k) := rfl
      _ = d1 (d2 [] ++ k) := congrArg (fun t => d1 t) (hd2 k)
      _ = d1 [] ++ (d2 [] ++ k) := hd1 (d2 [] ++ k)
      _ = (d1 [] ++ d2 []) ++ k := (hAppendAssoc (d1 []) (d2 []) k).symm
      _ = d1 (d2 []) ++ k := congrArg (fun ys => ys ++ k) (hd1 (d2 [])).symm
      _ = dlistComp d1 d2 [] ++ k := rfl
  have hSnoc : ∀ (d : DList α) (x : α), DListValid d →
      DListValid (dlistSnoc d x) ∧
      dlistToList (dlistSnoc d x) = dlistToList d ++ [x] := by
    intro d x hd
    refine ⟨?_, hd [x]⟩
    intro k
    calc
      dlistSnoc d x k = d (x :: k) := rfl
      _ = d [] ++ (x :: k) := hd (x :: k)
      _ = d [] ++ ([x] ++ k) := rfl
      _ = (d [] ++ [x]) ++ k := (hAppendAssoc (d []) [x] k).symm
      _ = d [x] ++ k := congrArg (fun ys => ys ++ k) (hd [x]).symm
      _ = dlistSnoc d x [] ++ k := rfl
  exact ⟨hEmpty, ⟨hOfList, ⟨hComp, hSnoc⟩⟩⟩

/-- Tail-recursive accumulator loop for `O(1)`-stack chunk flattening. -/
def concatChunksTRAux {α : Type} : List (List α) → List α → List α
  | [], revAcc => revAcc.reverse
  | c :: cs, revAcc => concatChunksTRAux cs (List.reverseAux c revAcc)

/-- `O(1)`-stack tail-recursive chunk flattener accumulating via `List.reverseAux`. -/
def concatChunksTR {α : Type} (chunks : List (List α)) : List α :=
  concatChunksTRAux chunks []

/-- Zero-axiom equivalence between `O(1)`-stack `concatChunksTR` and `foldr` chunk append. -/
theorem tailRecConcatChunks_eq_foldr_append {α : Type} (chunks : List (List α)) :
    concatChunksTR chunks = chunks.foldr (fun c acc => c ++ acc) [] := by
  have hRevRevAux : ∀ (xs acc tail : List α),
      List.reverseAux (List.reverseAux xs acc) tail = List.reverseAux acc (xs ++ tail) := by
    intro xs; induction xs with
    | nil => intro acc tail; rfl
    | cons x xs ih => intro acc tail; exact ih (x :: acc) tail
  have hAux : ∀ (cs : List (List α)) (revAcc : List α),
      concatChunksTRAux cs revAcc =
        List.reverseAux revAcc (cs.foldr (fun c acc => c ++ acc) []) := by
    intro cs; induction cs with
    | nil => intro revAcc; rfl
    | cons c cs ih =>
      intro revAcc
      exact Eq.trans
        (ih (List.reverseAux c revAcc))
        (hRevRevAux c revAcc (cs.foldr (fun c acc => c ++ acc) []))
  exact hAux chunks []

end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits.TurnkeyPcba

/-- Zero-axiom `O(idx)` positional lookup returning `some w` at `0`-based index `idx`, or `none`. -/
def listGetIdxOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: xs, idx =>
    match idx with
    | 0 => some x
    | n + 1 => listGetIdxOpt xs n

/-- Evaluate predicate `p` at most **once** on `xs`, directly at positional witness `idx` (`0` axioms). -/
def checkAtIdxBool {α : Type} (xs : List α) (idx : Nat) (p : α → Bool) : Bool :=
  match listGetIdxOpt xs idx with
  | none => false
  | some w => p w

/-- **Positional Witness Lookup Reflection (`0` axioms)**: `checkAtIdxBool xs idx p = true` (evaluating
    `p` **once**) certifies `xs.any p = true` and an explicit witness `∃ w, w ∈ xs ∧ p w = true`. -/
theorem positionalWitnessLookup_certifies_list_any {α : Type}
    (xs : List α) (idx : Nat) (p : α → Bool) (hOk : checkAtIdxBool xs idx p = true) :
    xs.any p = true ∧ ∃ w, w ∈ xs ∧ p w = true := by
  have hOrTrue (b : Bool) : (b || true) = true :=
    Bool.casesOn (motive := fun x => (x || true) = true) b rfl rfl
  have hLookup : ∀ (ys : List α) (k : Nat) (w : α),
      listGetIdxOpt ys k = some w → p w = true → ys.any p = true ∧ w ∈ ys := by
    intro ys
    induction ys with
    | nil =>
      intro _ w hGet _
      have hNone : (none : Option α) = some w := hGet
      exact nomatch hNone
    | cons y rest ih =>
      intro k w hGet hPw
      cases k with
      | zero =>
        have hSome : some y = some w := hGet
        have hEq : y = w := Option.some.inj hSome
        have hPy : p y = true := by rw [hEq]; exact hPw
        have hAny : (y :: rest).any p = true := by change (p y || rest.any p) = true; rw [hPy]; rfl
        have hMem : w ∈ y :: rest := by rw [hEq]; exact List.Mem.head rest
        exact ⟨hAny, hMem⟩
      | succ n =>
        have hGetRest : listGetIdxOpt rest n = some w := hGet
        have hRec := ih n w hGetRest hPw
        have hAny : (y :: rest).any p = true := by
          change (p y || rest.any p) = true; rw [hRec.1]; exact hOrTrue (p y)
        exact ⟨hAny, List.Mem.tail y hRec.2⟩
  unfold checkAtIdxBool at hOk
  cases hGet : listGetIdxOpt xs idx with
  | none =>
    rw [hGet] at hOk
    have hFalse : false = true := hOk
    exact nomatch hFalse
  | some w =>
    rw [hGet] at hOk
    have hPw : p w = true := hOk
    have hBoth := hLookup xs idx w hGet hPw
    exact ⟨hBoth.1, Exists.intro w ⟨hBoth.2, hPw⟩⟩

/-- Walk `items` and `idxs` in lockstep (`0` axioms), checking `checkAtIdxBool catalog idx (rel item)`. -/
def checkAllByWitnessIndicesBool {α β : Type}
    (rel : α → β → Bool) (items : List α) (catalog : List β) (idxs : List Nat) : Bool :=
  match items with
  | [] =>
    match idxs with
    | [] => true
    | _ :: _ => false
  | item :: restItems =>
    match idxs with
    | [] => false
    | idx :: restIdxs =>
      checkAtIdxBool catalog idx (rel item) &&
        checkAllByWitnessIndicesBool rel restItems catalog restIdxs

/-- **Positional Witness Vector `O(N)` All-Catalog-Membership Reflection (`0` axioms)**:
    Reduces `39 × 39 = 1,521` quadratic catalog checks down to `39` direct positional checks. -/
theorem witnessIndexVector_certifies_all_catalog_membership {α β : Type}
    (rel : α → β → Bool) (items : List α) (catalog : List β) (idxs : List Nat)
    (hOk : checkAllByWitnessIndicesBool rel items catalog idxs = true) :
    items.all (fun x => catalog.any (rel x)) = true := by
  have hAndTrue (a b : Bool) (hAb : (a && b) = true) : a = true ∧ b = true := by
    cases a with
    | false => have hFalse : false = true := hAb; exact nomatch hFalse
    | true =>
      cases b with
      | false => have hFalse : false = true := hAb; exact nomatch hFalse
      | true => exact ⟨rfl, rfl⟩
  have hLoop : ∀ (xs : List α) (ks : List Nat),
      checkAllByWitnessIndicesBool rel xs catalog ks = true →
      xs.all (fun x => catalog.any (rel x)) = true := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons item restItems ih =>
      intro ks hStepOk
      cases ks with
      | nil =>
        have hFalse : false = true := hStepOk
        exact nomatch hFalse
      | cons idx restIdxs =>
        have hStep : (checkAtIdxBool catalog idx (rel item) &&
            checkAllByWitnessIndicesBool rel restItems catalog restIdxs) = true := hStepOk
        have hSplit := hAndTrue (checkAtIdxBool catalog idx (rel item))
          (checkAllByWitnessIndicesBool rel restItems catalog restIdxs) hStep
        have hAnyHead := (positionalWitnessLookup_certifies_list_any catalog idx (rel item) hSplit.1).1
        have hAllTail := ih restIdxs hSplit.2
        change (catalog.any (rel item) && restItems.all (fun x => catalog.any (rel x))) = true
        rw [hAnyHead, hAllTail]; rfl
  exact hLoop items idxs hOk

end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits.TurnkeyPcba

/-! ## O(1)-Stack Tail-Recursive List Combinators (`tkpMapTR`, `tkpFilterTR`, `tkpFlatMapTR`, `tkpFilterMapTR`) -/

/-- Tail-recursive `O(1)`-stack accumulator loop for `tkpMapTR` via `List.reverseAux`. -/
def tkpMapAux {α β : Type} (f : α → β) : List α → List β → List β
  | [], acc => List.reverseAux acc []
  | a :: as, acc => tkpMapAux f as (f a :: acc)

/-- `O(1)`-stack tail-recursive list `map` via `List.reverseAux` for C++ kernel `whnf`. -/
def tkpMapTR {α β : Type} (f : α → β) (xs : List α) : List β :=
  tkpMapAux f xs []

/-- Tail-recursive `O(1)`-stack accumulator loop for `tkpFilterTR` via `List.reverseAux`. -/
def tkpFilterAux {α : Type} (p : α → Bool) : List α → List α → List α
  | [], acc => List.reverseAux acc []
  | a :: as, acc =>
    match p a with
    | true => tkpFilterAux p as (a :: acc)
    | false => tkpFilterAux p as acc

/-- `O(1)`-stack tail-recursive list `filter` via `List.reverseAux` for C++ kernel `whnf`. -/
def tkpFilterTR {α : Type} (p : α → Bool) (xs : List α) : List α :=
  tkpFilterAux p xs []

/-- Zero-axiom equivalence of `O(1)`-stack tail-recursive `tkpMapTR` and `tkpFilterTR`
    with standard right-recursive `List.map` and `List.filter`. -/
theorem tailRecMap_and_tailRecFilter_eq_list_std :
    (∀ {α β : Type} (f : α → β) (xs : List α), tkpMapTR f xs = xs.map f) ∧
    (∀ {α : Type} (p : α → Bool) (xs : List α), tkpFilterTR p xs = xs.filter p) := by
  refine ⟨?_, ?_⟩
  · intro α β f xs
    have hMap : ∀ (ys : List α) (acc : List β),
        tkpMapAux f ys acc = List.reverseAux acc (ys.map f) := by
      intro ys; induction ys with
      | nil => intro acc; rfl
      | cons a as ih => intro acc; exact ih (f a :: acc)
    exact hMap xs []
  · intro α p xs
    have hFilter : ∀ (ys : List α) (acc : List α),
        tkpFilterAux p ys acc = List.reverseAux acc (ys.filter p) := by
      intro ys; induction ys with
      | nil => intro acc; rfl
      | cons a as ih =>
        intro acc
        change (match p a with
          | true => tkpFilterAux p as (a :: acc) | false => tkpFilterAux p as acc) =
          List.reverseAux acc (match p a with
            | true => a :: as.filter p | false => as.filter p)
        cases p a with
        | false => exact ih acc
        | true => exact ih (a :: acc)
    exact hFilter xs []

/-- Tail-recursive `O(1)`-stack accumulator loop for `tkpFlatMapTR` via `List.reverseAux`. -/
def tkpFlatMapAux {α β : Type} (f : α → List β) : List α → List β → List β
  | [], acc => List.reverseAux acc []
  | a :: as, acc => tkpFlatMapAux f as (List.reverseAux (f a) acc)

/-- `O(1)`-stack tail-recursive list `flatMap` via `List.reverseAux` for C++ kernel `whnf`. -/
def tkpFlatMapTR {α β : Type} (f : α → List β) (xs : List α) : List β :=
  tkpFlatMapAux f xs []

/-- Tail-recursive `O(1)`-stack accumulator loop for `tkpFilterMapTR` via `List.reverseAux`. -/
def tkpFilterMapAux {α β : Type} (f : α → Option β) : List α → List β → List β
  | [], acc => List.reverseAux acc []
  | a :: as, acc =>
    match f a with
    | none => tkpFilterMapAux f as acc
    | some b => tkpFilterMapAux f as (b :: acc)

/-- `O(1)`-stack tail-recursive list `filterMap` via `List.reverseAux` for C++ kernel `whnf`. -/
def tkpFilterMapTR {α β : Type} (f : α → Option β) (xs : List α) : List β :=
  tkpFilterMapAux f xs []

/-- Zero-axiom equivalence of `O(1)`-stack tail-recursive `tkpFlatMapTR` and `tkpFilterMapTR`
    with standard right-recursive `List.flatMap` and `List.filterMap`. -/
theorem tailRecFlatMap_and_filterMap_eq_list_std :
    (∀ {α β : Type} (f : α → List β) (xs : List α), tkpFlatMapTR f xs = xs.flatMap f) ∧
    (∀ {α β : Type} (f : α → Option β) (xs : List α), tkpFilterMapTR f xs = xs.filterMap f) := by
  refine ⟨?_, ?_⟩
  · intro α β f xs
    have hRevApp : ∀ (zs acc rest : List β),
        List.reverseAux (List.reverseAux zs acc) rest = List.reverseAux acc (zs ++ rest) := by
      intro zs; induction zs with
      | nil => intro acc rest; rfl
      | cons z zsTail ih => intro acc rest; exact ih (z :: acc) rest
    have hFlat : ∀ (ys : List α) (acc : List β),
        tkpFlatMapAux f ys acc = List.reverseAux acc (ys.flatMap f) := by
      intro ys; induction ys with
      | nil => intro acc; rfl
      | cons a as ih =>
        intro acc
        exact Eq.trans (ih (List.reverseAux (f a) acc)) (hRevApp (f a) acc (as.flatMap f))
    exact hFlat xs []
  · intro α β f xs
    have hFilterMap : ∀ (ys : List α) (acc : List β),
        tkpFilterMapAux f ys acc = List.reverseAux acc (ys.filterMap f) := by
      intro ys; induction ys with
      | nil => intro acc; rfl
      | cons a as ih =>
        intro acc
        change (match f a with
          | none => tkpFilterMapAux f as acc | some b => tkpFilterMapAux f as (b :: acc)) =
          List.reverseAux acc (match f a with
            | none => as.filterMap f | some b => b :: as.filterMap f)
        cases f a with
        | none => exact ih acc
        | some b => exact ih (b :: acc)
    exact hFilterMap xs []

end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits.TurnkeyPcba

/-- Scalar-tag short-circuiting equality testing `skuIndex`, `unitMicroUsd`, `pinCount` before `p == q`. -/
def fastPartEqBool (p q : OrderableCotsPart) : Bool :=
  Nat.beq p.skuIndex q.skuIndex &&
    (Nat.beq p.unitMicroUsd q.unitMicroUsd && (Nat.beq p.pinCount q.pinCount && (p == q)))

/-- Scalar-tag short-circuit equality `fastPartEqBool` coincides identically with `==` and `=` (`0` axioms). -/
theorem scalarGuardedPartEqBool_eq_beq (p q : OrderableCotsPart) :
    fastPartEqBool p q = (p == q) ∧ (fastPartEqBool p q = true ↔ p = q) := by
  have hNatBeqRefl : ∀ (n : Nat), Nat.beq n n = true := fun n => by
    induction n with | zero => rfl | succ _ ih => exact ih
  have hAndFalse : ∀ (b : Bool), (b && false) = false := fun | false => rfl | true => rfl
  cases hBeq : (p == q) with
  | true =>
    have hpq : p = q := eq_of_beq hBeq
    have hFast : fastPartEqBool p q = true := by
      unfold fastPartEqBool
      rw [hpq, hNatBeqRefl q.skuIndex, hNatBeqRefl q.unitMicroUsd, hNatBeqRefl q.pinCount, beq_self_eq_true q]
      rfl
    exact ⟨hFast, ⟨fun _ => hpq, fun _ => hFast⟩⟩
  | false =>
    have hNe : p ≠ q := fun hpq => by rw [hpq, beq_self_eq_true q] at hBeq; exact nomatch hBeq
    have hFast : fastPartEqBool p q = false := by
      unfold fastPartEqBool
      rw [hBeq, hAndFalse, hAndFalse, hAndFalse]
    exact ⟨hFast, ⟨(fun hT => by rw [hFast] at hT; exact nomatch hT), fun hpq => False.elim (hNe hpq)⟩⟩

/-- `O(1)` `skuIndex` equality coincides with full 17-field `OrderableCotsPart` equality on SKU-distinct catalogs (`0` axioms). -/
theorem uniqueSkuCatalog_skuIndex_beq_eq_part_beq
    (cat : List OrderableCotsPart) (hUniq : allDistinctNat (cat.map (·.skuIndex)) = true)
    {p q : OrderableCotsPart} (hp : p ∈ cat) (hq : q ∈ cat) :
    ((p.skuIndex == q.skuIndex) = (p == q)) ∧ (p.skuIndex = q.skuIndex ↔ p = q) := by
  have hNatBeqRefl : ∀ (n : Nat), (n == n) = true := fun _ => decide_eq_true rfl
  have hNatEqOfBeq : ∀ (a b : Nat), (a == b) = true → a = b := fun _ _ h => of_decide_eq_true h
  have hAndTrue : ∀ (u v : Bool), (u && v) = true → u = true ∧ v = true :=
    fun | false, _, h => nomatch h | true, _, h => ⟨rfl, h⟩
  have hContainsTrue : ∀ (k : Nat) (xs : List OrderableCotsPart) (z : OrderableCotsPart),
      z ∈ xs → k = z.skuIndex → (xs.map (·.skuIndex)).contains k = true := by
    intro k xs; induction xs with
    | nil => intro _ hz _; exact nomatch hz
    | cons w ws ih =>
      intro z hz hkz
      change ((k == w.skuIndex) || (ws.map (·.skuIndex)).contains k) = true
      cases hz with
      | head _ => rw [hkz, hNatBeqRefl w.skuIndex]; rfl
      | tail _ htl => rw [ih z htl hkz]; cases (k == w.skuIndex) <;> rfl
  have hInj : ∀ (cs : List OrderableCotsPart), allDistinctNat (cs.map (·.skuIndex)) = true →
      ∀ (a b : OrderableCotsPart), a ∈ cs → b ∈ cs → a.skuIndex = b.skuIndex → a = b := by
    intro cs; induction cs with
    | nil => intro _ _ _ ha _ _; exact nomatch ha
    | cons hd tl ih =>
      intro hDist a b ha hb hSku
      dsimp only [List.map, allDistinctNat] at hDist
      have hCS := hAndTrue (!((tl.map (·.skuIndex)).contains hd.skuIndex))
        (allDistinctNat (tl.map (·.skuIndex))) hDist
      cases ha with
      | head _ =>
        cases hb with
        | head _ => rfl
        | tail _ hbTl =>
          have hC := hContainsTrue hd.skuIndex tl b hbTl hSku
          rw [hC] at hCS; exact nomatch hCS.1
      | tail _ haTl =>
        cases hb with
        | head _ =>
          have hC := hContainsTrue hd.skuIndex tl a haTl hSku.symm
          rw [hC] at hCS; exact nomatch hCS.1
        | tail _ hbTl => exact ih hCS.2 a b haTl hbTl hSku
  have hSkuToEq : p.skuIndex = q.skuIndex → p = q := hInj cat hUniq p q hp hq
  refine ⟨?_, ⟨hSkuToEq, congrArg OrderableCotsPart.skuIndex⟩⟩
  cases hS : (p.skuIndex == q.skuIndex) with
  | true =>
    rw [hSkuToEq (hNatEqOfBeq p.skuIndex q.skuIndex hS), beq_self_eq_true]
  | false =>
    cases hP : (p == q) with
    | false => rfl
    | true =>
      rw [eq_of_beq hP, hNatBeqRefl q.skuIndex] at hS
      exact nomatch hS

end AxiomaticCircuits.TurnkeyPcba
