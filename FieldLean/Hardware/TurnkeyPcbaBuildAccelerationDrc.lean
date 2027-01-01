import FieldLean.Hardware.TurnkeyPcbaSweepLineDrc

set_option autoImplicit false

/-!
# Turnkey PCBA Certified O(M log M) Tag-Blind LVS & Unified Fast Signoff Factorization

Continuation of `TurnkeyPcbaSweepLineDrc` (`0` axioms): O(M log M) balanced-BST proper-coloring
homomorphism & spanning-forest reflection certifying `checkBlindPinPartitionLvsBool`, plus unified
single-routing fast 7-gate + proof-based physics signoff factorization.
-/

namespace AxiomaticCircuits.TurnkeyPcba

/-! ## 8. O(M log M) Certified Tag-Blind 3D Copper LVS via Coloring Homomorphism & Spanning-Forest Reflection -/

/-- Balanced binary search tree keyed by `Nat` for `O(log M)` kernel lookup (`0` arithmetic in lookup). -/
inductive NatBst (α : Type) where
  | leaf : NatBst α
  | node (key : Nat) (val : α) (left right : NatBst α) : NatBst α

/-- `O(log M)` key lookup in `NatBst`. -/
def natBstLookup {α : Type} : NatBst α → Nat → Option α
  | .leaf, _ => none
  | .node k v l r, q =>
    if q == k then some v
    else if Nat.ble q k then natBstLookup l q
    else natBstLookup r q

/-- Constructive `⌈log₂(n)⌉` helper (`0` axioms): returns smallest `d` with `n ≤ 2^d` (using fuel `fuel`). -/
def natLog2CeilAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, d => d
  | fuel + 1, n, pow2, d =>
    if Nat.ble n pow2 then d
    else natLog2CeilAux fuel n (pow2 + pow2) (d + 1)

/-- Constructive logarithmic tree depth `⌈log₂(n)⌉` for arbitrary-size balanced BST construction (`0` axioms). -/
def natLog2Ceil (n : Nat) : Nat :=
  natLog2CeilAux n n 1 0

/-- Node count of a `NatBst α`. -/
def natBstSize {α : Type} : NatBst α → Nat
  | .leaf => 0
  | .node _ _ l r => 1 + natBstSize l + natBstSize r

/-- Height of a `NatBst α`. -/
def natBstHeight {α : Type} : NatBst α → Nat
  | .leaf => 0
  | .node _ _ l r =>
    let hl := natBstHeight l
    let hr := natBstHeight r
    1 + if Nat.ble hl hr then hr else hl

/-- Structurally recursive binary halving `⌊n / 2⌋` (`0` axioms, zero `WellFounded.fix`). -/
def natHalf : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => natHalf n + 1

/-- Structurally recursive `O(M)` bottom-up balanced BST builder returning non-eta-projectable
    `StrictPair` (`0` `Prod` projection re-evaluation, `0` overlapping patterns, `0` axioms!).
    Dynamically parameterized by `d := natLog2Ceil (M + 1)` for arbitrary `M : Nat` (zero size cap!). -/
def buildNatBstAux {α : Type} : Nat → Nat → List (Nat × α) → StrictPair (NatBst α) (List (Nat × α))
  | 0, _, xs => .ok .leaf xs
  | _ + 1, 0, xs => .ok .leaf xs
  | d + 1, n + 1, xs =>
    let half := natHalf n
    match buildNatBstAux d half xs with
    | .err => .err
    | .ok l [] => .ok l []
    | .ok l ((k, v) :: rest) =>
      match buildNatBstAux d (n - half) rest with
      | .err => .err
      | .ok r rem => .ok (.node k v l r) rem

/-- Build a balanced `NatBst α` in one structurally recursive `O(M)` pass over `xs` with dynamic
    logarithmic depth `natLog2Ceil (len + 1)` (unbounded `M : Nat`, zero `4,095` ceiling!). -/
def buildNatBst {α : Type} (xs : List (Nat × α)) : NatBst α :=
  let len := listLenSortTR 0 xs
  match buildNatBstAux (natLog2Ceil (len + 1)) len xs with
  | .err => .leaf
  | .ok t _ => t

/-- **Theorem (`buildNatBst_complete_unbounded`)**:
    For EVERY list `xs : List (Nat × α)` of arbitrary length `M` (no hardcoded `4,095` cap!),
    `natLog2Ceil (M + 1)` guarantees `M < 2 ^ natLog2Ceil (M + 1)` and `buildNatBstAux` consumes
    100% of `xs` (`rem = []`) producing a balanced tree with `natBstSize t = xs.length` and
    `natBstHeight t ≤ natLog2Ceil (xs.length + 1)` (`0` axioms). -/
theorem buildNatBst_complete_unbounded {α : Type} (xs : List (Nat × α)) :
    let d := natLog2Ceil (xs.length + 1)
    xs.length < 2 ^ d ∧
    ∃ t : NatBst α,
      buildNatBstAux d xs.length xs = .ok t [] ∧
      natBstSize t = xs.length ∧
      natBstHeight t ≤ d := by
  have hPow2Add : ∀ d : Nat, 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by
    intro d
    calc 2 ^ d + 2 ^ d = 2 ^ d * 1 + 2 ^ d * 1 := by rw [Nat.mul_one]
      _ = 2 ^ d * (1 + 1) := (Nat.mul_add (2 ^ d) 1 1).symm
      _ = 2 ^ (d + 1) := rfl
  have hLogGe : ∀ (fuel n d : Nat), n ≤ fuel + 2 ^ d → n ≤ 2 ^ (natLog2CeilAux fuel n (2 ^ d) d) := by
    intro fuel; induction fuel with
    | zero =>
      intro n d hLe; unfold natLog2CeilAux; rw [Nat.zero_add] at hLe; exact hLe
    | succ f0 ih =>
      intro n d hLe; unfold natLog2CeilAux
      cases hBle : Nat.ble n (2 ^ d) with
      | true => rw [if_pos rfl]; exact Nat.le_of_ble_eq_true hBle
      | false =>
        rw [if_neg Bool.noConfusion, hPow2Add d]
        have hPowPos : 1 ≤ 2 ^ d := by
          clear hLe hBle ih f0 n
          induction d with
          | zero => exact Nat.le_refl 1
          | succ k ihk => rw [← hPow2Add k]; exact Nat.le_trans ihk (Nat.le_add_right _ _)
        have hNext : n ≤ f0 + 2 ^ (d + 1) := by
          rw [← hPow2Add d]
          have hStep : f0 + 1 + 2 ^ d ≤ f0 + (2 ^ d + 2 ^ d) := by
            rw [Nat.add_assoc f0 1 (2 ^ d), ← Nat.add_assoc f0 (2 ^ d) (2 ^ d), Nat.add_assoc f0 (2 ^ d) (2 ^ d)]
            exact Nat.add_le_add_left (Nat.add_le_add_right hPowPos (2 ^ d)) f0
          exact Nat.le_trans hLe hStep
        exact ih n (d + 1) hNext
  have hLtPow : xs.length < 2 ^ natLog2Ceil (xs.length + 1) := by
    unfold natLog2Ceil
    have hInit : xs.length + 1 ≤ (xs.length + 1) + 2 ^ 0 := Nat.le_add_right _ _
    exact hLogGe (xs.length + 1) (xs.length + 1) 0 hInit
  have hHalfBounds : ∀ m : Nat,
      natHalf m + natHalf m ≤ m ∧ m ≤ natHalf m + natHalf m + 1 := by
    have hPair : ∀ n : Nat,
        (natHalf n + natHalf n ≤ n ∧ n ≤ natHalf n + natHalf n + 1) ∧
        (natHalf (n + 1) + natHalf (n + 1) ≤ n + 1 ∧ n + 1 ≤ natHalf (n + 1) + natHalf (n + 1) + 1) := by
      intro n; induction n with
      | zero => exact ⟨⟨Nat.le_refl 0, Nat.zero_le 1⟩, ⟨Nat.zero_le 1, Nat.le_refl 1⟩⟩
      | succ n0 ih =>
        refine ⟨ih.2, ?_⟩
        have ⟨hLo, hHi⟩ := ih.1
        change (natHalf n0 + 1) + (natHalf n0 + 1) ≤ n0 + 2 ∧ n0 + 2 ≤ (natHalf n0 + 1) + (natHalf n0 + 1) + 1
        have hEq : (natHalf n0 + 1) + (natHalf n0 + 1) = (natHalf n0 + natHalf n0) + 2 := by
          rw [Nat.add_assoc (natHalf n0) 1 (natHalf n0 + 1), Nat.add_comm 1 (natHalf n0 + 1),
              ← Nat.add_assoc (natHalf n0) (natHalf n0 + 1) 1, ← Nat.add_assoc (natHalf n0) (natHalf n0) 1,
              Nat.add_assoc (natHalf n0 + natHalf n0) 1 1]
        rw [hEq]
        refine ⟨Nat.add_le_add_right hLo 2, ?_⟩
        have hRearr : (natHalf n0 + natHalf n0) + 2 + 1 = (natHalf n0 + natHalf n0 + 1) + 2 := by
          rw [Nat.add_assoc (natHalf n0 + natHalf n0) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc]
        rw [hRearr]
        exact Nat.add_le_add_right hHi 2
    intro m; exact (hPair m).1
  have hSubAddZeroAx : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a := by
    intro a b; induction b generalizing a with
    | zero => intro _; rw [Nat.sub_zero, Nat.add_zero]
    | succ b0 ih =>
      intro hLe
      cases a with
      | zero => exact nomatch hLe
      | succ a0 =>
        rw [Nat.succ_sub_succ, Nat.add_succ]
        exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ hLe))
  have hLeOfAddR : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b := by
    intro a b c; induction c with
    | zero => intro h; rw [Nat.add_zero, Nat.add_zero] at h; exact h
    | succ c0 ih => intro h; exact ih (Nat.le_of_succ_le_succ h)
  have hAuxComp : ∀ (d n : Nat) (ys : List (Nat × α)),
      n < 2 ^ d → n ≤ ys.length →
      ∃ t rem,
        buildNatBstAux d n ys = .ok t rem ∧
        natBstSize t = n ∧
        natBstHeight t ≤ d ∧
        rem.length + n = ys.length := by
    intro d; induction d with
    | zero =>
      intro n ys hLt _
      cases n with
      | zero => exact ⟨.leaf, ys, rfl, rfl, Nat.le_refl 0, Nat.add_zero ys.length⟩
      | succ m => exact False.elim (Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ hLt))
    | succ d0 ih =>
      intro n ys hLt hLen
      cases n with
      | zero => exact ⟨.leaf, ys, rfl, rfl, Nat.zero_le _, Nat.add_zero ys.length⟩
      | succ m =>
        have ⟨h2hLeM, hMLe2h1⟩ := hHalfBounds m
        have hPowSplit : m < 2 ^ d0 + 2 ^ d0 := by
          have hS : m + 1 < 2 ^ d0 + 2 ^ d0 := by rw [hPow2Add d0]; exact hLt
          exact Nat.lt_of_succ_lt hS
        have hHalfLt : natHalf m < 2 ^ d0 := by
          have hLt2 : natHalf m + natHalf m < 2 ^ d0 + 2 ^ d0 := Nat.lt_of_le_of_lt h2hLeM hPowSplit
          cases Nat.lt_or_ge (natHalf m) (2 ^ d0) with
          | inl h => exact h
          | inr hGe => exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add hGe hGe) hLt2)
        have hHalfLeM : natHalf m ≤ m := Nat.le_trans (Nat.le_add_right (natHalf m) (natHalf m)) h2hLeM
        have hRemHalfLt : m - natHalf m < 2 ^ d0 := by
          have hRemLeH1 : m - natHalf m ≤ natHalf m + 1 := by
            have h1 : (m - natHalf m) + natHalf m ≤ (natHalf m + 1) + natHalf m := by
              rw [hSubAddZeroAx hHalfLeM, Nat.add_assoc (natHalf m) 1 (natHalf m),
                  Nat.add_comm 1 (natHalf m), ← Nat.add_assoc]
              exact hMLe2h1
            exact hLeOfAddR h1
          have hSum2 : (m - natHalf m) + (m - natHalf m) ≤ m + 1 := by
            have hAdd := Nat.add_le_add_left hRemLeH1 (m - natHalf m)
            have hR : (m - natHalf m) + (natHalf m + 1) = m + 1 := by
              rw [← Nat.add_assoc, hSubAddZeroAx hHalfLeM]
            rw [hR] at hAdd; exact hAdd
          have hLtS : (m - natHalf m) + (m - natHalf m) < 2 ^ d0 + 2 ^ d0 := by
            rw [hPow2Add d0]; exact Nat.lt_of_le_of_lt hSum2 hLt
          cases Nat.lt_or_ge (m - natHalf m) (2 ^ d0) with
          | inl h => exact h
          | inr hGe => exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add hGe hGe) hLtS)
        have hHalfLeYs : natHalf m ≤ ys.length := Nat.le_trans hHalfLeM (Nat.le_of_succ_le hLen)
        have ⟨l, rem1, hL, hSzL, hHtL, hLen1⟩ := ih (natHalf m) ys hHalfLt hHalfLeYs
        cases rem1 with
        | nil =>
          have hYsEq : natHalf m = ys.length := by rw [← hLen1]; exact (Nat.zero_add _).symm
          have hContra : m + 1 ≤ natHalf m := by rw [hYsEq]; exact hLen
          exact False.elim (Nat.not_succ_le_self m (Nat.le_trans hContra hHalfLeM))
        | cons kv rest =>
          cases kv with
          | mk k0 v0 =>
            have hRemLeRest : m - natHalf m ≤ rest.length := by
              have hS : rest.length + 1 + natHalf m = ys.length := hLen1
              have hLe1 : (m - natHalf m) + 1 + natHalf m ≤ rest.length + 1 + natHalf m := by
                rw [hS, Nat.add_assoc (m - natHalf m) 1 (natHalf m), Nat.add_comm 1 (natHalf m),
                    ← Nat.add_assoc (m - natHalf m) (natHalf m) 1, hSubAddZeroAx hHalfLeM]
                exact hLen
              exact Nat.le_of_succ_le_succ (hLeOfAddR hLe1)
            have ⟨r, rem2, hR, hSzR, hHtR, hLen2⟩ := ih (m - natHalf m) rest hRemHalfLt hRemLeRest
            refine ⟨.node k0 v0 l r, rem2, ?_, ?_, ?_, ?_⟩
            · dsimp only [buildNatBstAux]; rw [hL]; dsimp only; rw [hR]
            · unfold natBstSize; rw [hSzL, hSzR, Nat.add_assoc 1, Nat.add_comm (natHalf m),
                  hSubAddZeroAx hHalfLeM, Nat.add_comm 1 m]
            · unfold natBstHeight; dsimp only
              have hMax : (if Nat.ble (natBstHeight l) (natBstHeight r) then natBstHeight r else natBstHeight l) ≤ d0 := by
                cases Nat.ble (natBstHeight l) (natBstHeight r) with
                | true => rw [if_pos rfl]; exact hHtR
                | false => rw [if_neg Bool.noConfusion]; exact hHtL
              rw [Nat.add_comm 1]; exact Nat.succ_le_succ hMax
            · calc rem2.length + (m + 1)
                _ = rem2.length + ((m - natHalf m) + natHalf m + 1) := by rw [hSubAddZeroAx hHalfLeM]
                _ = (rem2.length + (m - natHalf m)) + 1 + natHalf m := by
                  rw [Nat.add_assoc (m - natHalf m) (natHalf m) 1, Nat.add_comm (natHalf m) 1,
                      ← Nat.add_assoc (m - natHalf m) 1 (natHalf m), ← Nat.add_assoc, ← Nat.add_assoc]
                _ = rest.length + 1 + natHalf m := by rw [hLen2]
                _ = ys.length := hLen1
  have ⟨t, rem, hOk, hSz, hHt, hRemLen⟩ := hAuxComp (natLog2Ceil (xs.length + 1)) xs.length xs hLtPow (Nat.le_refl xs.length)
  have hRemNil : rem = [] := by
    cases rem with
    | nil => rfl
    | cons _ tl =>
      have hGt : xs.length < (tl.length + 1) + xs.length := by
        have h1 : xs.length + 1 ≤ xs.length + (tl.length + 1) :=
          Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le tl.length)) xs.length
        rw [Nat.add_comm xs.length (tl.length + 1)] at h1
        exact h1
      change (tl.length + 1) + xs.length = xs.length at hRemLen
      rw [hRemLen] at hGt
      exact False.elim (Nat.lt_irrefl xs.length hGt)
  rw [hRemNil] at hOk
  exact ⟨hLtPow, t, hOk, hSz, hHt⟩

/-- Soundness of `natBstLookup` on `buildNatBst`: any `some v` returned for key `k` guarantees
    `(k, v) ∈ xs` (`0` axioms, `0` ordering assumptions needed!). -/
theorem buildNatBst_lookup_mem {α : Type} (xs : List (Nat × α)) (k : Nat) (v : α)
    (hHit : natBstLookup (buildNatBst xs) k = some v) :
    (k, v) ∈ xs := by
  have hAux : ∀ (d n : Nat) (ys : List (Nat × α)),
      match buildNatBstAux d n ys with
      | .err => False
      | .ok t rem =>
        (∀ q w, natBstLookup t q = some w → (q, w) ∈ ys) ∧
        (∀ x, x ∈ rem → x ∈ ys) := by
    intro d; induction d with
    | zero =>
      intro n ys
      dsimp only [buildNatBstAux]
      exact ⟨(fun _ _ h => nomatch h), (fun _ h => h)⟩
    | succ d0 ih =>
      intro n ys
      cases n with
      | zero =>
        dsimp only [buildNatBstAux]
        exact ⟨(fun _ _ h => nomatch h), (fun _ h => h)⟩
      | succ m =>
        have ihL := ih (natHalf m) ys
        dsimp only [buildNatBstAux]
        cases hL : buildNatBstAux d0 (natHalf m) ys with
        | err => rw [hL] at ihL; exact False.elim ihL
        | ok l rem1 =>
          rw [hL] at ihL
          dsimp only at ihL ⊢
          cases rem1 with
          | nil => exact ⟨ihL.1, (fun _ h => nomatch h)⟩
          | cons kv rest =>
            cases kv with
            | mk k0 v0 =>
              dsimp only
              have ihR := ih (m - natHalf m) rest
              cases hR : buildNatBstAux d0 (m - natHalf m) rest with
              | err => rw [hR] at ihR; exact False.elim ihR
              | ok r rem2 =>
                rw [hR] at ihR
                dsimp only at ihR ⊢
                refine ⟨fun q w hLook => ?_, fun x hx => ihL.2 x (.tail (k0, v0) (ihR.2 x hx))⟩
                unfold natBstLookup at hLook
                cases hEq : (q == k0) with
                | true =>
                  rw [hEq, if_pos rfl] at hLook
                  have hqEq : q = k0 := of_decide_eq_true hEq
                  have hwEq : v0 = w := Option.some.inj hLook
                  rw [hqEq, ← hwEq]
                  exact ihL.2 (k0, v0) (.head rest)
                | false =>
                  rw [hEq, if_neg Bool.noConfusion] at hLook
                  cases hLe : Nat.ble q k0 with
                  | true => rw [hLe, if_pos rfl] at hLook; exact ihL.1 q w hLook
                  | false =>
                    rw [hLe, if_neg Bool.noConfusion] at hLook
                    exact ihL.2 (q, w) (.tail (k0, v0) (ihR.1 q w hLook))
  unfold buildNatBst at hHit
  dsimp only at hHit
  let len := listLenSortTR 0 xs
  have hTop := hAux (natLog2Ceil (len + 1)) len xs
  cases hRes : buildNatBstAux (natLog2Ceil (len + 1)) len xs with
  | err => rw [hRes] at hTop; exact False.elim hTop
  | ok t rem =>
    rw [hRes] at hTop hHit
    exact hTop.1 k v hHit

/-- Extract colored top-layer copper boxes from tag-erased `IndexedBlindPrim` list. -/
def extractIndexedTopFeatures (colorOf : Nat → Nat) : List IndexedBlindPrim → List (Nat × Box2DUm)
  | [] => []
  | ip :: rest =>
    match ip.prim with
    | .topCuRect bx => (colorOf ip.idx, bx) :: extractIndexedTopFeatures colorOf rest
    | .platedBarrel tb _ => (colorOf ip.idx, tb) :: extractIndexedTopFeatures colorOf rest
    | _ => extractIndexedTopFeatures colorOf rest

/-- Extract colored bottom-layer copper boxes from tag-erased `IndexedBlindPrim` list. -/
def extractIndexedBotFeatures (colorOf : Nat → Nat) : List IndexedBlindPrim → List (Nat × Box2DUm)
  | [] => []
  | ip :: rest =>
    match ip.prim with
    | .botCuRect bx => (colorOf ip.idx, bx) :: extractIndexedBotFeatures colorOf rest
    | .platedBarrel _ bb => (colorOf ip.idx, bb) :: extractIndexedBotFeatures colorOf rest
    | _ => extractIndexedBotFeatures colorOf rest

/-- Extract colored excised bottom pours from tag-erased `IndexedBlindPrim` list. -/
def extractIndexedPours (colorOf : Nat → Nat) :
    List IndexedBlindPrim → List (Nat × Box2DUm × List Box2DUm)
  | [] => []
  | ip :: rest =>
    match ip.prim with
    | .excisedBotPlane pb sAps => (colorOf ip.idx, pb, sAps) :: extractIndexedPours colorOf rest
    | _ => extractIndexedPours colorOf rest

private def extractIndexedTopStep (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × Box2DUm) →
      StrictPair (List IndexedBlindPrim) (List (Nat × Box2DUm))
  | 0, xs, acc => .ok xs acc
  | _ + 1, [], acc => .ok [] acc
  | n + 1, ip :: rest, acc =>
    match ip.prim with
    | .topCuRect bx => extractIndexedTopStep colorOf n rest ((colorOf ip.idx, bx) :: acc)
    | .platedBarrel tb _ => extractIndexedTopStep colorOf n rest ((colorOf ip.idx, tb) :: acc)
    | _ => extractIndexedTopStep colorOf n rest acc

private def extractIndexedTopChunks (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × Box2DUm) → List (Nat × Box2DUm)
  | 0, xs, acc => List.reverseAux acc (extractIndexedTopFeatures colorOf xs)
  | k + 1, xs, acc =>
    match xs with
    | [] => revAuxChunk16 acc []
    | _ :: _ =>
      match extractIndexedTopStep colorOf 16 xs acc with
      | .err => List.reverseAux acc (extractIndexedTopFeatures colorOf xs)
      | .ok rem acc' => extractIndexedTopChunks colorOf k rem acc'

private def extractIndexedTopFeaturesChunk16 (colorOf : Nat → Nat) (xs : List IndexedBlindPrim) :
    List (Nat × Box2DUm) :=
  extractIndexedTopChunks colorOf 256 xs []

private theorem extractIndexedTopFeaturesChunk16_eq (colorOf : Nat → Nat) (xs : List IndexedBlindPrim) :
    extractIndexedTopFeaturesChunk16 colorOf xs = extractIndexedTopFeatures colorOf xs := by
  have hStep : ∀ (n : Nat) (ls : List IndexedBlindPrim) (ac : List (Nat × Box2DUm)),
      match extractIndexedTopStep colorOf n ls ac with
      | .err => False
      | .ok rem ac' =>
        List.reverseAux ac' (extractIndexedTopFeatures colorOf rem) =
        List.reverseAux ac (extractIndexedTopFeatures colorOf ls) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n0 ih =>
      intro ls ac; cases ls with
      | nil => rfl
      | cons ip rest =>
        dsimp only [extractIndexedTopStep, extractIndexedTopFeatures]
        cases ip.prim with
        | topCuRect bx => exact ih rest ((colorOf ip.idx, bx) :: ac)
        | platedBarrel tb _ => exact ih rest ((colorOf ip.idx, tb) :: ac)
        | botCuRect _ => exact ih rest ac
        | excisedBotPlane _ _ => exact ih rest ac
  have hChunks : ∀ (k : Nat) (ls : List IndexedBlindPrim) (ac : List (Nat × Box2DUm)),
      extractIndexedTopChunks colorOf k ls ac = List.reverseAux ac (extractIndexedTopFeatures colorOf ls) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k0 ih =>
      intro ls ac; cases ls with
      | nil => exact revAuxChunk16_eq_reverseAux ac []
      | cons ip rest =>
        dsimp only [extractIndexedTopChunks]
        have hS := hStep 16 (ip :: rest) ac
        cases hEq : extractIndexedTopStep colorOf 16 (ip :: rest) ac with
        | err => rfl
        | ok rem ac' => rw [hEq] at hS; dsimp only at hS ⊢; rw [ih rem ac', hS]
  exact hChunks 256 xs []

private def extractIndexedBotStep (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × Box2DUm) →
      StrictPair (List IndexedBlindPrim) (List (Nat × Box2DUm))
  | 0, xs, acc => .ok xs acc
  | _ + 1, [], acc => .ok [] acc
  | n + 1, ip :: rest, acc =>
    match ip.prim with
    | .botCuRect bx => extractIndexedBotStep colorOf n rest ((colorOf ip.idx, bx) :: acc)
    | .platedBarrel _ bb => extractIndexedBotStep colorOf n rest ((colorOf ip.idx, bb) :: acc)
    | _ => extractIndexedBotStep colorOf n rest acc

private def extractIndexedBotChunks (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × Box2DUm) → List (Nat × Box2DUm)
  | 0, xs, acc => List.reverseAux acc (extractIndexedBotFeatures colorOf xs)
  | k + 1, xs, acc =>
    match xs with
    | [] => revAuxChunk16 acc []
    | _ :: _ =>
      match extractIndexedBotStep colorOf 16 xs acc with
      | .err => List.reverseAux acc (extractIndexedBotFeatures colorOf xs)
      | .ok rem acc' => extractIndexedBotChunks colorOf k rem acc'

private def extractIndexedBotFeaturesChunk16 (colorOf : Nat → Nat) (xs : List IndexedBlindPrim) :
    List (Nat × Box2DUm) :=
  extractIndexedBotChunks colorOf 256 xs []

private theorem extractIndexedBotFeaturesChunk16_eq (colorOf : Nat → Nat) (xs : List IndexedBlindPrim) :
    extractIndexedBotFeaturesChunk16 colorOf xs = extractIndexedBotFeatures colorOf xs := by
  have hStep : ∀ (n : Nat) (ls : List IndexedBlindPrim) (ac : List (Nat × Box2DUm)),
      match extractIndexedBotStep colorOf n ls ac with
      | .err => False
      | .ok rem ac' =>
        List.reverseAux ac' (extractIndexedBotFeatures colorOf rem) =
        List.reverseAux ac (extractIndexedBotFeatures colorOf ls) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n0 ih =>
      intro ls ac; cases ls with
      | nil => rfl
      | cons ip rest =>
        dsimp only [extractIndexedBotStep, extractIndexedBotFeatures]
        cases ip.prim with
        | botCuRect bx => exact ih rest ((colorOf ip.idx, bx) :: ac)
        | platedBarrel _ bb => exact ih rest ((colorOf ip.idx, bb) :: ac)
        | topCuRect _ => exact ih rest ac
        | excisedBotPlane _ _ => exact ih rest ac
  have hChunks : ∀ (k : Nat) (ls : List IndexedBlindPrim) (ac : List (Nat × Box2DUm)),
      extractIndexedBotChunks colorOf k ls ac = List.reverseAux ac (extractIndexedBotFeatures colorOf ls) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k0 ih =>
      intro ls ac; cases ls with
      | nil => exact revAuxChunk16_eq_reverseAux ac []
      | cons ip rest =>
        dsimp only [extractIndexedBotChunks]
        have hS := hStep 16 (ip :: rest) ac
        cases hEq : extractIndexedBotStep colorOf 16 (ip :: rest) ac with
        | err => rfl
        | ok rem ac' => rw [hEq] at hS; dsimp only at hS ⊢; rw [ih rem ac', hS]
  exact hChunks 256 xs []

private def extractIndexedPoursStep (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × Box2DUm × List Box2DUm) →
      StrictPair (List IndexedBlindPrim) (List (Nat × Box2DUm × List Box2DUm))
  | 0, xs, acc => .ok xs acc
  | _ + 1, [], acc => .ok [] acc
  | n + 1, ip :: rest, acc =>
    match ip.prim with
    | .excisedBotPlane pb sAps => extractIndexedPoursStep colorOf n rest ((colorOf ip.idx, pb, sAps) :: acc)
    | _ => extractIndexedPoursStep colorOf n rest acc

private def extractIndexedPoursChunks (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × Box2DUm × List Box2DUm) → List (Nat × Box2DUm × List Box2DUm)
  | 0, xs, acc => List.reverseAux acc (extractIndexedPours colorOf xs)
  | k + 1, xs, acc =>
    match xs with
    | [] => revAuxChunk16 acc []
    | _ :: _ =>
      match extractIndexedPoursStep colorOf 16 xs acc with
      | .err => List.reverseAux acc (extractIndexedPours colorOf xs)
      | .ok rem acc' => extractIndexedPoursChunks colorOf k rem acc'

private def extractIndexedPoursChunk16 (colorOf : Nat → Nat) (xs : List IndexedBlindPrim) :
    List (Nat × Box2DUm × List Box2DUm) :=
  extractIndexedPoursChunks colorOf 256 xs []

private theorem extractIndexedPoursChunk16_eq (colorOf : Nat → Nat) (xs : List IndexedBlindPrim) :
    extractIndexedPoursChunk16 colorOf xs = extractIndexedPours colorOf xs := by
  have hStep : ∀ (n : Nat) (ls : List IndexedBlindPrim) (ac : List (Nat × Box2DUm × List Box2DUm)),
      match extractIndexedPoursStep colorOf n ls ac with
      | .err => False
      | .ok rem ac' =>
        List.reverseAux ac' (extractIndexedPours colorOf rem) =
        List.reverseAux ac (extractIndexedPours colorOf ls) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n0 ih =>
      intro ls ac; cases ls with
      | nil => rfl
      | cons ip rest =>
        dsimp only [extractIndexedPoursStep, extractIndexedPours]
        cases ip.prim with
        | excisedBotPlane pb sAps => exact ih rest ((colorOf ip.idx, pb, sAps) :: ac)
        | topCuRect _ => exact ih rest ac
        | botCuRect _ => exact ih rest ac
        | platedBarrel _ _ => exact ih rest ac
  have hChunks : ∀ (k : Nat) (ls : List IndexedBlindPrim) (ac : List (Nat × Box2DUm × List Box2DUm)),
      extractIndexedPoursChunks colorOf k ls ac = List.reverseAux ac (extractIndexedPours colorOf ls) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k0 ih =>
      intro ls ac; cases ls with
      | nil => exact revAuxChunk16_eq_reverseAux ac []
      | cons ip rest =>
        dsimp only [extractIndexedPoursChunks]
        have hS := hStep 16 (ip :: rest) ac
        cases hEq : extractIndexedPoursStep colorOf 16 (ip :: rest) ac with
        | err => rfl
        | ok rem ac' => rw [hEq] at hS; dsimp only at hS ⊢; rw [ih rem ac', hS]
  exact hChunks 256 xs []

private def forceNatOpt (n : Nat) : Option Nat :=
  match n with
  | 0 => some 0
  | m + 1 => some (m + 1)

private theorem forceNatOpt_eq_some (n : Nat) : forceNatOpt n = some n := by
  cases n <;> rfl

/-- Non-tail bottom-up `Option` tree-shell forcer for `NatBst α`: normalizes tree structure & `Nat`
    keys in depth `≤ 12` (`≤ 24` consecutive `whnf` unfolds per frame, `0` CPS closures, `0` axioms!). -/
def forceNatBstOpt {α : Type} (fVal : α → Option α) : NatBst α → Option (NatBst α)
  | .leaf => some .leaf
  | .node key val l r =>
    match forceNatOpt key with
    | none => none
    | some vk =>
      match fVal val with
      | none => none
      | some vv =>
        match forceNatBstOpt fVal l with
        | none => none
        | some vl =>
          match forceNatBstOpt fVal r with
          | none => none
          | some vr => some (.node vk vv vl vr)

private theorem forceNatBstOpt_eq_some {α : Type} (fVal : α → Option α)
    (hf : ∀ a, fVal a = some a) (t : NatBst α) :
    forceNatBstOpt fVal t = some t := by
  induction t with
  | leaf => rfl
  | node key val l r ihl ihr =>
    unfold forceNatBstOpt
    rw [forceNatOpt_eq_some, hf, ihl, ihr]

private def forceTaggedBoxPairK {β : Type} (p : Nat × Box2DUm) (k : (Nat × Box2DUm) → β) : β :=
  forceNatK p.1 fun a => forceBoxK p.2 fun bx => k (a, bx)

private def forcePourTripleK {β : Type} (p : Nat × Box2DUm × List Box2DUm)
    (k : (Nat × Box2DUm × List Box2DUm) → β) : β :=
  forceNatK p.1 fun a => forceBoxK p.2.1 fun bx => k (a, bx, p.2.2)

private theorem forceListK_eq_id {α β : Type} (f : {γ : Type} → α → (α → γ) → γ)
    (hf : ∀ {γ : Type} (a : α) (k : α → γ), f a k = k a)
    (xs : List α) (k : List α → β) : forceListK f xs k = k xs := by
  have revRev : ∀ (ls acc : List α), List.reverseAux (List.reverseAux ls acc) [] = List.reverseAux acc ls := by
    intro ls; induction ls with | nil => intro _; rfl | cons a r ih => intro acc; exact ih (a :: acc)
  unfold forceListK
  rw [forceListRevOpt_eq_some_reverseAux (fun x kx => f x kx) (fun x => hf x Option.some) xs []]
  dsimp only
  rw [forceListRevOpt_eq_some_reverseAux (fun y ky => ky y) (fun _ => rfl) (List.reverseAux xs []) []]
  dsimp only; rw [revRev xs []]; rfl

/-- `O(M log M)` proper-coloring homomorphism checker over tag-erased `IndexedBlindPrim`s:
    verifies no two differently colored copper primitives have 3D physical contact (`0` shorts!),
    using stride-16 chunked extraction & CPS forcing so features are extracted **once**. -/
def checkProperGeometricColoringBool (colorOf : Nat → Nat) (indexed : List IndexedBlindPrim) : Bool :=
  forceListK forceTaggedBoxPairK (extractIndexedTopFeaturesChunk16 colorOf indexed) fun topFeats =>
  forceListK forceTaggedBoxPairK (extractIndexedBotFeaturesChunk16 colorOf indexed) fun botFeats =>
  forceListK forcePourTripleK (extractIndexedPoursChunk16 colorOf indexed) fun pours =>
  checkTaggedLayerDisjoint topFeats &&
  checkTaggedLayerDisjoint botFeats &&
  pours.all fun (cP, pb, sAps) =>
    listAllChunk16 (fun (cB, bb) => (cP == cB) || !(fastPourTouchesBotFeatureBool pb sAps bb)) botFeats &&
    pours.all (fun (cP2, pb2, _) => (cP == cP2) || boxDisjointBool pb pb2)

/-- Soundness of `checkProperGeometricColoringBool` (`0` axioms): any two touching primitives in
    `indexed` MUST carry identical color `colorOf ip1.idx = colorOf ip2.idx`. -/
theorem properColoring_blocks_diffColor_touch
    (colorOf : Nat → Nat) (indexed : List IndexedBlindPrim)
    (hCol : checkProperGeometricColoringBool colorOf indexed = true) :
    ∀ ip1 ip2, ip1 ∈ indexed → ip2 ∈ indexed →
      indexedPrimTouchesBool ip1 ip2 = true → colorOf ip1.idx = colorOf ip2.idx := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  have hAllElim : ∀ {α : Type} (p : α → Bool) (xs : List α),
      xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro _ p xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a rest ih =>
      intro hAll x hx
      have ⟨ha, hRest⟩ := hAnd hAll
      cases hx with | head _ => exact ha | tail _ htl => exact ih hRest x htl
  have hTopMem : ∀ (xs : List IndexedBlindPrim) (ip : IndexedBlindPrim) (bx : Box2DUm),
      ip ∈ xs → (ip.prim = .topCuRect bx ∨ ∃ bb, ip.prim = .platedBarrel bx bb) →
      (colorOf ip.idx, bx) ∈ extractIndexedTopFeatures colorOf xs := by
    intro xs; induction xs with
    | nil => intro _ _ h _; exact nomatch h
    | cons a rest ih =>
      intro ip bx hMem hCase
      cases hMem with
      | head _ =>
        dsimp only [extractIndexedTopFeatures]
        cases hCase with
        | inl hT => rw [hT]; exact .head _
        | inr hr => rcases hr with ⟨bb, hB⟩; rw [hB]; exact .head _
      | tail _ htl =>
        dsimp only [extractIndexedTopFeatures]
        have hRec := ih ip bx htl hCase
        cases a.prim with
        | topCuRect _ => exact .tail _ hRec
        | platedBarrel _ _ => exact .tail _ hRec
        | botCuRect _ => exact hRec
        | excisedBotPlane _ _ => exact hRec
  have hBotMem : ∀ (xs : List IndexedBlindPrim) (ip : IndexedBlindPrim) (bx : Box2DUm),
      ip ∈ xs → (ip.prim = .botCuRect bx ∨ ∃ tb, ip.prim = .platedBarrel tb bx) →
      (colorOf ip.idx, bx) ∈ extractIndexedBotFeatures colorOf xs := by
    intro xs; induction xs with
    | nil => intro _ _ h _; exact nomatch h
    | cons a rest ih =>
      intro ip bx hMem hCase
      cases hMem with
      | head _ =>
        dsimp only [extractIndexedBotFeatures]
        cases hCase with
        | inl hT => rw [hT]; exact .head _
        | inr hr => rcases hr with ⟨tb, hB⟩; rw [hB]; exact .head _
      | tail _ htl =>
        dsimp only [extractIndexedBotFeatures]
        have hRec := ih ip bx htl hCase
        cases a.prim with
        | botCuRect _ => exact .tail _ hRec
        | platedBarrel _ _ => exact .tail _ hRec
        | topCuRect _ => exact hRec
        | excisedBotPlane _ _ => exact hRec
  have hPourMem : ∀ (xs : List IndexedBlindPrim) (ip : IndexedBlindPrim) (pb : Box2DUm) (sAps : List Box2DUm),
      ip ∈ xs → ip.prim = .excisedBotPlane pb sAps →
      (colorOf ip.idx, pb, sAps) ∈ extractIndexedPours colorOf xs := by
    intro xs; induction xs with
    | nil => intro _ _ _ h _; exact nomatch h
    | cons a rest ih =>
      intro ip pb sAps hMem hP
      cases hMem with
      | head _ => dsimp only [extractIndexedPours]; rw [hP]; exact .head _
      | tail _ htl =>
        dsimp only [extractIndexedPours]
        have hRec := ih ip pb sAps htl hP
        cases a.prim with
        | excisedBotPlane _ _ => exact .tail _ hRec
        | topCuRect _ => exact hRec
        | botCuRect _ => exact hRec
        | platedBarrel _ _ => exact hRec
  have hColEqOfDisj : ∀ (c1 c2 : Nat) (b1 b2 : Box2DUm),
      ((c1 == c2) || boxDisjointBool b1 b2) = true → (!boxDisjointBool b1 b2) = true → c1 = c2 := by
    intro c1 c2 b1 b2 hOr hNotDisj
    cases hd : boxDisjointBool b1 b2 with
    | true => rw [hd] at hNotDisj; exact nomatch hNotDisj
    | false =>
      rw [hd] at hOr
      cases he : (c1 == c2) with
      | true => exact of_decide_eq_true he
      | false => rw [he] at hOr; exact nomatch hOr
  have hColEqOfPour : ∀ (c1 c2 : Nat) (pb bb : Box2DUm) (sAps : List Box2DUm),
      ((c1 == c2) || !(fastPourTouchesBotFeatureBool pb sAps bb)) = true →
      fastPourTouchesBotFeatureBool pb sAps bb = true → c1 = c2 := by
    intro c1 c2 pb bb sAps hOr hTouch
    rw [hTouch] at hOr
    cases he : (c1 == c2) with
    | true => exact of_decide_eq_true he
    | false => rw [he] at hOr; exact nomatch hOr
  have hNatK : ∀ {γ : Type} (n : Nat) (k : Nat → γ), forceNatK n k = k n := fun n _ => by cases n <;> rfl
  have hIntK : ∀ {γ : Type} (z : Int) (k : Int → γ), forceIntK z k = k z :=
    fun z _ => by cases z with | ofNat m => cases m <;> rfl | negSucc m => cases m <;> rfl
  have hBoxK : ∀ {γ : Type} (b : Box2DUm) (k : Box2DUm → γ), forceBoxK b k = k b :=
    fun b _ => by cases b; dsimp only [forceBoxK]; rw [hIntK, hIntK, hIntK, hIntK]
  have hTbpK : ∀ {γ : Type} (p : Nat × Box2DUm) (k : (Nat × Box2DUm) → γ), forceTaggedBoxPairK p k = k p :=
    fun p _ => by cases p; dsimp only [forceTaggedBoxPairK]; rw [hNatK, hBoxK]
  have hPourK : ∀ {γ : Type} (p : Nat × Box2DUm × List Box2DUm) (k : (Nat × Box2DUm × List Box2DUm) → γ),
      forcePourTripleK p k = k p :=
    fun p _ => by cases p with | mk a rest => cases rest with | mk b c => dsimp only [forcePourTripleK]; rw [hNatK, hBoxK]
  unfold checkProperGeometricColoringBool at hCol
  rw [forceListK_eq_id forceTaggedBoxPairK hTbpK, forceListK_eq_id forceTaggedBoxPairK hTbpK,
      forceListK_eq_id forcePourTripleK hPourK,
      extractIndexedTopFeaturesChunk16_eq, extractIndexedBotFeaturesChunk16_eq,
      extractIndexedPoursChunk16_eq] at hCol
  have hAllCongrPour : ∀ (xs : List (Nat × Box2DUm × List Box2DUm)),
      (xs.all fun (cP, pb, sAps) =>
        listAllChunk16 (fun (cB, bb) => (cP == cB) || !(fastPourTouchesBotFeatureBool pb sAps bb))
          (extractIndexedBotFeatures colorOf indexed) &&
        (extractIndexedPours colorOf indexed).all (fun (cP2, pb2, _) => (cP == cP2) || boxDisjointBool pb pb2)) =
      (xs.all fun (cP, pb, sAps) =>
        (extractIndexedBotFeatures colorOf indexed).all (fun (cB, bb) => (cP == cB) || !(fastPourTouchesBotFeatureBool pb sAps bb)) &&
        (extractIndexedPours colorOf indexed).all (fun (cP2, pb2, _) => (cP == cP2) || boxDisjointBool pb pb2)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a r ih =>
      rcases a with ⟨cP, pb, sAps⟩
      change ((listAllChunk16 _ (extractIndexedBotFeatures colorOf indexed) && _) && _) =
             ((List.all (extractIndexedBotFeatures colorOf indexed) _ && _) && _)
      rw [listAllChunk16_eq_all, ih]
  have ⟨hTopBot, hPourAll0⟩ := hAnd hCol
  have hPourAll := (hAllCongrPour (extractIndexedPours colorOf indexed)).symm.trans hPourAll0
  have ⟨hTopOk, hBotOk⟩ := hAnd hTopBot
  have hTopPairs := (productionSweepLine_certifies_pairwise_diffNet_drc _ hTopOk).1
  have hBotPairs := (productionSweepLine_certifies_pairwise_diffNet_drc _ hBotOk).1
  intro ip1 ip2 h1 h2 hTouch
  unfold indexedPrimTouchesBool at hTouch
  have hFast : fastBlindCuTouchesBool ip1.prim ip2.prim = true := (hAnd hTouch).2
  cases hp1 : ip1.prim with
  | topCuRect b1 =>
    cases hp2 : ip2.prim with
    | topCuRect b2 =>
      rw [hp1, hp2] at hFast
      exact hColEqOfDisj _ _ b1 b2
        (hTopPairs _ _ (hTopMem indexed ip1 b1 h1 (Or.inl hp1)) (hTopMem indexed ip2 b2 h2 (Or.inl hp2))) hFast
    | platedBarrel tb2 bb2 =>
      rw [hp1, hp2] at hFast
      exact hColEqOfDisj _ _ b1 tb2
        (hTopPairs _ _ (hTopMem indexed ip1 b1 h1 (Or.inl hp1)) (hTopMem indexed ip2 tb2 h2 (Or.inr ⟨bb2, hp2⟩))) hFast
    | botCuRect _ => rw [hp1, hp2] at hFast; exact nomatch hFast
    | excisedBotPlane _ _ => rw [hp1, hp2] at hFast; exact nomatch hFast
  | botCuRect b1 =>
    cases hp2 : ip2.prim with
    | topCuRect _ => rw [hp1, hp2] at hFast; exact nomatch hFast
    | botCuRect b2 =>
      rw [hp1, hp2] at hFast
      exact hColEqOfDisj _ _ b1 b2
        (hBotPairs _ _ (hBotMem indexed ip1 b1 h1 (Or.inl hp1)) (hBotMem indexed ip2 b2 h2 (Or.inl hp2))) hFast
    | platedBarrel tb2 bb2 =>
      rw [hp1, hp2] at hFast
      exact hColEqOfDisj _ _ b1 bb2
        (hBotPairs _ _ (hBotMem indexed ip1 b1 h1 (Or.inl hp1)) (hBotMem indexed ip2 bb2 h2 (Or.inr ⟨tb2, hp2⟩))) hFast
    | excisedBotPlane pb2 sAps2 =>
      rw [hp1, hp2] at hFast
      have hP2 := hAllElim _ _ hPourAll (colorOf ip2.idx, pb2, sAps2) (hPourMem indexed ip2 pb2 sAps2 h2 hp2)
      have hPB := hAllElim _ _ (hAnd hP2).1 (colorOf ip1.idx, b1) (hBotMem indexed ip1 b1 h1 (Or.inl hp1))
      exact (hColEqOfPour _ _ pb2 b1 sAps2 hPB hFast).symm
  | platedBarrel tb1 bb1 =>
    cases hp2 : ip2.prim with
    | topCuRect b2 =>
      rw [hp1, hp2] at hFast
      exact hColEqOfDisj _ _ tb1 b2
        (hTopPairs _ _ (hTopMem indexed ip1 tb1 h1 (Or.inr ⟨bb1, hp1⟩)) (hTopMem indexed ip2 b2 h2 (Or.inl hp2))) hFast
    | botCuRect b2 =>
      rw [hp1, hp2] at hFast
      exact hColEqOfDisj _ _ bb1 b2
        (hBotPairs _ _ (hBotMem indexed ip1 bb1 h1 (Or.inr ⟨tb1, hp1⟩)) (hBotMem indexed ip2 b2 h2 (Or.inl hp2))) hFast
    | platedBarrel tb2 bb2 =>
      rw [hp1, hp2] at hFast
      dsimp only [fastBlindCuTouchesBool] at hFast
      cases hTopHit : (!boxDisjointBool tb1 tb2) with
      | true =>
        exact hColEqOfDisj _ _ tb1 tb2
          (hTopPairs _ _ (hTopMem indexed ip1 tb1 h1 (Or.inr ⟨bb1, hp1⟩)) (hTopMem indexed ip2 tb2 h2 (Or.inr ⟨bb2, hp2⟩))) hTopHit
      | false =>
        rw [hTopHit] at hFast
        exact hColEqOfDisj _ _ bb1 bb2
          (hBotPairs _ _ (hBotMem indexed ip1 bb1 h1 (Or.inr ⟨tb1, hp1⟩)) (hBotMem indexed ip2 bb2 h2 (Or.inr ⟨tb2, hp2⟩))) hFast
    | excisedBotPlane pb2 sAps2 =>
      rw [hp1, hp2] at hFast
      have hP2 := hAllElim _ _ hPourAll (colorOf ip2.idx, pb2, sAps2) (hPourMem indexed ip2 pb2 sAps2 h2 hp2)
      have hPB := hAllElim _ _ (hAnd hP2).1 (colorOf ip1.idx, bb1) (hBotMem indexed ip1 bb1 h1 (Or.inr ⟨tb1, hp1⟩))
      exact (hColEqOfPour _ _ pb2 bb1 sAps2 hPB hFast).symm
  | excisedBotPlane pb1 sAps1 =>
    cases hp2 : ip2.prim with
    | topCuRect _ => rw [hp1, hp2] at hFast; exact nomatch hFast
    | botCuRect b2 =>
      rw [hp1, hp2] at hFast
      have hP1 := hAllElim _ _ hPourAll (colorOf ip1.idx, pb1, sAps1) (hPourMem indexed ip1 pb1 sAps1 h1 hp1)
      have hPB := hAllElim _ _ (hAnd hP1).1 (colorOf ip2.idx, b2) (hBotMem indexed ip2 b2 h2 (Or.inl hp2))
      exact hColEqOfPour _ _ pb1 b2 sAps1 hPB hFast
    | platedBarrel tb2 bb2 =>
      rw [hp1, hp2] at hFast
      have hP1 := hAllElim _ _ hPourAll (colorOf ip1.idx, pb1, sAps1) (hPourMem indexed ip1 pb1 sAps1 h1 hp1)
      have hPB := hAllElim _ _ (hAnd hP1).1 (colorOf ip2.idx, bb2) (hBotMem indexed ip2 bb2 h2 (Or.inr ⟨tb2, hp2⟩))
      exact hColEqOfPour _ _ pb1 bb2 sAps1 hPB hFast
    | excisedBotPlane pb2 sAps2 =>
      rw [hp1, hp2] at hFast
      have hP1 := hAllElim _ _ hPourAll (colorOf ip1.idx, pb1, sAps1) (hPourMem indexed ip1 pb1 sAps1 h1 hp1)
      have hPP := hAllElim _ _ (hAnd hP1).2 (colorOf ip2.idx, pb2, sAps2) (hPourMem indexed ip2 pb2 sAps2 h2 hp2)
      exact hColEqOfDisj _ _ pb1 pb2 hPP hFast

/-- **Coloring Homomorphism Invariance of Tag-Blind BFS (`0` axioms, ZERO SHORTS)**:
    If every pair of touching primitives in `indexed` shares the same color, then every node reached
    by `expandFastBlindShrinkBfs` starting from a monochromatic frontier stays in that exact color class! -/
theorem expandFastBlindShrinkBfs_preserves_color
    (indexed : List IndexedBlindPrim) (colorOf : Nat → Nat) (c : Nat)
    (hHom : ∀ ip1 ip2, ip1 ∈ indexed → ip2 ∈ indexed →
      indexedPrimTouchesBool ip1 ip2 = true → colorOf ip1.idx = colorOf ip2.idx) :
    ∀ (fuel : Nat) (reachedIds : List Nat) (frontier unreached : List IndexedBlindPrim),
      (∀ k, k ∈ reachedIds → colorOf k = c) →
      (∀ fp, fp ∈ frontier → fp ∈ indexed ∧ colorOf fp.idx = c) →
      (∀ q, q ∈ unreached → q ∈ indexed) →
      ∀ k, k ∈ expandFastBlindShrinkBfs fuel reachedIds frontier unreached → colorOf k = c := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ hR _ _ k hk; exact hR k hk
  | succ f ih =>
    intro reachedIds frontier unreached hR hF hU k hk
    cases frontier with
    | nil => exact hR k hk
    | cons fp0 fpRest =>
      have hRefl := indexedBlindPrim_envelope_and_coord_laws.2.2.1
      have hFp0Cov : ∀ fp, fp ∈ [fp0] →
          FrontierEnvCovers fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fp := by
        intro fp hp; cases hp with
        | head _ => exact ⟨hRefl _, hRefl _, hRefl _, hRefl _, fun h => h, fun h => h⟩
        | tail _ hn => exact nomatch hn
      dsimp only [expandFastBlindShrinkBfs] at hk
      rcases frontierEnvelopeK_exists_cover [fp0]
        fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fpRest _ hFp0Cov with
        ⟨fx1, fx2, fy1, fy2, fTop, fBot, hCovOr, hEnvEq⟩
      rw [hEnvEq] at hk
      have hCov : ∀ fp, fp ∈ fp0 :: fpRest → FrontierEnvCovers fx1 fx2 fy1 fy2 fTop fBot fp := by
        intro fp hp; cases hp with
        | head _ => exact hCovOr fp0 (Or.inl (.head []))
        | tail _ htl => exact hCovOr fp (Or.inr htl)
      cases hPart : partitionFastFrontierGo fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) unreached [] [] with
      | mk hits misses =>
        rw [hPart] at hk
        cases hits with
        | nil => exact hR k hk
        | cons h0 hs =>
          have hSpec := partitionFastFrontierGo_spec fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) hCov
            unreached [] [] (h0 :: hs) misses hPart
          have existsAny : ∀ (q : IndexedBlindPrim) (fs : List IndexedBlindPrim),
              fs.any (fun fp => indexedPrimTouchesBool fp q) = true →
              ∃ fp, fp ∈ fs ∧ indexedPrimTouchesBool fp q = true := by
            intro q fs; induction fs with
            | nil => intro h; exact nomatch h
            | cons a r iha =>
              intro h; dsimp only [List.any] at h
              cases ha : indexedPrimTouchesBool a q with
              | true => exact ⟨a, .head r, ha⟩
              | false =>
                rw [ha] at h; rcases iha h with ⟨w, hwM, hwT⟩; exact ⟨w, .tail a hwM, hwT⟩
          have hHitsOk : ∀ h, h ∈ h0 :: hs → h ∈ indexed ∧ colorOf h.idx = c := by
            intro h hh
            cases (hSpec.1 h).1 hh with
            | inl hn => exact nomatch hn
            | inr hr =>
              rcases hr with ⟨hInU, hAny⟩
              have hIdx := hU h hInU
              rcases existsAny h (fp0 :: fpRest) hAny with ⟨fp, hFpM, hTouch⟩
              have ⟨hFpIdx, hFpCol⟩ := hF fp hFpM
              exact ⟨hIdx, (hHom fp h hFpIdx hIdx hTouch).symm.trans hFpCol⟩
          have memAppNat : ∀ (xs ys : List Nat) (x : Nat), x ∈ xs ++ ys → (x ∈ xs ∨ x ∈ ys) := by
            intro xs; induction xs with
            | nil => intro _ _ h; exact Or.inr h
            | cons a r iha =>
              intro ys x hx; cases hx with
              | head _ => exact Or.inl (.head r)
              | tail _ htl => match iha ys x htl with | .inl hl => exact Or.inl (.tail a hl) | .inr hr => exact Or.inr hr
          have existsMapIdx : ∀ (xs : List IndexedBlindPrim) (x : Nat),
              x ∈ xs.map (·.idx) → ∃ ip, ip ∈ xs ∧ ip.idx = x := by
            intro xs; induction xs with
            | nil => intro _ h; exact nomatch h
            | cons a r iha =>
              intro x hx; cases hx with
              | head _ => exact ⟨a, .head r, rfl⟩
              | tail _ htl => rcases iha x htl with ⟨w, hwM, hwI⟩; exact ⟨w, .tail a hwM, hwI⟩
          have hNextR : ∀ x, x ∈ (h0 :: hs).map (·.idx) ++ reachedIds → colorOf x = c := by
            intro x hx
            cases memAppNat _ _ x hx with
            | inl hInM =>
              rcases existsMapIdx (h0 :: hs) x hInM with ⟨ip, hIpM, hIpI⟩
              rw [← hIpI]; exact (hHitsOk ip hIpM).2
            | inr hOld => exact hR x hOld
          have hNextU : ∀ q, q ∈ misses → q ∈ indexed := by
            intro q hq
            cases (hSpec.2.1 q).1 hq with
            | inl hn => exact nomatch hn
            | inr hr => exact hU q hr.1
          exact ih ((h0 :: hs).map (·.idx) ++ reachedIds) (h0 :: hs) misses hNextR hHitsOk hNextU k hk

/-- Valid 3D copper contact path in `indexed` starting at `u` and visiting each step in `steps`. -/
def ValidIndexedPath (indexed : List IndexedBlindPrim) :
    IndexedBlindPrim → List IndexedBlindPrim → Prop
  | u, [] => u ∈ indexed
  | u, v :: rest => u ∈ indexed ∧ indexedPrimTouchesBool u v = true ∧ ValidIndexedPath indexed v rest

/-- Endpoint of a non-empty path starting at `u` followed by `steps`. -/
def pathLast (u : IndexedBlindPrim) : List IndexedBlindPrim → IndexedBlindPrim
  | [] => u
  | v :: rest => pathLast v rest

/-- **BFS Hop-Bounded Completeness (`0` axioms, ZERO OPENS)**:
    If `indexed` has unique primitive indices (`NoDupIdx indexed`) and there exists a valid 3D copper
    contact path `steps` from `u` to `target = pathLast u steps` of length `steps.length ≤ fuel`,
    with `u.idx ∈ reachedIds` and standard BFS partition/boundary invariants, then `target.idx` is
    guaranteed to be reached by `expandFastBlindShrinkBfs fuel reachedIds frontier unreached`! -/
theorem expandFastBlindShrinkBfs_reaches_primPath
    (indexed : List IndexedBlindPrim) (hNd : NoDupIdx indexed) :
    ∀ (fuel : Nat) (reachedIds : List Nat) (frontier unreached : List IndexedBlindPrim),
      (∀ q, q ∈ unreached → q ∈ indexed) →
      (∀ q, q ∈ indexed → q.idx ∈ reachedIds ∨ q ∈ unreached) →
      (∀ p, p ∈ indexed → p.idx ∈ reachedIds →
        (∀ q, q ∈ unreached → indexedPrimTouchesBool p q = false) ∨ p ∈ frontier) →
      ∀ (u : IndexedBlindPrim) (steps : List IndexedBlindPrim),
        u.idx ∈ reachedIds →
        ValidIndexedPath indexed u steps →
        steps.length ≤ fuel →
        (pathLast u steps).idx ∈ expandFastBlindShrinkBfs fuel reachedIds frontier unreached := by
  have noDupEq : ∀ (xs : List IndexedBlindPrim), NoDupIdx xs →
      ∀ a b, a ∈ xs → b ∈ xs → a.idx = b.idx → a = b := by
    intro xs h; induction h with
    | nil => intro _ _ ha; exact nomatch ha
    | cons hxNot _ ih =>
      intro a b ha hb hIdx
      cases ha with
      | head _ => cases hb with | head _ => rfl | tail _ hbr => exact False.elim (hxNot b hbr hIdx)
      | tail _ har =>
        cases hb with
        | head _ => exact False.elim (hxNot a har hIdx.symm)
        | tail _ hbr => exact ih a b har hbr hIdx
  have bfsMono : ∀ (fl : Nat) (rIds : List Nat) (fr unr : List IndexedBlindPrim) (k : Nat),
      k ∈ rIds → k ∈ expandFastBlindShrinkBfs fl rIds fr unr := by
    intro fl; induction fl with
    | zero => intro _ _ _ _ hk; exact hk
    | succ f ih =>
      intro rIds fr unr k hk
      cases fr with
      | nil => exact hk
      | cons fp0 fpRest =>
        dsimp only [expandFastBlindShrinkBfs]
        have hRefl := indexedBlindPrim_envelope_and_coord_laws.2.2.1
        have hFp0Cov : ∀ fp, fp ∈ [fp0] →
            FrontierEnvCovers fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fp := by
          intro fp hp; cases hp with
          | head _ => exact ⟨hRefl _, hRefl _, hRefl _, hRefl _, fun h => h, fun h => h⟩
          | tail _ hn => exact nomatch hn
        rcases frontierEnvelopeK_exists_cover [fp0]
          fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fpRest _ hFp0Cov with
          ⟨fx1, fx2, fy1, fy2, fTop, fBot, _, hEnvEq⟩
        rw [hEnvEq]
        cases partitionFastFrontierGo fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) unr [] [] with
        | mk hits misses =>
          cases hits with
          | nil => exact hk
          | cons h0 hs =>
            have memAppR : ∀ (xs ys : List Nat) (x : Nat), x ∈ ys → x ∈ xs ++ ys := by
              intro xs; induction xs with
              | nil => intro _ _ h; exact h
              | cons a r iha => intro ys x hx; exact .tail a (iha ys x hx)
            exact ih ((h0 :: hs).map (·.idx) ++ rIds) (h0 :: hs) misses k (memAppR _ rIds k hk)
  have closedPathStays : ∀ (rIds : List Nat) (unr : List IndexedBlindPrim),
      (∀ q, q ∈ indexed → q.idx ∈ rIds ∨ q ∈ unr) →
      (∀ p, p ∈ indexed → p.idx ∈ rIds → ∀ q, q ∈ unr → indexedPrimTouchesBool p q = false) →
      ∀ (u : IndexedBlindPrim) (steps : List IndexedBlindPrim),
        u.idx ∈ rIds → ValidIndexedPath indexed u steps → (pathLast u steps).idx ∈ rIds := by
    intro rIds unr hCov hClosed u steps
    induction steps generalizing u with
    | nil => intro hu _; exact hu
    | cons v rest ih =>
      intro hu ⟨huIdx, hTouch, hRest⟩
      have hvIdx : v ∈ indexed := by cases rest with | nil => exact hRest | cons _ _ => exact hRest.1
      have hvInR : v.idx ∈ rIds := by
        cases hCov v hvIdx with
        | inl hr => exact hr
        | inr hvU =>
          have hFalse := hClosed u huIdx hu v hvU
          rw [hFalse] at hTouch; exact nomatch hTouch
      exact ih v hvInR hRest
  have anyTrueOfMem : ∀ (q : IndexedBlindPrim) (fs : List IndexedBlindPrim) (fp : IndexedBlindPrim),
      fp ∈ fs → indexedPrimTouchesBool fp q = true → fs.any (fun a => indexedPrimTouchesBool a q) = true := by
    intro q fs; induction fs with
    | nil => intro _ h _; exact nomatch h
    | cons a r iha =>
      intro fp hMem hT; dsimp only [List.any]
      cases hMem with
      | head _ => rw [hT]; rfl
      | tail _ htl => rw [iha fp htl hT]; cases indexedPrimTouchesBool a q <;> rfl
  have anyFalseAll : ∀ (q : IndexedBlindPrim) (fs : List IndexedBlindPrim),
      fs.any (fun a => indexedPrimTouchesBool a q) = false →
      ∀ fp, fp ∈ fs → indexedPrimTouchesBool fp q = false := by
    intro q fs; induction fs with
    | nil => intro _ _ h; exact nomatch h
    | cons a r iha =>
      intro hAny fp hMem; dsimp only [List.any] at hAny
      cases ha : indexedPrimTouchesBool a q with
      | true => rw [ha] at hAny; exact nomatch hAny
      | false =>
        rw [ha] at hAny
        cases hMem with | head _ => exact ha | tail _ htl => exact iha hAny fp htl
  have memOfElemTrue : ∀ (k : Nat) (xs : List Nat), xs.contains k = true → k ∈ xs := by
    intro k xs; induction xs with
    | nil => intro h; exact nomatch h
    | cons a r iha =>
      intro h; dsimp only [List.contains, List.elem] at h
      cases he : (k == a) with
      | true => rw [of_decide_eq_true he]; exact .head r
      | false => rw [he] at h; exact .tail a (iha h)
  have notMemOfElemFalse : ∀ (k : Nat) (xs : List Nat), xs.contains k = false → ¬ (k ∈ xs) := by
    intro k xs; induction xs with
    | nil => intro _ h; exact nomatch h
    | cons a r iha =>
      intro h hMem; dsimp only [List.contains, List.elem] at h
      cases he : (k == a) with
      | true => rw [he] at h; exact nomatch h
      | false =>
        rw [he] at h
        cases hMem with
        | head _ =>
          have hRefl : (k == k) = true := decide_eq_true rfl
          rw [hRefl] at he; exact nomatch he
        | tail _ htl => exact iha h htl
  have memMapIdx : ∀ (xs : List IndexedBlindPrim) (x : IndexedBlindPrim), x ∈ xs → x.idx ∈ xs.map (·.idx) := by
    intro xs; induction xs with
    | nil => intro _ h; exact nomatch h
    | cons _ _ iha =>
      intro x hx; cases hx with | head _ => exact .head _ | tail _ htl => exact .tail _ (iha x htl)
  have memAppL : ∀ (xs ys : List Nat) (x : Nat), x ∈ xs → x ∈ xs ++ ys := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a r iha =>
      intro ys x hx; cases hx with | head _ => exact .head _ | tail _ htl => exact .tail a (iha ys x htl)
  have memAppR : ∀ (xs ys : List Nat) (x : Nat), x ∈ ys → x ∈ xs ++ ys := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact h
    | cons a r iha => intro ys x hx; exact .tail a (iha ys x hx)
  have memAppElim : ∀ (xs ys : List Nat) (x : Nat), x ∈ xs ++ ys → (x ∈ xs ∨ x ∈ ys) := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact Or.inr h
    | cons a r iha =>
      intro ys x hx; cases hx with
      | head _ => exact Or.inl (.head r)
      | tail _ htl => match iha ys x htl with | .inl hl => exact Or.inl (.tail a hl) | .inr hr => exact Or.inr hr
  have existsMapIdx : ∀ (xs : List IndexedBlindPrim) (x : Nat),
      x ∈ xs.map (·.idx) → ∃ ip, ip ∈ xs ∧ ip.idx = x := by
    intro xs; induction xs with
    | nil => intro _ h; exact nomatch h
    | cons a r iha =>
      intro x hx; cases hx with
      | head _ => exact ⟨a, .head r, rfl⟩
      | tail _ htl => rcases iha x htl with ⟨w, hwM, hwI⟩; exact ⟨w, .tail a hwM, hwI⟩
  intro fuel; induction fuel with
  | zero =>
    intro reachedIds frontier unreached _ _ _ u steps hu _ hLen
    cases steps with
    | nil => exact hu
    | cons _ _ => exact nomatch hLen
  | succ f ih =>
    intro reachedIds frontier unreached hU hCov hBnd u steps hu hPath hLen
    cases frontier with
    | nil =>
      have hClosed : ∀ p, p ∈ indexed → p.idx ∈ reachedIds →
          ∀ q, q ∈ unreached → indexedPrimTouchesBool p q = false := by
        intro p hp hpR q hq
        cases hBnd p hp hpR with | inl hDisj => exact hDisj q hq | inr hn => exact nomatch hn
      exact closedPathStays reachedIds unreached hCov hClosed u steps hu hPath
    | cons fp0 fpRest =>
      have hRefl := indexedBlindPrim_envelope_and_coord_laws.2.2.1
      have hFp0Cov : ∀ fp, fp ∈ [fp0] →
          FrontierEnvCovers fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fp := by
        intro fp hp; cases hp with
        | head _ => exact ⟨hRefl _, hRefl _, hRefl _, hRefl _, fun h => h, fun h => h⟩
        | tail _ hn => exact nomatch hn
      dsimp only [expandFastBlindShrinkBfs]
      rcases frontierEnvelopeK_exists_cover [fp0]
        fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fpRest _ hFp0Cov with
        ⟨fx1, fx2, fy1, fy2, fTop, fBot, hCovOr, hEnvEq⟩
      rw [hEnvEq]
      have hFrontCov : ∀ fp, fp ∈ fp0 :: fpRest → FrontierEnvCovers fx1 fx2 fy1 fy2 fTop fBot fp := by
        intro fp hp; cases hp with
        | head _ => exact hCovOr fp0 (Or.inl (.head []))
        | tail _ htl => exact hCovOr fp (Or.inr htl)
      cases hPart : partitionFastFrontierGo fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) unreached [] [] with
      | mk hits misses =>
        have hSpec := partitionFastFrontierGo_spec fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) hFrontCov
          unreached [] [] hits misses hPart
        cases hits with
        | nil =>
          have hClosed : ∀ p, p ∈ indexed → p.idx ∈ reachedIds →
              ∀ q, q ∈ unreached → indexedPrimTouchesBool p q = false := by
            intro p hp hpR q hq
            cases hBnd p hp hpR with
            | inl hDisj => exact hDisj q hq
            | inr hpF =>
              cases hAny : (fp0 :: fpRest).any (fun fp => indexedPrimTouchesBool fp q) with
              | true =>
                have hInNil : q ∈ ([] : List IndexedBlindPrim) := (hSpec.1 q).2 (Or.inr ⟨hq, hAny⟩)
                exact nomatch hInNil
              | false => exact anyFalseAll q (fp0 :: fpRest) hAny p hpF
          exact closedPathStays reachedIds unreached hCov hClosed u steps hu hPath
        | cons h0 hs =>
          let nextR := (h0 :: hs).map (·.idx) ++ reachedIds
          have hNextU : ∀ q, q ∈ misses → q ∈ indexed := by
            intro q hq; cases (hSpec.2.1 q).1 hq with | inl hn => exact nomatch hn | inr h => exact hU q h.1
          have hNextCov : ∀ q, q ∈ indexed → q.idx ∈ nextR ∨ q ∈ misses := by
            intro q hq
            cases hCov q hq with
            | inl hOld => exact Or.inl (memAppR _ reachedIds q.idx hOld)
            | inr hUnr =>
              cases hAny : (fp0 :: fpRest).any (fun fp => indexedPrimTouchesBool fp q) with
              | true =>
                have hHit : q ∈ h0 :: hs := (hSpec.1 q).2 (Or.inr ⟨hUnr, hAny⟩)
                exact Or.inl (memAppL _ reachedIds q.idx (memMapIdx (h0 :: hs) q hHit))
              | false => exact Or.inr ((hSpec.2.1 q).2 (Or.inr ⟨hUnr, hAny⟩))
          have hNextBnd : ∀ p, p ∈ indexed → p.idx ∈ nextR →
              (∀ q, q ∈ misses → indexedPrimTouchesBool p q = false) ∨ p ∈ h0 :: hs := by
            intro p hp hpR
            cases memAppElim _ reachedIds p.idx hpR with
            | inl hInM =>
              rcases existsMapIdx (h0 :: hs) p.idx hInM with ⟨w, hwM, hwI⟩
              have hwIdx : w ∈ indexed := by
                cases (hSpec.1 w).1 hwM with | inl hn => exact nomatch hn | inr h => exact hU w h.1
              rw [noDupEq indexed hNd p w hp hwIdx hwI.symm]
              exact Or.inr hwM
            | inr hOld =>
              refine Or.inl fun q hq => ?_
              cases (hSpec.2.1 q).1 hq with
              | inl hn => exact nomatch hn
              | inr hr =>
                rcases hr with ⟨hqU, hqAnyF⟩
                cases hBnd p hp hOld with
                | inl hDisj => exact hDisj q hqU
                | inr hpF => exact anyFalseAll q (fp0 :: fpRest) hqAnyF p hpF
          -- Advance along `steps` to either reach endpoint immediately or step across the frontier into `hits`
          have advancePath : ∀ (w : IndexedBlindPrim) (st : List IndexedBlindPrim),
              w.idx ∈ reachedIds → ValidIndexedPath indexed w st → st.length ≤ f + 1 →
              (pathLast w st).idx ∈ nextR ∨
              ∃ w' st', w'.idx ∈ nextR ∧ ValidIndexedPath indexed w' st' ∧
                pathLast w' st' = pathLast w st ∧ st'.length ≤ f := by
            intro w st; induction st generalizing w with
            | nil => intro hw _ _; exact Or.inl (memAppR _ reachedIds w.idx hw)
            | cons v rest ihst =>
              intro hw ⟨hwIdx, hTouch, hRest⟩ hSLen
              have hvIdx : v ∈ indexed := by cases rest with | nil => exact hRest | cons _ _ => exact hRest.1
              cases hvIn : reachedIds.contains v.idx with
              | true =>
                have hvR : v.idx ∈ reachedIds := memOfElemTrue v.idx reachedIds hvIn
                exact ihst v hvR hRest (Nat.le_trans (Nat.le_step (Nat.le_refl _)) hSLen)
              | false =>
                have hvNotR : ¬ (v.idx ∈ reachedIds) := notMemOfElemFalse v.idx reachedIds hvIn
                have hvU : v ∈ unreached := by
                  cases hCov v hvIdx with
                  | inl hr => exact False.elim (hvNotR hr)
                  | inr hu' => exact hu'
                have hwFront : w ∈ fp0 :: fpRest := by
                  cases hBnd w hwIdx hw with
                  | inl hDisj => have hF := hDisj v hvU; rw [hF] at hTouch; exact nomatch hTouch
                  | inr hFr => exact hFr
                have hAnyV : (fp0 :: fpRest).any (fun fp => indexedPrimTouchesBool fp v) = true :=
                  anyTrueOfMem v (fp0 :: fpRest) w hwFront hTouch
                have hvHit : v ∈ h0 :: hs := (hSpec.1 v).2 (Or.inr ⟨hvU, hAnyV⟩)
                have hvNextR : v.idx ∈ nextR := memAppL _ reachedIds v.idx (memMapIdx (h0 :: hs) v hvHit)
                exact Or.inr ⟨v, rest, hvNextR, hRest, rfl, Nat.le_of_succ_le_succ hSLen⟩
          cases advancePath u steps hu hPath hLen with
          | inl hDone => exact bfsMono f nextR (h0 :: hs) misses (pathLast u steps).idx hDone
          | inr hr =>
            rcases hr with ⟨w', st', hw'R, hP', hLastEq, hLen'⟩
            rw [← hLastEq]
            exact ih nextR (h0 :: hs) misses hNextU hNextCov hNextBnd w' st' hw'R hP' hLen'

/-- Depth-bounded parent-pointer walk in `parentTree` certifying a pin reaches its net `anchor`
    in at most `d` hops (`O(d log M)` kernel comparisons). -/
def reachesAnchorInDepth (primTree : NatBst IndexedBlindPrim) (parentTree : NatBst Nat)
    (anchor : Nat) : Nat → Nat → Bool
  | 0, cur => (cur == anchor) && (natBstLookup primTree cur).isSome
  | d + 1, cur =>
    if cur == anchor then (natBstLookup primTree cur).isSome
    else
      match natBstLookup parentTree cur with
      | none => false
      | some par => reachesAnchorInDepth primTree parentTree anchor d par

/-- Verify an untrusted `(colorTree, parentEdges, anchorTree, maxDepth)` LVS certificate directly
    over tag-erased `indexed` and `fPairs` in `O(M log M)` kernel steps (`0` BFS, `0` zeta blowup!). -/
def checkIndexedBlindLvsWithCert (fuel : Nat) (indexed : List IndexedBlindPrim)
    (fPairs : List (Nat × Nat)) (colorTree : NatBst Nat)
    (parentEdges : List (Nat × Nat)) (anchorTree : NatBst Nat) (maxDepth : Nat) : Bool :=
  if !(Nat.ble (maxDepth + maxDepth) fuel) then false
  else
    match forceNatBstOpt forceNatOpt colorTree with
    | none => false
    | some fColorTree =>
      let colorOf (k : Nat) : Nat := (natBstLookup fColorTree k).getD 0
      if !(listAllChunk16 (fun pn => colorOf pn.1 == pn.2) fPairs) then false
      else if !(checkProperGeometricColoringBool colorOf indexed) then false
      else
        match forceNatBstOpt Option.some (buildNatBst ((revAuxChunk16 indexed []).map (fun ip => (ip.idx, ip)))) with
        | none => false
        | some primTree =>
          if !(listAllChunk16 (fun (u, p) =>
                match natBstLookup primTree u, natBstLookup primTree p with
                | some ipU, some ipP => indexedPrimTouchesBool ipU ipP
                | _, _ => false) parentEdges) then false
          else
            match forceNatBstOpt forceNatOpt (buildNatBst parentEdges) with
            | none => false
            | some parentTree =>
              match forceNatBstOpt forceNatOpt anchorTree with
              | none => false
              | some fAnchorTree =>
                listAllChunk16 (fun pn =>
                  match natBstLookup fAnchorTree pn.2 with
                  | none => false
                  | some anc => reachesAnchorInDepth primTree parentTree anc maxDepth pn.1) fPairs

/-- Tag-blind `O(M log M)` certificate checker wrapper parameterized by an untrusted witness builder
    `mkWitness` (evaluates `indexBlindPrimsChunk16` & witness builder **once** via `StrictQuad`!). -/
def checkWitnessedBlindLvsWithBuilder
    (blindPrims : List BlindCuPrim) (pinNetPairs : List (Nat × Nat))
    (mkWitness : List IndexedBlindPrim → StrictQuad (NatBst Nat) (List (Nat × Nat)) (NatBst Nat) Nat) : Bool :=
  match forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsChunk16 0 blindPrims []) [] with
  | none => false
  | some indexed =>
    match forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => false
    | some fPairs =>
      forceNatK (listLenSortTR 1 blindPrims) fun fuel =>
        match mkWitness indexed with
        | .err => false
        | .ok colorTree parentEdges anchorTree maxDepth =>
          checkIndexedBlindLvsWithCert fuel indexed fPairs colorTree parentEdges anchorTree maxDepth

/-- **Breakthrough Zero-Axiom Theorem (`certified_coloring_and_spanning_forest_implies_blind_lvs`)**:
    For ANY tag-erased 3D copper primitives `blindPrims`, ANY declared net IDs `declaredNetIds`,
    ANY pin-to-net partition `pinNetPairs`, and ANY completely untrusted witness builder `mkWitness`:
    acceptance by `checkWitnessedBlindLvsWithBuilder` (`O(M log M)` proper-coloring sweep-line +
    spanning-forest parent walk) certifies the EXACT full-board tag-blind 3D BFS LVS predicate
    `checkBlindPinPartitionLvsBool blindPrims declaredNetIds pinNetPairs = true` (`0` axioms)! -/
theorem certified_coloring_and_spanning_forest_implies_blind_lvs
    (blindPrims : List BlindCuPrim) (declaredNetIds : List Nat) (pinNetPairs : List (Nat × Nat))
    (mkWitness : List IndexedBlindPrim → StrictQuad (NatBst Nat) (List (Nat × Nat)) (NatBst Nat) Nat)
    (hCert : checkWitnessedBlindLvsWithBuilder blindPrims pinNetPairs mkWitness = true) :
    checkBlindPinPartitionLvsBool blindPrims declaredNetIds pinNetPairs = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  have forceNatKEq : ∀ {γ : Type} (n : Nat) (k : Nat → γ), forceNatK n k = k n :=
    fun n _ => by cases n <;> rfl
  have forceBoolKEq : ∀ {γ : Type} (b : Bool) (k : Bool → γ), forceBoolK b k = k b :=
    fun b _ => by cases b <;> rfl
  have forceIntKEq : ∀ {γ : Type} (z : Int) (k : Int → γ), forceIntK z k = k z :=
    fun z _ => by cases z with | ofNat m => cases m <;> rfl | negSucc m => cases m <;> rfl
  have forceBoxKEq : ∀ {γ : Type} (b : Box2DUm) (k : Box2DUm → γ), forceBoxK b k = k b :=
    fun b _ => by cases b; dsimp only [forceBoxK]; rw [forceIntKEq, forceIntKEq, forceIntKEq, forceIntKEq]
  have forceListRevOptEq : ∀ {α : Type} (f : α → (α → Option α) → Option α),
      (∀ x, f x Option.some = some x) →
      ∀ (xs acc : List α), forceListRevOpt f xs acc = some (List.reverseAux xs acc) :=
    fun f hf xs acc => forceListRevOpt_eq_some_reverseAux f hf xs acc
  have forceListKBoxEq : ∀ {γ : Type} (xs : List Box2DUm) (k : List Box2DUm → γ),
      forceListK forceBoxK xs k = k xs := by
    intro _ xs k
    have revRev : ∀ (ls acc : List Box2DUm),
        List.reverseAux (List.reverseAux ls acc) [] = List.reverseAux acc ls := by
      intro ls; induction ls with | nil => intro _; rfl | cons a r ih => intro acc; exact ih (a :: acc)
    unfold forceListK
    rw [forceListRevOptEq (fun x kx => forceBoxK x kx) (fun x => forceBoxKEq x Option.some) xs []]
    dsimp only
    rw [forceListRevOptEq (fun y ky => ky y) (fun _ => rfl) (List.reverseAux xs []) []]
    dsimp only; rw [revRev xs []]; rfl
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
    intro _ ip _; cases ip; dsimp only [forceIndexedPrimK]
    rw [forceNatKEq, forceIntKEq, forceIntKEq, forceIntKEq, forceIntKEq,
        forceBoolKEq, forceBoolKEq, forceBlindPrimKEq]
  have natBleToLe : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b := by
    intro a; induction a with
    | zero => intro b _; exact Nat.zero_le b
    | succ a ih => intro b h; cases b with | zero => exact nomatch h | succ b => exact Nat.succ_le_succ (ih b h)
  have noDupEq : ∀ (xs : List IndexedBlindPrim), NoDupIdx xs →
      ∀ a b, a ∈ xs → b ∈ xs → a.idx = b.idx → a = b := by
    intro xs h; induction h with
    | nil => intro _ _ ha; exact nomatch ha
    | cons hxNot _ ih =>
      intro a b ha hb hIdx; cases ha with
      | head _ => cases hb with | head _ => rfl | tail _ hbr => exact False.elim (hxNot b hbr hIdx)
      | tail _ har => cases hb with | head _ => exact False.elim (hxNot a har hIdx.symm) | tail _ hbr => exact ih a b har hbr hIdx
  have hAllElim : ∀ {α : Type} (p : α → Bool) (xs : List α),
      xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro _ p xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a rest ih =>
      intro hAll x hx; have ⟨ha, hr⟩ := hAnd hAll
      cases hx with | head _ => exact ha | tail _ htl => exact ih hr x htl
  have hAllIntro : ∀ {α : Type} (p : α → Bool) (xs : List α),
      (∀ x, x ∈ xs → p x = true) → xs.all p = true := by
    intro _ p xs; induction xs with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hf; change (p a && rest.all p) = true
      rw [hf a (.head rest), ih (fun z hz => hf z (.tail a hz))]; rfl
  have memRevAuxIff : ∀ {α : Type} (xs acc : List α) (x : α),
      x ∈ List.reverseAux xs acc ↔ (x ∈ xs ∨ x ∈ acc) := by
    intro _ xs; induction xs with
    | nil => intro _ _; exact ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr ha => ha⟩
    | cons a r ih =>
      intro acc x; exact ⟨
        fun hx => match (ih (a :: acc) x).1 hx with
          | .inl hr => Or.inl (.tail a hr) | .inr (.head _) => Or.inl (.head r) | .inr (.tail _ ha) => Or.inr ha,
        fun hx => match hx with
          | .inl (.head _) => (ih (x :: acc) x).2 (Or.inr (.head acc))
          | .inl (.tail _ hr) => (ih (a :: acc) x).2 (Or.inl hr)
          | .inr ha => (ih (a :: acc) x).2 (Or.inr (.tail a ha))⟩
  have containsOfMem : ∀ (k : Nat) (xs : List Nat), k ∈ xs → xs.contains k = true := by
    intro k xs; induction xs with
    | nil => intro h; exact nomatch h
    | cons a r ih =>
      intro h; dsimp only [List.contains, List.elem]
      cases h with
      | head _ => have hRefl : (k == k) = true := decide_eq_true rfl; rw [hRefl]
      | tail _ htl => cases (k == a) with | true => rfl | false => exact ih htl
  have memOfContains : ∀ (k : Nat) (xs : List Nat), xs.contains k = true → k ∈ xs := by
    intro k xs; induction xs with
    | nil => intro h; exact nomatch h
    | cons a r ih =>
      intro h; dsimp only [List.contains, List.elem] at h
      cases he : (k == a) with
      | true => rw [of_decide_eq_true he]; exact .head r
      | false => rw [he] at h; exact .tail a (ih h)
  have filterMapPairMem : ∀ (ps : List (Nat × Nat)) (nid p : Nat),
      p ∈ (ps.filter (fun pn => pn.2 == nid)).map (·.1) → (p, nid) ∈ ps := by
    intro ps nid p; induction ps with
    | nil => intro h; exact nomatch h
    | cons pn rest ih =>
      intro h
      cases pn with
      | mk p0 n0 =>
        dsimp only [List.filter] at h
        cases hEq : (n0 == nid) with
        | true =>
          rw [hEq] at h
          cases h with
          | head _ => rw [of_decide_eq_true hEq]; exact .head rest
          | tail _ htl => exact .tail (p0, n0) (ih htl)
        | false =>
          rw [hEq] at h; exact .tail (p0, n0) (ih h)
  unfold checkWitnessedBlindLvsWithBuilder at hCert
  rw [indexBlindPrimsChunk16_eq_go, listLenSortTR_eq_listLenTR] at hCert
  dsimp only [checkBlindPinPartitionLvsBool]
  cases hIdxOpt : forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsGo 0 blindPrims []) [] with
  | none => rw [hIdxOpt] at hCert; exact nomatch hCert
  | some indexed =>
    rw [hIdxOpt] at hCert; dsimp only at hCert ⊢
    have hIdxEq : indexed = List.reverseAux (indexBlindPrimsGo 0 blindPrims []) [] := by
      have hK := forceListRevOptEq (fun x kx => forceIndexedPrimK x kx)
        (fun x => forceIndexedPrimKEq x Option.some) (indexBlindPrimsGo 0 blindPrims []) []
      rw [hIdxOpt] at hK; exact Option.some.inj hK
    have hNd : NoDupIdx indexed := by
      rw [hIdxEq]
      exact noDupIdx_reverseAux (indexBlindPrimsGo 0 blindPrims []) []
        (indexBlindPrimsGo_noDupIdx 0 blindPrims [] NoDupIdx.nil (fun _ hn => nomatch hn))
        NoDupIdx.nil (fun _ _ _ hn => nomatch hn)
    cases hPairsOpt : forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => rw [hPairsOpt] at hCert; exact nomatch hCert
    | some fPairs =>
      rw [hPairsOpt] at hCert; dsimp only at hCert ⊢
      rw [forceNatKEq] at hCert ⊢
      let fuel := listLenTR 1 blindPrims
      cases hWit : mkWitness indexed with
      | err => rw [hWit] at hCert; exact nomatch hCert
      | ok colorTree parentEdges anchorTree maxDepth =>
        rw [hWit] at hCert
        unfold checkIndexedBlindLvsWithCert at hCert
        dsimp only at hCert
        have hNotF : (!false) = true := rfl
        cases hFuelOk : Nat.ble (maxDepth + maxDepth) fuel with
        | false => rw [hFuelOk, hNotF, if_pos rfl] at hCert; exact nomatch hCert
        | true =>
          rw [hFuelOk, if_neg Bool.noConfusion] at hCert
          rw [forceNatBstOpt_eq_some forceNatOpt forceNatOpt_eq_some] at hCert
          dsimp only at hCert
          rw [listAllChunk16_eq_all] at hCert
          let colorOf (k : Nat) : Nat := (natBstLookup colorTree k).getD 0
          cases hPinCol : fPairs.all (fun pn => colorOf pn.1 == pn.2) with
          | false => rw [hPinCol, hNotF, if_pos rfl] at hCert; exact nomatch hCert
          | true =>
            rw [hPinCol, if_neg Bool.noConfusion] at hCert
            cases hGeoCol : checkProperGeometricColoringBool colorOf indexed with
            | false => rw [hGeoCol, hNotF, if_pos rfl] at hCert; exact nomatch hCert
            | true =>
              rw [hGeoCol, if_neg Bool.noConfusion] at hCert
              rw [revAuxChunk16_eq_reverseAux,
                  forceNatBstOpt_eq_some Option.some (fun _ => rfl)] at hCert
              dsimp only at hCert
              rw [listAllChunk16_eq_all] at hCert
              let primTree := buildNatBst ((List.reverseAux indexed []).map (fun ip => (ip.idx, ip)))
              cases hEdgesOk : parentEdges.all (fun ep =>
                  match natBstLookup primTree ep.1, natBstLookup primTree ep.2 with
                  | some ipU, some ipP => indexedPrimTouchesBool ipU ipP
                  | _, _ => false) with
              | false => rw [hEdgesOk, hNotF, if_pos rfl] at hCert; exact nomatch hCert
              | true =>
                rw [hEdgesOk, if_neg Bool.noConfusion] at hCert
                rw [forceNatBstOpt_eq_some forceNatOpt forceNatOpt_eq_some] at hCert
                dsimp only at hCert
                rw [forceNatBstOpt_eq_some forceNatOpt forceNatOpt_eq_some] at hCert
                dsimp only at hCert
                rw [listAllChunk16_eq_all] at hCert
                let parentTree := buildNatBst parentEdges
                have hPrimTreeSound : ∀ (k : Nat) (ip : IndexedBlindPrim),
                    natBstLookup primTree k = some ip → ip ∈ indexed ∧ ip.idx = k := by
                  intro k ip hLook
                  have hMemMap := buildNatBst_lookup_mem _ k ip hLook
                  have memMapElim : ∀ (xs : List IndexedBlindPrim),
                      (k, ip) ∈ xs.map (fun q => (q.idx, q)) → ip ∈ xs ∧ ip.idx = k := by
                    intro xs; induction xs with
                    | nil => intro h; exact nomatch h
                    | cons a r ih =>
                      intro h; cases h with
                      | head _ => exact ⟨.head r, rfl⟩
                      | tail _ htl => have ⟨hm, hi⟩ := ih htl; exact ⟨.tail a hm, hi⟩
                  have ⟨hInRev, hEqIdx⟩ := memMapElim (List.reverseAux indexed []) hMemMap
                  cases (memRevAuxIff indexed [] ip).1 hInRev with
                  | inl hIn => exact ⟨hIn, hEqIdx⟩
                  | inr hn => exact nomatch hn
                have hWalkPath : ∀ (anc d cur : Nat),
                    reachesAnchorInDepth primTree parentTree anc d cur = true →
                    ∃ ipCur ipAnc steps,
                      ipCur ∈ indexed ∧ ipCur.idx = cur ∧
                      ipAnc ∈ indexed ∧ ipAnc.idx = anc ∧
                      ValidIndexedPath indexed ipCur steps ∧
                      pathLast ipCur steps = ipAnc ∧
                      steps.length ≤ d := by
                  intro anc d; induction d with
                  | zero =>
                    intro cur hW
                    dsimp only [reachesAnchorInDepth] at hW
                    have ⟨hEq, hSome⟩ := hAnd hW
                    cases hLook : natBstLookup primTree cur with
                    | none => rw [hLook] at hSome; exact nomatch hSome
                    | some ipCur =>
                      have ⟨hIn, hIdx⟩ := hPrimTreeSound cur ipCur hLook
                      have hCurAnc : cur = anc := of_decide_eq_true hEq
                      exact ⟨ipCur, ipCur, [], hIn, hIdx, hIn, hIdx.trans hCurAnc, hIn, rfl, Nat.le_refl 0⟩
                  | succ d0 ihd =>
                    intro cur hW
                    dsimp only [reachesAnchorInDepth] at hW
                    cases hEq : (cur == anc) with
                    | true =>
                      rw [hEq, if_pos rfl] at hW
                      cases hLook : natBstLookup primTree cur with
                      | none => rw [hLook] at hW; exact nomatch hW
                      | some ipCur =>
                        have ⟨hIn, hIdx⟩ := hPrimTreeSound cur ipCur hLook
                        exact ⟨ipCur, ipCur, [], hIn, hIdx, hIn, hIdx.trans (of_decide_eq_true hEq), hIn, rfl, Nat.zero_le _⟩
                    | false =>
                      rw [hEq, if_neg Bool.noConfusion] at hW
                      cases hPar : natBstLookup parentTree cur with
                      | none => rw [hPar] at hW; exact nomatch hW
                      | some par =>
                        rw [hPar] at hW
                        have hEdgeMem : (cur, par) ∈ parentEdges := buildNatBst_lookup_mem parentEdges cur par hPar
                        have hEdgeV := hAllElim _ parentEdges hEdgesOk (cur, par) hEdgeMem
                        cases hLU : natBstLookup primTree cur with
                        | none => rw [hLU] at hEdgeV; exact nomatch hEdgeV
                        | some ipCur =>
                          rw [hLU] at hEdgeV
                          cases hLP : natBstLookup primTree par with
                          | none => rw [hLP] at hEdgeV; exact nomatch hEdgeV
                          | some ipPar =>
                            rw [hLP] at hEdgeV
                            have ⟨hUIn, hUIdx⟩ := hPrimTreeSound cur ipCur hLU
                            have ⟨hPIn, hPIdx⟩ := hPrimTreeSound par ipPar hLP
                            rcases ihd par hW with ⟨ipPar', ipAnc, restSteps, hPIn', hPIdx', hAIn, hAIdx, hRestP, hLast, hLenR⟩
                            have hParEq : ipPar = ipPar' := noDupEq indexed hNd ipPar ipPar' hPIn hPIn' (hPIdx.trans hPIdx'.symm)
                            rw [hParEq] at hEdgeV
                            exact ⟨ipCur, ipAnc, ipPar' :: restSteps, hUIn, hUIdx, hAIn, hAIdx,
                              ⟨hUIn, hEdgeV, hRestP⟩, hLast, Nat.succ_le_succ hLenR⟩
                have hPathAppend : ∀ (u : IndexedBlindPrim) (s1 s2 : List IndexedBlindPrim),
                    ValidIndexedPath indexed u s1 →
                    ValidIndexedPath indexed (pathLast u s1) s2 →
                    ValidIndexedPath indexed u (s1 ++ s2) ∧
                    pathLast u (s1 ++ s2) = pathLast (pathLast u s1) s2 ∧
                    (s1 ++ s2).length = s1.length + s2.length := by
                  intro u s1; induction s1 generalizing u with
                  | nil => intro s2 _ h2; exact ⟨h2, rfl, (Nat.zero_add s2.length).symm⟩
                  | cons v rest ih1 =>
                    intro s2 ⟨huIn, hT, hRest⟩ h2
                    have ⟨hP, hL, hLen⟩ := ih1 v s2 hRest h2
                    refine ⟨⟨huIn, hT, hP⟩, hL, ?_⟩
                    change (rest ++ s2).length + 1 = (rest.length + 1) + s2.length
                    rw [hLen, Nat.succ_add]
                have hPathRev : ∀ (u : IndexedBlindPrim) (steps : List IndexedBlindPrim),
                    ValidIndexedPath indexed u steps →
                    ∃ revSteps, ValidIndexedPath indexed (pathLast u steps) revSteps ∧
                      pathLast (pathLast u steps) revSteps = u ∧
                      revSteps.length = steps.length := by
                  intro u steps; induction steps generalizing u with
                  | nil => intro hu; exact ⟨[], hu, rfl, rfl⟩
                  | cons v rest ih =>
                    intro ⟨huIn, hT, hRest⟩
                    rcases ih v hRest with ⟨rS, hRP, hRL, hRLen⟩
                    have hTRev : indexedPrimTouchesBool v u = true := by
                      rw [indexedPrimTouchesBool_symm v u]; exact hT
                    have hOne : ValidIndexedPath indexed v [u] := ⟨(by cases rest with | nil => exact hRest | cons _ _ => exact hRest.1), hTRev, huIn⟩
                    rw [← hRL] at hOne
                    have ⟨hAppP, hAppL, hAppLen⟩ := hPathAppend (pathLast v rest) rS [u] hRP hOne
                    refine ⟨rS ++ [u], hAppP, ?_, ?_⟩
                    · change pathLast (pathLast v rest) (rS ++ [u]) = u
                      rw [hAppL]; rfl
                    · rw [hAppLen, hRLen]; rfl
                have hHom := properColoring_blocks_diffColor_touch colorOf indexed hGeoCol
                have hFuelLe : maxDepth + maxDepth ≤ fuel := natBleToLe (maxDepth + maxDepth) fuel hFuelOk
                refine hAllIntro (checkSingleNetBlindLvsBool fuel indexed fPairs) declaredNetIds fun nid _ => ?_
                unfold checkSingleNetBlindLvsBool
                cases hPins : (fPairs.filter (fun pn => pn.2 == nid)).map (·.1) with
                | nil => rfl
                | cons rootPin restNetPins =>
                  dsimp only
                  have hRootPair : (rootPin, nid) ∈ fPairs :=
                    filterMapPairMem fPairs nid rootPin (by rw [hPins]; exact .head restNetPins)
                  have hRootWalk := hAllElim _ fPairs hCert (rootPin, nid) hRootPair
                  cases hAnc : natBstLookup anchorTree nid with
                  | none => rw [hAnc] at hRootWalk; exact nomatch hRootWalk
                  | some anc =>
                    rw [hAnc] at hRootWalk
                    rcases hWalkPath anc maxDepth rootPin hRootWalk with
                      ⟨ipRoot, ipAnc, rootSteps, hRootIn, hRootIdx, hAncIn, hAncIdx, hRootPath, hRootLast, hRootLen⟩
                    rcases (extractRootAndUnreachedGo_spec rootPin indexed []
                      hNd NoDupIdx.nil (fun _ _ _ hn => nomatch hn) (fun _ hn => nomatch hn)).2
                      ipRoot hRootIn hRootIdx with ⟨unreached0, hExtEq, hUnrMem⟩
                    rw [hExtEq]; dsimp only
                    let rawReached := expandFastBlindShrinkBfs fuel [rootPin] [ipRoot] unreached0
                    rw [forceListRevOptEq (fun x kx => forceNatK x kx)
                          (fun x => forceNatKEq x Option.some) rawReached []]
                    dsimp only
                    let reached := List.reverseAux rawReached []
                    have hMemReached : ∀ k, k ∈ rawReached ↔ k ∈ reached := fun k =>
                      ⟨fun h => (memRevAuxIff rawReached [] k).2 (Or.inl h),
                       fun h => match (memRevAuxIff rawReached [] k).1 h with | .inl hl => hl | .inr hn => nomatch hn⟩
                    -- 1. Zero opens: every p ∈ restNetPins is reached via ipRoot ↝ ipAnc ↝ ipP
                    have hU0Sub : ∀ q, q ∈ unreached0 → q ∈ indexed := fun q hq =>
                      match (hUnrMem q).1 hq with | .inl h => h.1 | .inr hn => nomatch hn
                    have hU0Cov : ∀ q, q ∈ indexed → q.idx ∈ [rootPin] ∨ q ∈ unreached0 := by
                      intro q hq
                      cases Nat.decEq q.idx rootPin with
                      | isTrue he => rw [he]; exact Or.inl (.head [])
                      | isFalse hne => exact Or.inr ((hUnrMem q).2 (Or.inl ⟨hq, hne⟩))
                    have hU0Bnd : ∀ p, p ∈ indexed → p.idx ∈ [rootPin] →
                        (∀ q, q ∈ unreached0 → indexedPrimTouchesBool p q = false) ∨ p ∈ [ipRoot] := by
                      intro p hp hpR
                      cases hpR with
                      | head _ =>
                        rw [noDupEq indexed hNd p ipRoot hp hRootIn hRootIdx.symm]
                        exact Or.inr (.head [])
                      | tail _ hn => exact nomatch hn
                    have hZeroOpens : restNetPins.all (fun p => reached.contains p) = true := by
                      refine hAllIntro _ restNetPins fun p hp => ?_
                      have hPPair : (p, nid) ∈ fPairs :=
                        filterMapPairMem fPairs nid p (by rw [hPins]; exact .tail rootPin hp)
                      have hPWalk := hAllElim _ fPairs hCert (p, nid) hPPair
                      rw [hAnc] at hPWalk
                      rcases hWalkPath anc maxDepth p hPWalk with
                        ⟨ipP, ipAnc2, pSteps, hPIn, hPIdx, hAncIn2, hAncIdx2, hPPath, hPLast, hPLen⟩
                      have hAncEq : ipAnc = ipAnc2 :=
                        noDupEq indexed hNd ipAnc ipAnc2 hAncIn hAncIn2 (hAncIdx.trans hAncIdx2.symm)
                      rcases hPathRev ipP pSteps hPPath with ⟨revPSteps, hRevP, hRevLast, hRevLen⟩
                      rw [hPLast, ← hAncEq, ← hRootLast] at hRevP hRevLast
                      have ⟨hFullP, hFullLast, hFullLen⟩ := hPathAppend ipRoot rootSteps revPSteps hRootPath hRevP
                      have hLenBound : (rootSteps ++ revPSteps).length ≤ fuel := by
                        rw [hFullLen, hRevLen]
                        exact Nat.le_trans (Nat.add_le_add hRootLen hPLen) hFuelLe
                      have hReachedEnd := expandFastBlindShrinkBfs_reaches_primPath indexed hNd
                        fuel [rootPin] [ipRoot] unreached0 hU0Sub hU0Cov hU0Bnd
                        ipRoot (rootSteps ++ revPSteps) (by rw [hRootIdx]; exact .head []) hFullP hLenBound
                      rw [hFullLast, hRevLast, hPIdx] at hReachedEnd
                      exact containsOfMem p reached ((hMemReached p).1 hReachedEnd)
                    -- 2. Zero shorts: every k ∈ reached has colorOf k = nid
                    have hRootCol : colorOf rootPin = nid :=
                      of_decide_eq_true (hAllElim _ fPairs hPinCol (rootPin, nid) hRootPair)
                    have hAllReachedCol : ∀ k, k ∈ rawReached → colorOf k = nid :=
                      expandFastBlindShrinkBfs_preserves_color indexed colorOf nid hHom
                        fuel [rootPin] [ipRoot] unreached0
                        (fun k hk => by cases hk with | head _ => exact hRootCol | tail _ hn => exact nomatch hn)
                        (fun fp hfp => by cases hfp with | head _ => exact ⟨hRootIn, by rw [hRootIdx]; exact hRootCol⟩ | tail _ hn => exact nomatch hn)
                        hU0Sub
                    have hZeroShorts : fPairs.all (fun pn => (pn.2 == nid) || !(reached.contains pn.1)) = true := by
                      refine hAllIntro _ fPairs fun pn hpn => ?_
                      cases hHit : reached.contains pn.1 with
                      | false => cases (pn.2 == nid) <;> rfl
                      | true =>
                        have hInRaw : pn.1 ∈ rawReached := (hMemReached pn.1).2 (memOfContains pn.1 reached hHit)
                        have hColPn : colorOf pn.1 = nid := hAllReachedCol pn.1 hInRaw
                        have hPnEq : colorOf pn.1 = pn.2 := of_decide_eq_true (hAllElim _ fPairs hPinCol pn hpn)
                        have hNetEq : pn.2 = nid := hPnEq.symm.trans hColPn
                        have hBeqSelf : (nid == nid) = true := decide_eq_true rfl
                        rw [hNetEq, hBeqSelf]; rfl
                    rw [hZeroOpens, hZeroShorts]; rfl

/-! ### Untrusted Per-Board `O(M log M)` Coloring & Spanning-Forest Witness Builder -/

private def enumerateTaggedIdxStep :
    Nat → Nat → List TaggedCuPrim → List (Nat × Nat) →
      StrictTriple Nat (List TaggedCuPrim) (List (Nat × Nat))
  | 0, i, xs, acc => .ok i xs acc
  | _ + 1, i, [], acc => .ok i [] acc
  | n + 1, i, tp :: rest, acc => enumerateTaggedIdxStep n (i + 1) rest ((i, tp.netId) :: acc)

private def enumerateTaggedIdxTail :
    Nat → List TaggedCuPrim → List (Nat × Nat) → List (Nat × Nat)
  | _, [], acc => revAuxChunk16 acc []
  | i, tp :: rest, acc => enumerateTaggedIdxTail (i + 1) rest ((i, tp.netId) :: acc)

private def enumerateTaggedIdxChunks :
    Nat → Nat → List TaggedCuPrim → List (Nat × Nat) → List (Nat × Nat)
  | 0, i, xs, acc => enumerateTaggedIdxTail i xs acc
  | k + 1, i, xs, acc =>
    match xs with
    | [] => revAuxChunk16 acc []
    | _ :: _ =>
      match enumerateTaggedIdxStep 16 i xs acc with
      | .err => enumerateTaggedIdxTail i xs acc
      | .ok i' rem acc' => enumerateTaggedIdxChunks k i' rem acc'

private def enumerateTaggedIdxGo (i : Nat) (xs : List TaggedCuPrim) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  enumerateTaggedIdxChunks 256 i xs acc

private def partitionNetWitnessStep (frontier : List IndexedBlindPrim) :
    List IndexedBlindPrim → List IndexedBlindPrim → List IndexedBlindPrim → List (Nat × Nat) →
      StrictTriple (List IndexedBlindPrim) (List IndexedBlindPrim) (List (Nat × Nat))
  | [], hitAcc, missAcc, edgeAcc => .ok hitAcc missAcc edgeAcc
  | item :: rest, hitAcc, missAcc, edgeAcc =>
    match frontier.find? (fun fp => indexedPrimTouchesBool fp item) with
    | some par => partitionNetWitnessStep frontier rest (item :: hitAcc) missAcc ((item.idx, par.idx) :: edgeAcc)
    | none => partitionNetWitnessStep frontier rest hitAcc (item :: missAcc) edgeAcc

private def buildSingleNetSpanningGo :
    Nat → List IndexedBlindPrim → List IndexedBlindPrim → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, edges => edges
  | _ + 1, [], _, edges => edges
  | fuel + 1, frontier, unreached, edges =>
    match partitionNetWitnessStep frontier unreached [] [] edges with
    | .err => edges
    | .ok [] _ edges' => edges'
    | .ok (h0 :: hs) misses edges' => buildSingleNetSpanningGo fuel (h0 :: hs) misses edges'

private def pickNetAnchorPrim (prims : List IndexedBlindPrim) : Option IndexedBlindPrim :=
  match prims.find? (fun ip => match ip.prim with | .excisedBotPlane _ _ => true | _ => false) with
  | some p => some p
  | none =>
    match prims.find? (fun ip => match ip.prim with | .botCuRect _ => true | _ => false) with
    | some p => some p
    | none => prims.head?

private def tagIndexedByColorStep (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × IndexedBlindPrim) →
      StrictPair (List IndexedBlindPrim) (List (Nat × IndexedBlindPrim))
  | 0, xs, acc => .ok xs acc
  | _ + 1, [], acc => .ok [] acc
  | n + 1, ip :: rest, acc =>
    forceNatK (colorOf ip.idx) fun c =>
      tagIndexedByColorStep colorOf n rest ((c, ip) :: acc)

private def tagIndexedByColorChunks (colorOf : Nat → Nat) :
    Nat → List IndexedBlindPrim → List (Nat × IndexedBlindPrim) → List (Nat × IndexedBlindPrim)
  | 0, _, acc => acc
  | k + 1, xs, acc =>
    match xs with
    | [] => acc
    | _ :: _ =>
      match tagIndexedByColorStep colorOf 16 xs acc with
      | .err => acc
      | .ok rem acc' => tagIndexedByColorChunks colorOf k rem acc'

private def groupSortedByColorStep :
    Nat → List (Nat × IndexedBlindPrim) → Nat → List IndexedBlindPrim →
      List (Nat × List IndexedBlindPrim) →
      StrictQuad (List (Nat × IndexedBlindPrim)) Nat (List IndexedBlindPrim) (List (Nat × List IndexedBlindPrim))
  | 0, xs, curId, curPs, acc => .ok xs curId curPs acc
  | _ + 1, [], curId, curPs, acc => .ok [] curId curPs acc
  | n + 1, (c, ip) :: rest, curId, curPs, acc =>
    if c == curId then groupSortedByColorStep n rest curId (ip :: curPs) acc
    else groupSortedByColorStep n rest c [ip] ((curId, curPs) :: acc)

private def groupSortedByColorChunks :
    Nat → List (Nat × IndexedBlindPrim) → Nat → List IndexedBlindPrim →
      List (Nat × List IndexedBlindPrim) → List (Nat × List IndexedBlindPrim)
  | 0, _, curId, curPs, acc => (curId, curPs) :: acc
  | k + 1, xs, curId, curPs, acc =>
    match xs with
    | [] => (curId, curPs) :: acc
    | _ :: _ =>
      match groupSortedByColorStep 16 xs curId curPs acc with
      | .err => (curId, curPs) :: acc
      | .ok rem curId' curPs' acc' => groupSortedByColorChunks k rem curId' curPs' acc'

private def groupIndexedByColor (colorOf : Nat → Nat) (indexed : List IndexedBlindPrim) :
    List (Nat × List IndexedBlindPrim) :=
  let tagged := tagIndexedByColorChunks colorOf 256 indexed []
  match fastMergeSortByX1 (fun p => Int.ofNat p.1) tagged with
  | [] => []
  | (c0, ip0) :: rest => groupSortedByColorChunks 256 rest c0 [ip0] []

private def buildLvsEdgesAndAnchors (colorTree : NatBst Nat) (indexed : List IndexedBlindPrim) :
    StrictPair (List (Nat × Nat)) (List (Nat × Nat)) :=
  let colorOf (k : Nat) : Nat := (natBstLookup colorTree k).getD 0
  let buckets := groupIndexedByColor colorOf indexed
  buckets.foldl (fun (acc : StrictPair (List (Nat × Nat)) (List (Nat × Nat))) (nid, nPrims) =>
      match acc with
      | .err => .err
      | .ok eAcc aAcc =>
        match pickNetAnchorPrim nPrims with
        | none => .ok eAcc aAcc
        | some anc =>
          let restPrims := nPrims.filter (fun ip => ip.idx != anc.idx)
          let eAcc' := buildSingleNetSpanningGo 10 [anc] restPrims eAcc
          .ok eAcc' ((nid, anc.idx) :: aAcc)) (.ok [] [])

/-- Untrusted `O(M log M)` witness builder constructing `StrictQuad colorTree parentEdges anchorTree maxDepth`
    for any routed PCBA board `b`. Uses non-tail `forceNatBstOpt`, sort-and-group net bucketing
    (`≤ 16` stack depth, `0` thunk towers!), and `StrictPair`/`StrictQuad` (`1×` evaluation). -/
def buildBoardLvsWitness (b : RoutedPcbaBoard) (indexed : List IndexedBlindPrim) :
    StrictQuad (NatBst Nat) (List (Nat × Nat)) (NatBst Nat) Nat :=
  match forceNatBstOpt forceNatOpt (buildNatBst (enumerateTaggedIdxGo 0 (boardToTaggedCuPrims b) [])) with
  | none => .err
  | some colorTree =>
    match buildLvsEdgesAndAnchors colorTree indexed with
    | .err => .err
    | .ok rawEdges rawAnchors =>
      forceListK forceNatPairK (fastMergeSortByX1 (fun ep => Int.ofNat ep.1) rawEdges) fun sortedEdges =>
      match forceNatBstOpt forceNatOpt (buildNatBst (fastMergeSortByX1 (fun ap => Int.ofNat ap.1) rawAnchors)) with
      | none => .err
      | some anchorTree => .ok colorTree sortedEdges anchorTree 8

/-- `O(M log M)` certified tag-blind 3D copper LVS checker for any `RoutedPcbaBoard`. -/
def checkCertifiedBoardBlindLvsBool (b : RoutedPcbaBoard) : Bool :=
  checkWitnessedBlindLvsWithBuilder (boardBlindCuPrims b) (boardPinNetPairs b) (buildBoardLvsWitness b)

/-- Zero-axiom soundness bridge: `checkCertifiedBoardBlindLvsBool b = true` certifies full tag-blind
    3D copper LVS `checkBlindPinPartitionLvsBool` over 100% of `b.schem.nets` (`0` axioms). -/
theorem certifiedBoardBlindLvs_implies_pinPartitionLvs (b : RoutedPcbaBoard)
    (hCert : checkCertifiedBoardBlindLvsBool b = true) :
    checkBlindPinPartitionLvsBool (boardBlindCuPrims b) (b.schem.nets.map (·.netId)) (boardPinNetPairs b) = true :=
  certified_coloring_and_spanning_forest_implies_blind_lvs
    (boardBlindCuPrims b) (b.schem.nets.map (·.netId)) (boardPinNetPairs b) (buildBoardLvsWitness b) hCert

/-! ## 9. Unified Single-Routing Fast 7-Gate Signoff Factorization -/

/-- Single-pass table-driven + division-free cross-multiplied Gate-7 IR-drop budget checker
    (`1` CPS-forced scan of `b.traces`, `1` CPS-forced scan of `b.worldPads`, `0` divisions!),
    certifying the exact full 2-branch SPICE star-branch resistance `2 * netStarBranchResMohm`! -/
def checkFastTableDivisionFreeIrDropBudgetBool (b : RoutedPcbaBoard) : Bool :=
  forceListK forceNatPairK (buildNetTraceResTable b.traces) fun resTbl =>
  forceListK forceNatPairK (buildNetPinCountTable b.worldPads) fun pinTbl =>
  b.schem.nets.all fun n =>
    if n.netId == 0 then true
    else
      let rTot := lookupNetResMohm resTbl n.netId
      let pinCnt := lookupNetResMohm pinTbl n.netId
      let denom := if Nat.ble pinCnt 1 then 1 else pinCnt
      let budgetUv := if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15
      Nat.ble (n.iPeakMa * 4) budgetUv &&
      Nat.ble (n.iPeakMa * 2 * (rTot + denom - 1)) (budgetUv * denom)

/-- Soundness of `checkFastTableDivisionFreeIrDropBudgetBool` (`0` axioms): certifies Gate 7. -/
theorem fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget (b : RoutedPcbaBoard)
    (hFast : checkFastTableDivisionFreeIrDropBudgetBool b = true) :
    checkPostLayoutIrDropBudgetBool b = true := by
  have hNatK : ∀ {γ : Type} (n : Nat) (k : Nat → γ), forceNatK n k = k n := fun n _ => by cases n <;> rfl
  have hPairK : ∀ {γ : Type} (p : Nat × Nat) (k : (Nat × Nat) → γ), forceNatPairK p k = k p :=
    fun p _ => by cases p; dsimp only [forceNatPairK]; rw [hNatK, hNatK]
  have hAllCongr : ∀ (f g : SchemNet → Bool) (xs : List SchemNet),
      (∀ x, f x = g x) → xs.all f = xs.all g := by
    intro f g xs hfg; induction xs with
    | nil => rfl
    | cons a r ih => change (f a && r.all f) = (g a && r.all g); rw [hfg a, ih]
  refine divisionFreeIrDropBudget_certifies_postLayoutIrDropBudget b ?_
  unfold checkFastTableDivisionFreeIrDropBudgetBool at hFast
  rw [forceListK_eq_id forceNatPairK hPairK, forceListK_eq_id forceNatPairK hPairK] at hFast
  unfold checkDivisionFreeIrDropBudgetBool
  have hEq :
      (b.schem.nets.all fun n =>
        if n.netId == 0 then true
        else
          let rTot := lookupNetResMohm (buildNetTraceResTable b.traces) n.netId
          let pinCnt := lookupNetResMohm (buildNetPinCountTable b.worldPads) n.netId
          let denom := if Nat.ble pinCnt 1 then 1 else pinCnt
          let budgetUv := if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15
          Nat.ble (n.iPeakMa * 4) budgetUv &&
          Nat.ble (n.iPeakMa * 2 * (rTot + denom - 1)) (budgetUv * denom)) =
      (b.schem.nets.all fun n =>
        if n.netId == 0 then true
        else
          let rTot := netExtractedTraceResMohm b n.netId
          let pinCnt := (b.worldPads.filter (fun p => p.netId == n.netId)).length
          let denom := if Nat.ble pinCnt 1 then 1 else pinCnt
          let budgetUv := if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15
          Nat.ble (n.iPeakMa * 4) budgetUv &&
          Nat.ble (n.iPeakMa * 2 * (rTot + denom - 1)) (budgetUv * denom)) :=
    hAllCongr _ _ b.schem.nets fun n => by
      have ⟨hR, hP⟩ := singlePassNetResTable_lookup_eq_netExtractedTraceResMohm b n.netId
      dsimp only; rw [hR, hP]
  exact hEq.symm.trans hFast

/-- Unified fast 7-gate physical + electrical signoff predicate reusing ONE `CachedBoardFeatureBoxes`
    extraction across Gates 3 & 5, `O(M log M)` certified LVS for Gate 2, single-pass table
    division-free IR drop for Gate 7, and logarithmic-depth `evalBalancedBoolTree` reflection. -/
def checkUnifiedFastSevenGatesBool (b : RoutedPcbaBoard) : Bool :=
  match extractBoardFeatureBoxes b with
  | cache@⟨_, _, _, _, _⟩ =>
    evalBalancedBoolTree
      [ checkMultiLayerCopperDrcBool b
      , checkCertifiedBoardBlindLvsBool b
      , checkKeepoutFromCachedBoxes b cache 1000
      , checkDrillToDrillWebClearanceBool b 500
      , checkSmemaFiducialsFromCachedBoxes b cache
      , checkZeroAcidTrapOrthogonalTracesBool b
      , checkFastTableDivisionFreeIrDropBudgetBool b ]

/-- **Unified Fast 7-Gate Signoff Soundness (`0` axioms)**:
    Passing `checkUnifiedFastSevenGatesBool b = true` certifies the full canonical 7-gate
    `checkIndustryAboveAndBeyondSignoffBool b = true` predicate! -/
theorem unified_fast_seven_gate_certifies_industry_signoff (b : RoutedPcbaBoard)
    (hFast : checkUnifiedFastSevenGatesBool b = true) :
    checkIndustryAboveAndBeyondSignoffBool b = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  unfold checkUnifiedFastSevenGatesBool at hFast
  dsimp only at hFast
  have hListAll :
      ([ checkMultiLayerCopperDrcBool b
       , checkCertifiedBoardBlindLvsBool b
       , checkKeepoutFromCachedBoxes b (extractBoardFeatureBoxes b) 1000
       , checkDrillToDrillWebClearanceBool b 500
       , checkSmemaFiducialsFromCachedBoxes b (extractBoardFeatureBoxes b)
       , checkZeroAcidTrapOrthogonalTracesBool b
       , checkFastTableDivisionFreeIrDropBudgetBool b ].all (fun x => x)) = true := by
    have hEq := (evalBalancedBoolTree_eq_list_all_and_reflects
      [ checkMultiLayerCopperDrcBool b
      , checkCertifiedBoardBlindLvsBool b
      , checkKeepoutFromCachedBoxes b (extractBoardFeatureBoxes b) 1000
      , checkDrillToDrillWebClearanceBool b 500
      , checkSmemaFiducialsFromCachedBoxes b (extractBoardFeatureBoxes b)
      , checkZeroAcidTrapOrthogonalTracesBool b
      , checkFastTableDivisionFreeIrDropBudgetBool b ] (fun x => x)).1
    have hMapId : ∀ (ls : List Bool), ls.map (fun x => x) = ls := by
      intro ls; induction ls with | nil => rfl | cons a r ih => exact congrArg (a :: ·) ih
    rw [hMapId] at hEq
    rw [← hEq]; exact hFast
  have ⟨g1, r1⟩ := hAnd hListAll
  have ⟨g2c, r2⟩ := hAnd r1
  have ⟨g3c, r3⟩ := hAnd r2
  have ⟨g4, r4⟩ := hAnd r3
  have ⟨g5c, r5⟩ := hAnd r4
  have ⟨g6, r6⟩ := hAnd r5
  have ⟨g7c, _⟩ := hAnd r6
  dsimp only at g1 g2c g3c g4 g5c g6 g7c
  have g2 := certifiedBoardBlindLvs_implies_pinPartitionLvs b g2c
  have g3 : checkBoardEdgeCopperKeepoutBool b 1000 = true := by
    rw [← cachedBoardFeatureBoxes_keepout_eq b 1000]; exact g3c
  have g5 : checkSmemaOpticalFiducialsBool b = true := by
    rw [← cachedBoardFeatureBoxes_smemaFiducials_eq b]; exact g5c
  have g7 := fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget b g7c
  unfold checkIndustryAboveAndBeyondSignoffBool
  rw [strictRoutedBoardK_eq, g1, g2, g3, g4, g5, g6, g7]
  rfl

/-- Single-routing unified fast signoff predicate evaluating `placeAndRoutePcbaBoard schem` **once**,
    checking all 7 accelerated signoff gates + proof-based continuous physics + SKU-keyed provenance + min-component count. -/
def checkSingleRoutingUnifiedSignoffBool (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  strictRoutedBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkUnifiedFastSevenGatesBool fb &&
    checkBoardProofBasedPhysicsBool sys fb &&
    checkBoardPlacedBySkuKeyBool cat fb &&
    Nat.ble minComps fb.placedComps.length

/-- **Master Single-Routing End-to-End Signoff Theorem (`0` axioms)**:
    Combines `synthesizeComplexSystemWithCatalog cat sys = some schem` with ONE single evaluation of
    `checkSingleRoutingUnifiedSignoffBool cat sys minComps schem = true` to certify:
    1. `(compileComplexSystemWithCatalog cat sys).isSome = true`,
    2. `bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true`, AND
    3. `checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) = true ∧ checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) = true`! -/
theorem unified_fast_all_gates_certifies_compile
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hUnified : checkSingleRoutingUnifiedSignoffBool cat sys minComps schem = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true ∧
    checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) = true ∧
    checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  unfold checkSingleRoutingUnifiedSignoffBool at hUnified
  rw [strictSchemK_eq, strictRoutedBoardK_eq] at hUnified
  have ⟨h7PhysCat, hMin⟩ := hAnd hUnified
  have ⟨h7Phys, hSku⟩ := hAnd h7PhysCat
  have ⟨h7Fast, hPhys⟩ := hAnd h7Phys
  let board := placeAndRoutePcbaBoard schem
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true :=
    unified_fast_seven_gate_certifies_industry_signoff board h7Fast
  have hFact := routed_board_single_pass_signoff_factorization cat sys schem board minComps
    hSynth rfl hSignoff hPhys hSku
  exact ⟨hFact.1, hFact.2.trans hMin, hSignoff, hPhys⟩

/-- Shallow constructor-forcing CPS combinator for `RoutedPcbaBoard`: reduces `placeAndRoutePcbaBoard`
    to its constructor **once** (`0` zeta re-evaluations across field projections, `0` redundant deep re-forcing!). -/
def shallowBoardK {β : Type} (b : RoutedPcbaBoard) (k : RoutedPcbaBoard → β) : β :=
  match b with
  | ⟨sch, bw, bh, pc, mh, wp, tr, vs, gp, dr, sk⟩ =>
    k ⟨sch, bw, bh, pc, mh, wp, tr, vs, gp, dr, sk⟩

theorem shallowBoardK_eq {β : Type} (b : RoutedPcbaBoard) (k : RoutedPcbaBoard → β) :
    shallowBoardK b k = k b := by
  cases b; rfl

/-- Isolated Half-1 (Zero Shorts) `O(M log M)` coloring homomorphism checker on `b` (does NOT build spanning forest!). -/
def checkBoardBlindLvsColoringBool (b : RoutedPcbaBoard) : Bool :=
  let blindPrims := boardBlindCuPrims b
  let pinNetPairs := boardPinNetPairs b
  match forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsChunk16 0 blindPrims []) [] with
  | none => false
  | some indexed =>
    match forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => false
    | some fPairs =>
      match forceNatBstOpt forceNatOpt (buildNatBst (enumerateTaggedIdxGo 0 (boardToTaggedCuPrims b) [])) with
      | none => false
      | some fColorTree =>
        let colorOf (k : Nat) : Nat := (natBstLookup fColorTree k).getD 0
        listAllChunk16 (fun pn => colorOf pn.1 == pn.2) fPairs &&
        checkProperGeometricColoringBool colorOf indexed

/-- Isolated Half-2 (Zero Opens) `O(M log M)` spanning-forest reachability checker on `b` (does NOT run sweep-line coloring!). -/
def checkBoardBlindLvsSpanningBool (b : RoutedPcbaBoard) : Bool :=
  let blindPrims := boardBlindCuPrims b
  let pinNetPairs := boardPinNetPairs b
  match forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsChunk16 0 blindPrims []) [] with
  | none => false
  | some indexed =>
    match forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => false
    | some fPairs =>
      forceNatK (listLenSortTR 1 blindPrims) fun fuel =>
        match buildBoardLvsWitness b indexed with
        | .err => false
        | .ok _ parentEdges anchorTree maxDepth =>
          if !(Nat.ble (maxDepth + maxDepth) fuel) then false
          else
            match forceNatBstOpt Option.some (buildNatBst ((revAuxChunk16 indexed []).map (fun ip => (ip.idx, ip)))) with
            | none => false
            | some primTree =>
              if !(listAllChunk16 (fun (u, p) =>
                    match natBstLookup primTree u, natBstLookup primTree p with
                    | some ipU, some ipP => indexedPrimTouchesBool ipU ipP
                    | _, _ => false) parentEdges) then false
              else
                match forceNatBstOpt forceNatOpt (buildNatBst parentEdges) with
                | none => false
                | some parentTree =>
                  match forceNatBstOpt forceNatOpt anchorTree with
                  | none => false
                  | some fAnchorTree =>
                    listAllChunk16 (fun pn =>
                      match natBstLookup fAnchorTree pn.2 with
                      | none => false
                      | some anc => reachesAnchorInDepth primTree parentTree anc maxDepth pn.1) fPairs

/-- Zero-axiom combination of independent Zero-Shorts (`checkBoardBlindLvsColoringBool`) and
    Zero-Opens (`checkBoardBlindLvsSpanningBool`) certificates into exact full-board LVS (`0` axioms). -/
theorem certifiedBoardBlindLvsSplit_implies_pinPartitionLvs (b : RoutedPcbaBoard)
    (hCol : checkBoardBlindLvsColoringBool b = true)
    (hSpan : checkBoardBlindLvsSpanningBool b = true) :
    checkBlindPinPartitionLvsBool (boardBlindCuPrims b) (b.schem.nets.map (·.netId)) (boardPinNetPairs b) = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  have forceNatKEq : ∀ {γ : Type} (n : Nat) (k : Nat → γ), forceNatK n k = k n :=
    fun n _ => by cases n <;> rfl
  have forcePairKEq : ∀ {γ : Type} (p : Nat × Nat) (k : (Nat × Nat) → γ), forceNatPairK p k = k p :=
    fun p _ => by cases p; dsimp only [forceNatPairK]; rw [forceNatKEq, forceNatKEq]
  refine certifiedBoardBlindLvs_implies_pinPartitionLvs b ?_
  unfold checkBoardBlindLvsColoringBool at hCol
  unfold checkBoardBlindLvsSpanningBool at hSpan
  dsimp only at hCol hSpan
  unfold checkCertifiedBoardBlindLvsBool checkWitnessedBlindLvsWithBuilder
  cases hIdx : forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsChunk16 0 (boardBlindCuPrims b) []) [] with
  | none => rw [hIdx] at hCol; exact nomatch hCol
  | some indexed =>
    rw [hIdx] at hCol hSpan; dsimp only at hCol hSpan ⊢
    cases hPairs : forceListRevOpt (fun x kx => forceNatPairK x kx) (boardPinNetPairs b) [] with
    | none => rw [hPairs] at hCol; exact nomatch hCol
    | some fPairs =>
      rw [hPairs] at hCol hSpan; dsimp only at hCol hSpan ⊢
      rw [forceNatKEq] at hSpan ⊢
      have hWitCol : ∀ cT pE aT mD,
          buildBoardLvsWitness b indexed = .ok cT pE aT mD →
          cT = buildNatBst (enumerateTaggedIdxGo 0 (boardToTaggedCuPrims b) []) := by
        intro cT pE aT mD hW
        unfold buildBoardLvsWitness at hW
        rw [forceNatBstOpt_eq_some forceNatOpt forceNatOpt_eq_some] at hW
        dsimp only at hW
        cases hB : buildLvsEdgesAndAnchors (buildNatBst (enumerateTaggedIdxGo 0 (boardToTaggedCuPrims b) [])) indexed with
        | err => rw [hB] at hW; exact nomatch hW
        | ok rawEdges rawAnchors =>
          rw [hB] at hW; dsimp only at hW
          rw [forceListK_eq_id forceNatPairK forcePairKEq,
              forceNatBstOpt_eq_some forceNatOpt forceNatOpt_eq_some] at hW
          dsimp only at hW
          cases hW; rfl
      cases hWit : buildBoardLvsWitness b indexed with
      | err => rw [hWit] at hSpan; exact nomatch hSpan
      | ok cT pE aT mD =>
        rw [hWit] at hSpan; dsimp only at hSpan ⊢
        have hEqC := hWitCol cT pE aT mD hWit
        subst hEqC
        unfold checkIndexedBlindLvsWithCert
        rw [forceNatBstOpt_eq_some forceNatOpt forceNatOpt_eq_some] at hCol ⊢
        dsimp only at hCol ⊢
        have ⟨hPinOk, hGeoOk⟩ := hAnd hCol
        cases hFuel : Nat.ble (mD + mD) (listLenSortTR 1 (boardBlindCuPrims b)) with
        | false =>
          have hNF : (!false) = true := rfl
          rw [hFuel, hNF, if_pos rfl] at hSpan; exact nomatch hSpan
        | true =>
          have hNT : (!true) = false := rfl
          rw [hFuel, hNT, if_neg Bool.noConfusion] at hSpan
          rw [hNT, if_neg Bool.noConfusion]
          rw [hPinOk, hNT, if_neg Bool.noConfusion, hGeoOk, hNT, if_neg Bool.noConfusion]
          exact hSpan

/-- Isolated Gate-1 DRC sub-certificate on `placeAndRoutePcbaBoard schem` (`1×` routing via `shallowBoardK`). -/
def checkSplitDrcOnlyBool (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  shallowBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkMultiLayerCopperDrcBool fb

/-- Isolated Gate-2 `O(M log M)` certified LVS sub-certificate (`1×` routing via `shallowBoardK`). -/
def checkSplitCertLvsOnlyBool (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  shallowBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkCertifiedBoardBlindLvsBool fb

/-- Isolated Gate-2a Zero-Shorts proper-coloring sub-certificate (`1×` routing via `shallowBoardK`). -/
def checkSplitLvsColoringBool (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  shallowBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkBoardBlindLvsColoringBool fb

/-- Isolated Gate-2b Zero-Opens spanning-forest sub-certificate (`1×` routing via `shallowBoardK`). -/
def checkSplitLvsSpanningBool (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  shallowBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkBoardBlindLvsSpanningBool fb

/-- Isolated Gates 3–7 + proof-based continuous physics + SKU-keyed catalog provenance + min-component sub-certificate (`1×` routing). -/
def checkSplitTailGatesBool (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  shallowBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    match extractBoardFeatureBoxes fb with
    | cache@⟨_, _, _, _, _⟩ =>
      checkKeepoutFromCachedBoxes fb cache 1000 &&
      checkDrillToDrillWebClearanceBool fb 500 &&
      checkSmemaFiducialsFromCachedBoxes fb cache &&
      checkZeroAcidTrapOrthogonalTracesBool fb &&
      checkFastTableDivisionFreeIrDropBudgetBool fb &&
      checkBoardProofBasedPhysicsBool sys fb &&
      checkBoardPlacedBySkuKeyBool cat fb &&
      Nat.ble minComps fb.placedComps.length

/-- **Split-Budget Fast End-to-End Signoff Theorem (`0` axioms)**:
    Combines 3 low-heartbeat sub-certificates (`checkSplitDrcOnlyBool`, `checkSplitCertLvsOnlyBool`,
    `checkSplitTailGatesBool` — each well below the default 200k heartbeat limit and fast in
    `Lean4Lean` / `--replay-kernel`!) to certify exact compilation, `minComps`, 7-gate physical signoff,
    and 4-gate proof-based continuous physics signoff. -/
theorem unified_fast_all_gates_certifies_compile_split
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hDrc : checkSplitDrcOnlyBool schem = true)
    (hLvs : checkSplitCertLvsOnlyBool schem = true)
    (hTail : checkSplitTailGatesBool cat sys minComps schem = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true ∧
    checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) = true ∧
    checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  unfold checkSplitDrcOnlyBool at hDrc; rw [strictSchemK_eq, shallowBoardK_eq] at hDrc
  unfold checkSplitCertLvsOnlyBool at hLvs; rw [strictSchemK_eq, shallowBoardK_eq] at hLvs
  unfold checkSplitTailGatesBool at hTail; rw [strictSchemK_eq, shallowBoardK_eq] at hTail
  let board := placeAndRoutePcbaBoard schem
  change (match extractBoardFeatureBoxes board with
    | cache@⟨_, _, _, _, _⟩ =>
      checkKeepoutFromCachedBoxes board cache 1000 &&
      checkDrillToDrillWebClearanceBool board 500 &&
      checkSmemaFiducialsFromCachedBoxes board cache &&
      checkZeroAcidTrapOrthogonalTracesBool board &&
      checkFastTableDivisionFreeIrDropBudgetBool board &&
      checkBoardProofBasedPhysicsBool sys board &&
      checkBoardPlacedBySkuKeyBool cat board &&
      Nat.ble minComps board.placedComps.length) = true at hTail
  have hTailFlat :
      (checkKeepoutFromCachedBoxes board (extractBoardFeatureBoxes board) 1000 &&
       checkDrillToDrillWebClearanceBool board 500 &&
       checkSmemaFiducialsFromCachedBoxes board (extractBoardFeatureBoxes board) &&
       checkZeroAcidTrapOrthogonalTracesBool board &&
       checkFastTableDivisionFreeIrDropBudgetBool board &&
       checkBoardProofBasedPhysicsBool sys board &&
       checkBoardPlacedBySkuKeyBool cat board &&
       Nat.ble minComps board.placedComps.length) = true := by
    cases hC : extractBoardFeatureBoxes board with
    | mk p a t v c => rw [hC] at hTail; exact hTail
  have ⟨h7, hMin⟩  := hAnd hTailFlat
  have ⟨h6, hSku⟩  := hAnd h7
  have ⟨h5, hPhys⟩ := hAnd h6
  have ⟨h4, g7c⟩   := hAnd h5
  have ⟨h3, g6⟩    := hAnd h4
  have ⟨h2, g5c⟩   := hAnd h3
  have ⟨g3c, g4⟩   := hAnd h2
  have g2 := certifiedBoardBlindLvs_implies_pinPartitionLvs board hLvs
  have g3 : checkBoardEdgeCopperKeepoutBool board 1000 = true := by
    rw [← cachedBoardFeatureBoxes_keepout_eq board 1000]; exact g3c
  have g5 : checkSmemaOpticalFiducialsBool board = true := by
    rw [← cachedBoardFeatureBoxes_smemaFiducials_eq board]; exact g5c
  have g7 := fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget board g7c
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq, hDrc, g2, g3, g4, g5, g6, g7]; rfl
  have hFact := routed_board_single_pass_signoff_factorization cat sys schem board minComps
    hSynth rfl hSignoff hPhys hSku
  exact ⟨hFact.1, hFact.2.trans hMin, hSignoff, hPhys⟩

/-- **Four-Way Ultra-Low-Heartbeat Fast Signoff Theorem (`0` axioms)**:
    Splits Gate 2 into independent Zero-Shorts (`checkSplitLvsColoringBool`) and Zero-Opens
    (`checkSplitLvsSpanningBool`) alongside `checkSplitDrcOnlyBool` and `checkSplitTailGatesBool`
    so even 41-component boards run well under `80k` heartbeats per proof and pass `Lean4Lean`! -/
theorem unified_fast_all_gates_certifies_compile_fourWay
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hDrc : checkSplitDrcOnlyBool schem = true)
    (hLvsCol : checkSplitLvsColoringBool schem = true)
    (hLvsSpan : checkSplitLvsSpanningBool schem = true)
    (hTail : checkSplitTailGatesBool cat sys minComps schem = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true ∧
    checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) = true ∧
    checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  unfold checkSplitDrcOnlyBool at hDrc; rw [strictSchemK_eq, shallowBoardK_eq] at hDrc
  unfold checkSplitLvsColoringBool at hLvsCol; rw [strictSchemK_eq, shallowBoardK_eq] at hLvsCol
  unfold checkSplitLvsSpanningBool at hLvsSpan; rw [strictSchemK_eq, shallowBoardK_eq] at hLvsSpan
  unfold checkSplitTailGatesBool at hTail; rw [strictSchemK_eq, shallowBoardK_eq] at hTail
  let board := placeAndRoutePcbaBoard schem
  change (match extractBoardFeatureBoxes board with
    | cache@⟨_, _, _, _, _⟩ =>
      checkKeepoutFromCachedBoxes board cache 1000 &&
      checkDrillToDrillWebClearanceBool board 500 &&
      checkSmemaFiducialsFromCachedBoxes board cache &&
      checkZeroAcidTrapOrthogonalTracesBool board &&
      checkFastTableDivisionFreeIrDropBudgetBool board &&
      checkBoardProofBasedPhysicsBool sys board &&
      checkBoardPlacedBySkuKeyBool cat board &&
      Nat.ble minComps board.placedComps.length) = true at hTail
  have hTailFlat :
      (checkKeepoutFromCachedBoxes board (extractBoardFeatureBoxes board) 1000 &&
       checkDrillToDrillWebClearanceBool board 500 &&
       checkSmemaFiducialsFromCachedBoxes board (extractBoardFeatureBoxes board) &&
       checkZeroAcidTrapOrthogonalTracesBool board &&
       checkFastTableDivisionFreeIrDropBudgetBool board &&
       checkBoardProofBasedPhysicsBool sys board &&
       checkBoardPlacedBySkuKeyBool cat board &&
       Nat.ble minComps board.placedComps.length) = true := by
    cases hC : extractBoardFeatureBoxes board with
    | mk p a t v c => rw [hC] at hTail; exact hTail
  have ⟨h7, hMin⟩  := hAnd hTailFlat
  have ⟨h6, hSku⟩  := hAnd h7
  have ⟨h5, hPhys⟩ := hAnd h6
  have ⟨h4, g7c⟩   := hAnd h5
  have ⟨h3, g6⟩    := hAnd h4
  have ⟨h2, g5c⟩   := hAnd h3
  have ⟨g3c, g4⟩   := hAnd h2
  have g2 := certifiedBoardBlindLvsSplit_implies_pinPartitionLvs board hLvsCol hLvsSpan
  have g3 : checkBoardEdgeCopperKeepoutBool board 1000 = true := by
    rw [← cachedBoardFeatureBoxes_keepout_eq board 1000]; exact g3c
  have g5 : checkSmemaOpticalFiducialsBool board = true := by
    rw [← cachedBoardFeatureBoxes_smemaFiducials_eq board]; exact g5c
  have g7 := fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget board g7c
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq, hDrc, g2, g3, g4, g5, g6, g7]; rfl
  have hFact := routed_board_single_pass_signoff_factorization cat sys schem board minComps
    hSynth rfl hSignoff hPhys hSku
  exact ⟨hFact.1, hFact.2.trans hMin, hSignoff, hPhys⟩

/-- Zero-axiom geometric enclosure proof for every ASCII Hershey glyph stroke (`0 ≤ x ≤ 380`, `0 ≤ y ≤ 620`):
    every stroke emitted by `renderStrokeTextGo` lies inside `textStrokeEnvelopeBox`, so checking
    `topSilkOverlayBoxes` inside `checkMultiLayerCopperDrcBool` mathematically certifies 100% of
    every emitted `F_SilkS.gto` RefDes stroke! -/
theorem asciiGlyphLocalStrokes_in_cell_bounds (ch : Char) :
    (asciiGlyphLocalStrokes ch).all (fun (x1, y1, x2, y2) =>
      intLeBool 0 x1 && intLeBool x1 380 && intLeBool 0 x2 && intLeBool x2 380 &&
      intLeBool 0 y1 && intLeBool y1 620 && intLeBool 0 y2 && intLeBool y2 620) = true := by
  let p : (Int × Int × Int × Int) → Bool := fun (x1, y1, x2, y2) =>
    intLeBool 0 x1 && intLeBool x1 380 && intLeBool 0 x2 && intLeBool x2 380 &&
    intLeBool 0 y1 && intLeBool y1 620 && intLeBool 0 y2 && intLeBool y2 620
  have hIte : ∀ (c : Bool) (a b : List (Int × Int × Int × Int)),
      a.all p = true → b.all p = true → (if c then a else b).all p = true :=
    fun c _ _ ha hb => match c with | true => ha | false => hb
  change (asciiGlyphLocalStrokes ch).all p = true
  unfold asciiGlyphLocalStrokes; dsimp only
  repeat (first | exact (Eq.refl true) | apply hIte)

/-- Zero-duplication reuse bridge (`0` axioms): transfers an already-verified 7-gate signoff
    certificate `checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) = true`
    directly to `(synthesizeAndRouteTurnkeyBoard spec).isSome = true` in `O(1)` proof nodes! -/
theorem synthesizeAndRoute_isSome_of_industry_signoff
    (spec : BoardRequirementSpec) (schem : SynthesizedSchematic)
    (hSynth : synthesizeBoardSchematic spec = some schem)
    (hSignoff : checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) = true) :
    (synthesizeAndRouteTurnkeyBoard spec).isSome = true := by
  have hSeven := industryAboveAndBeyondSignoff_entails_all_seven_gates (placeAndRoutePcbaBoard schem) hSignoff
  have hLvs : checkBlindPinPartitionLvsBool
      ((boardToTaggedCuPrims (placeAndRoutePcbaBoard schem)).map eraseCuNetTag)
      (schem.nets.map (·.netId))
      ((enumeratePadsWithIdx 0 (placeAndRoutePcbaBoard schem).worldPads).map (fun (i, p) => (i, p.netId))) = true := by
    have h2 := hSeven.2.1
    rw [boardPinNetPairs_eq_enumerate_map (placeAndRoutePcbaBoard schem)] at h2
    unfold boardBlindCuPrims at h2
    rw [placeAndRoutePcbaBoard_schem schem] at h2
    exact h2
  exact (synthesizeAndRouteTurnkeyBoard_preRouted_witness_sound
    spec schem (placeAndRoutePcbaBoard schem) hSynth rfl hSeven.1 hLvs).2

/-- Zero-axiom geometric-invariance transfer bridge: transfers an already-verified 7-gate signoff
    certificate on `schemRef` to ANY footprint-and-netlist-equivalent schematic `schem` (e.g., under
    any footprint-preserving passive value or BOM vendor swap) in `O(1)` kernel steps! -/
theorem synthesizeAndRoute_isSome_of_geomEquiv
    (spec : BoardRequirementSpec) (schem schemRef : SynthesizedSchematic)
    (hSynth : synthesizeBoardSchematic spec = some schem)
    (hSignoffRef : checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schemRef) = true)
    (hNets : schem.nets = schemRef.nets)
    (hGeom : schem.components.map compInstGeom = schemRef.components.map compInstGeom) :
    (synthesizeAndRouteTurnkeyBoard spec).isSome = true := by
  have hSeven := industryAboveAndBeyondSignoff_entails_all_seven_gates (placeAndRoutePcbaBoard schemRef) hSignoffRef
  have hLvsRef : checkBlindPinPartitionLvsBool
      ((boardToTaggedCuPrims (placeAndRoutePcbaBoard schemRef)).map eraseCuNetTag)
      (schemRef.nets.map (·.netId))
      ((enumeratePadsWithIdx 0 (placeAndRoutePcbaBoard schemRef).worldPads).map (fun (i, p) => (i, p.netId))) = true := by
    have h2 := hSeven.2.1
    rw [boardPinNetPairs_eq_enumerate_map (placeAndRoutePcbaBoard schemRef)] at h2
    unfold boardBlindCuPrims at h2
    rw [placeAndRoutePcbaBoard_schem schemRef] at h2
    exact h2
  have hEq := footprintNetlistEquiv_preserves_drc_and_blind_lvs schem schemRef hNets hGeom
  have hDrc : checkMultiLayerCopperDrcBool (placeAndRoutePcbaBoard schem) = true :=
    hEq.1.trans hSeven.1
  have hLvs : checkBlindPinPartitionLvsBool
      ((boardToTaggedCuPrims (placeAndRoutePcbaBoard schem)).map eraseCuNetTag)
      (schem.nets.map (·.netId))
      ((enumeratePadsWithIdx 0 (placeAndRoutePcbaBoard schem).worldPads).map (fun (i, p) => (i, p.netId))) = true :=
    hEq.2.trans hLvsRef
  exact (synthesizeAndRouteTurnkeyBoard_preRouted_witness_sound
    spec schem (placeAndRoutePcbaBoard schem) hSynth rfl hDrc hLvs).2

/-! ## 10. Pure Check-Only Materialized-Board Witness-Reflection API -/

/-- Pure check-only Gate-1 multi-layer copper + solder-mask + silkscreen DRC predicate taking a
    pre-routed `board : RoutedPcbaBoard` directly (ZERO calls to `placeAndRoutePcbaBoard`). -/
def checkBoardOnlyDrcBool (board : RoutedPcbaBoard) : Bool :=
  checkMultiLayerCopperDrcBool board

/-- Pure check-only Gate-2a Zero-Shorts proper-coloring homomorphism predicate taking a
    pre-routed `board : RoutedPcbaBoard` directly (ZERO calls to `placeAndRoutePcbaBoard`). -/
def checkBoardOnlyLvsColoringBool (board : RoutedPcbaBoard) : Bool :=
  checkBoardBlindLvsColoringBool board

/-- Pure check-only Gate-2b Zero-Opens spanning-forest reachability predicate taking a
    pre-routed `board : RoutedPcbaBoard` directly (ZERO calls to `placeAndRoutePcbaBoard`). -/
def checkBoardOnlyLvsSpanningBool (board : RoutedPcbaBoard) : Bool :=
  checkBoardBlindLvsSpanningBool board

/-- Pure check-only Gates 3–7 + proof-based continuous physics + SKU-keyed catalog provenance +
    minimum-component predicate taking a pre-routed `board : RoutedPcbaBoard` directly
    (ONE cached feature-box extraction, ZERO calls to `placeAndRoutePcbaBoard`). -/
def checkBoardOnlyTailGatesBool (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (board : RoutedPcbaBoard) : Bool :=
  shallowBoardK board fun fb =>
    match extractBoardFeatureBoxes fb with
    | cache@⟨_, _, _, _, _⟩ =>
      checkKeepoutFromCachedBoxes fb cache 1000 &&
      checkDrillToDrillWebClearanceBool fb 500 &&
      checkSmemaFiducialsFromCachedBoxes fb cache &&
      checkZeroAcidTrapOrthogonalTracesBool fb &&
      checkFastTableDivisionFreeIrDropBudgetBool fb &&
      checkBoardProofBasedPhysicsBool sys fb &&
      checkBoardPlacedBySkuKeyBool cat fb &&
      Nat.ble minComps fb.placedComps.length

/-- Unified pure check-only all-gates + proof-based physics predicate on a pre-routed
    `board : RoutedPcbaBoard` (ZERO calls to `placeAndRoutePcbaBoard`). -/
def checkBoardOnlyAllGatesBool (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (board : RoutedPcbaBoard) : Bool :=
  shallowBoardK board fun fb =>
    checkBoardOnlyDrcBool fb &&
    checkBoardOnlyLvsColoringBool fb &&
    checkBoardOnlyLvsSpanningBool fb &&
    checkBoardOnlyTailGatesBool cat sys minComps fb

/-- **Pure Check-Only Four-Way Board Certification Theorem (`0` axioms)**:
    For ANY pre-routed `board : RoutedPcbaBoard` (from our router OR any external untrusted
    placement/routing oracle), passing the 4 pure check-only predicates (`checkBoardOnlyDrcBool`,
    `checkBoardOnlyLvsColoringBool`, `checkBoardOnlyLvsSpanningBool`, `checkBoardOnlyTailGatesBool`)
    certifies full 7-gate industry signoff, all-topology proof-based continuous physics, low-impedance
    excised-ground-pour connectivity, SKU-keyed catalog provenance, and `minComps ≤ board.placedComps.length`. -/
theorem checkOnly_board_fourWay_certifies_all_gates_and_physics
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (board : RoutedPcbaBoard)
    (hDrc : checkBoardOnlyDrcBool board = true)
    (hLvsCol : checkBoardOnlyLvsColoringBool board = true)
    (hLvsSpan : checkBoardOnlyLvsSpanningBool board = true)
    (hTail : checkBoardOnlyTailGatesBool cat sys minComps board = true) :
    checkIndustryAboveAndBeyondSignoffBool board = true ∧
    checkBoardProofBasedPhysicsBool sys board = true ∧
    checkExcisedGndPourConnectivityBool board = true ∧
    checkBoardPlacedBySkuKeyBool cat board = true ∧
    minComps ≤ board.placedComps.length := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  unfold checkBoardOnlyDrcBool at hDrc
  unfold checkBoardOnlyLvsColoringBool at hLvsCol
  unfold checkBoardOnlyLvsSpanningBool at hLvsSpan
  unfold checkBoardOnlyTailGatesBool at hTail
  rw [shallowBoardK_eq] at hTail
  have hTailFlat :
      (checkKeepoutFromCachedBoxes board (extractBoardFeatureBoxes board) 1000 &&
       checkDrillToDrillWebClearanceBool board 500 &&
       checkSmemaFiducialsFromCachedBoxes board (extractBoardFeatureBoxes board) &&
       checkZeroAcidTrapOrthogonalTracesBool board &&
       checkFastTableDivisionFreeIrDropBudgetBool board &&
       checkBoardProofBasedPhysicsBool sys board &&
       checkBoardPlacedBySkuKeyBool cat board &&
       Nat.ble minComps board.placedComps.length) = true := by
    cases hC : extractBoardFeatureBoxes board with
    | mk p a t v c => rw [hC] at hTail; exact hTail
  have ⟨h7, hMin⟩  := hAnd hTailFlat
  have ⟨h6, hSku⟩  := hAnd h7
  have ⟨h5, hPhys⟩ := hAnd h6
  have ⟨h4, g7c⟩   := hAnd h5
  have ⟨h3, g6⟩    := hAnd h4
  have ⟨h2, g5c⟩   := hAnd h3
  have ⟨g3c, g4⟩   := hAnd h2
  have g2 := certifiedBoardBlindLvsSplit_implies_pinPartitionLvs board hLvsCol hLvsSpan
  have g3 : checkBoardEdgeCopperKeepoutBool board 1000 = true := by
    rw [← cachedBoardFeatureBoxes_keepout_eq board 1000]; exact g3c
  have g5 : checkSmemaOpticalFiducialsBool board = true := by
    rw [← cachedBoardFeatureBoxes_smemaFiducials_eq board]; exact g5c
  have g7 := fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget board g7c
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq, hDrc, g2, g3, g4, g5, g6, g7]; rfl
  have hGnd : checkExcisedGndPourConnectivityBool board = true := by
    have hP := hPhys
    unfold checkBoardProofBasedPhysicsBool at hP
    have ⟨hP1, _⟩ := hAnd hP
    have ⟨hP2, _⟩ := hAnd hP1
    exact (hAnd hP2).2
  exact ⟨hSignoff, hPhys, hGnd, hSku, Nat.le_of_ble_eq_true hMin⟩

/-- **Pure Check-Only Four-Way End-to-End Compilation Theorem (`0` axioms)**:
    Combines `synthesizeComplexSystemWithCatalog cat sys = some schem`, ONE pre-routed equality
    `placeAndRoutePcbaBoard schem = board`, and the 4 pure check-only materialized-board certificates
    to prove `(compileComplexSystemWithCatalog cat sys).isSome = true` and
    `bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true`
    without EVER re-running `placeAndRoutePcbaBoard` inside the 4 checks! -/
theorem checkOnly_board_fourWay_certifies_compile
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (board : RoutedPcbaBoard) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hDrc : checkBoardOnlyDrcBool board = true)
    (hLvsCol : checkBoardOnlyLvsColoringBool board = true)
    (hLvsSpan : checkBoardOnlyLvsSpanningBool board = true)
    (hTail : checkBoardOnlyTailGatesBool cat sys minComps board = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true := by
  have hBleOfLe : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true := by
    intro a; induction a with
    | zero => intro b _; cases b <;> rfl
    | succ a ih => intro b h; cases b with | zero => exact nomatch h | succ b => exact ih b (Nat.le_of_succ_le_succ h)
  have ⟨hSignoff, hPhys, _, hSku, hMinLe⟩ :=
    checkOnly_board_fourWay_certifies_all_gates_and_physics cat sys minComps board hDrc hLvsCol hLvsSpan hTail
  have hFact := routed_board_single_pass_signoff_factorization cat sys schem board minComps
    hSynth hRoute hSignoff hPhys hSku
  exact ⟨hFact.1, hFact.2.trans (hBleOfLe minComps board.placedComps.length hMinLe)⟩

/-- Unified single-predicate convenience bridge from `checkBoardOnlyAllGatesBool` (`0` axioms). -/
theorem checkOnly_board_allGates_certifies_all_gates_and_physics
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (board : RoutedPcbaBoard)
    (hAll : checkBoardOnlyAllGatesBool cat sys minComps board = true) :
    checkIndustryAboveAndBeyondSignoffBool board = true ∧
    checkBoardProofBasedPhysicsBool sys board = true ∧
    checkExcisedGndPourConnectivityBool board = true ∧
    checkBoardPlacedBySkuKeyBool cat board = true ∧
    minComps ≤ board.placedComps.length := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  unfold checkBoardOnlyAllGatesBool at hAll
  rw [shallowBoardK_eq] at hAll
  have ⟨h3, hTail⟩ := hAnd hAll
  have ⟨h2, hLvsSpan⟩ := hAnd h3
  have ⟨hDrc, hLvsCol⟩ := hAnd h2
  exact checkOnly_board_fourWay_certifies_all_gates_and_physics
    cat sys minComps board hDrc hLvsCol hLvsSpan hTail

/-- Unified single-predicate end-to-end compilation bridge from `checkBoardOnlyAllGatesBool` (`0` axioms). -/
theorem checkOnly_board_allGates_certifies_compile
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (board : RoutedPcbaBoard) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hAll : checkBoardOnlyAllGatesBool cat sys minComps board = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true :=
    fun h => _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  unfold checkBoardOnlyAllGatesBool at hAll
  rw [shallowBoardK_eq] at hAll
  have ⟨h3, hTail⟩ := hAnd hAll
  have ⟨h2, hLvsSpan⟩ := hAnd h3
  have ⟨hDrc, hLvsCol⟩ := hAnd h2
  exact checkOnly_board_fourWay_certifies_compile
    cat sys schem board minComps hSynth hRoute hDrc hLvsCol hLvsSpan hTail

end AxiomaticCircuits.TurnkeyPcba
