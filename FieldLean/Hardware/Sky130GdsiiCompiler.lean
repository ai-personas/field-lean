import FieldLean.Hardware.TracedMonoidalRtlRouter
import FieldLean.Hardware.GdsiiGerberVerilogCodecs

set_option autoImplicit false

/-!
# FieldLean.VerifiedFoundryGdsCompiler — End-to-End Net-Tagged Left-Edge Channel Router & 2-Layer M1/M2/Via GDSII v6.0 Layout Compiler

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`)
end-to-end verified silicon layout compiler bridging net-tagged channel netlists to multi-layer
LVS-verified `M1`/`M2`/`Via` physical geometry and binary GDSII v6.0 byte streams:

1. **Net-Tagged Left-Edge Channel Router & Clique-Density Optimality**:
   - `TaggedInterval`, `assignTaggedLeftEdgeTracks`: net-preserving Left-Edge track allocator
     commuting functorially with `M188.rtl_assignLeftEdgeTracks` (`assignTaggedLeftEdgeTracks_map_toPair`).
   - `assignTaggedLeftEdgeTracks_sound_and_optimal`: inherits Hashimoto–Stevens critical-column
     clique-density optimality and pairwise `dMin`-disjointness while preserving exact net tags
     and multiset counts (`countTaggedPredTracks_assignLeftEdge`).

2. **2-Layer Manhattan `M1`/`M2`/`Via` GDSII v6.0 Layout Synthesizer & Multi-Layer LVS Proof**:
   - `ChannelGridSpec`, `ValidChannelGrid`, `ValidTaggedChannelNetlist`, `SynthesizedGdsLayout`.
   - `compileTaggedNetlistToGds`: synthesizes 2-layer Manhattan `M1` vertical pin stubs, `M2`
     horizontal trunks, inter-layer `PlacedVia` contacts, and a `GdsLibrarySpec` layout.
   - `compileTaggedNetlistToGds_lvsClean_and_gdsii_roundtrip`: proves `lvsMultiLayerClean = true`,
     `extractAllShortEdges = []` (zero same-layer polygon shorts), `extractViaShortEdges = []`
     (zero via-induced cross-net shorts), 100% inter-layer same-net via reachability, GDSII 1-byte
     datatype bound (`r.datatype < 256`), and whole-stream binary round-trip
     `parseGdsiiBytes (compileLayoutToGdsiiBytes out.gdsLib) = some out.gdsLib`.
-/

namespace AxiomaticCircuits
namespace VerifiedFoundry

/-! ## Part 1: Elementary Zero-Axiom `Nat` & `Bool` Arithmetic Helpers -/

private def vfgNatSuccAdd (x : Nat) : (y : Nat) → (x + 1) + y = (x + y) + 1
  | 0 => rfl
  | y + 1 => congrArg Nat.succ (vfgNatSuccAdd x y)

private def vfgNatAddRComm (u b : Nat) : (a : Nat) → (u + b) + a = (u + a) + b
  | 0 => rfl
  | a + 1 => Eq.trans (congrArg Nat.succ (vfgNatAddRComm u b a)) (Eq.symm (vfgNatSuccAdd (u + a) b))

private def vfgNatSuccMul (a : Nat) : (s : Nat) → (a + 1) * s = a * s + s
  | 0 => rfl
  | s + 1 =>
      Eq.trans
        (congrArg (fun z => (z + a) + 1) (vfgNatSuccMul a s))
        (congrArg Nat.succ (vfgNatAddRComm (a * s) s a))

private def vfgNatSuccSubSucc (n : Nat) : (m : Nat) → (n + 1) - (m + 1) = n - m
  | 0 => rfl
  | m + 1 => congrArg Nat.pred (vfgNatSuccSubSucc n m)

private def vfgNatSubAddCancel : ∀ {n m : Nat}, m ≤ n → n - m + m = n
  | _, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | n + 1, m + 1, h =>
      Eq.trans
        (congrArg (fun z => (z + m) + 1) (vfgNatSuccSubSucc n m))
        (congrArg Nat.succ (vfgNatSubAddCancel (Nat.le_of_succ_le_succ h)))

private def vfgListLengthMap {α β : Type} (f : α → β) :
    (xs : List α) → (xs.map f).length = xs.length
  | [] => rfl
  | _ :: tl => congrArg Nat.succ (vfgListLengthMap f tl)

private theorem vfg_nat_beq_pack (a b : Nat) :
    ((a == a) = true ∧ (a != a) = false) ∧
    (((a == b) = true → a = b) ∧ (a ≠ b → (a == b) = false)) := by
  have haa : (a == a) = true := decide_eq_true rfl
  have hbaa : (a != a) = false := by
    show (!(a == a)) = false
    rw [haa]
    rfl
  exact ⟨⟨haa, hbaa⟩,
    ⟨fun h => of_decide_eq_true (by exact h),
     fun hne =>
       match hq : (a == b) with
       | false => rfl
       | true => False.elim (hne (of_decide_eq_true (by exact hq)))⟩⟩

local macro "vfg_nat_beq_refl" : term => `(fun (n : Nat) => (vfg_nat_beq_pack n 0).1.1)
local macro "vfg_nat_bne_false_refl" : term => `(fun (n : Nat) => (vfg_nat_beq_pack n 0).1.2)
local macro "vfg_nat_eq_of_beq" : term => `(fun {a b : Nat} (h : (a == b) = true) => (vfg_nat_beq_pack a b).2.1 h)
local macro "vfg_nat_beq_false_of_ne" : term => `(fun {a b : Nat} (h : a ≠ b) => (vfg_nat_beq_pack a b).2.2 h)


private theorem vfg_bool_and_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl


private theorem vfg_pitch_sep_of_lt {c1 c2 pitch w : Nat}
    (hc : c1 < c2) (hw : w < pitch) : c1 * pitch + w < c2 * pitch := by
  have h1 : (c1 * pitch + w) + 1 ≤ c1 * pitch + pitch := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hw (c1 * pitch)
  have h2 : c1 * pitch + pitch = (c1 + 1) * pitch :=
    Eq.symm (vfgNatSuccMul c1 pitch)
  have h3 : (c1 + 1) * pitch ≤ c2 * pitch :=
    Nat.mul_le_mul_right pitch hc
  exact Nat.le_trans (h2 ▸ h1) h3

private theorem vfg_track_sep_of_lt {t1 t2 yBase pitch w : Nat}
    (ht : t1 < t2) (hw : w < pitch) :
    (yBase + (t1 + 1) * pitch) + w < yBase + (t2 + 1) * pitch := by
  have hsep : (t1 + 1) * pitch + w < (t2 + 1) * pitch :=
    vfg_pitch_sep_of_lt (Nat.succ_lt_succ ht) hw
  change ((yBase + (t1 + 1) * pitch) + w) + 1 ≤ yBase + (t2 + 1) * pitch
  rw [Nat.add_assoc yBase ((t1 + 1) * pitch) w,
      Nat.add_assoc yBase ((t1 + 1) * pitch + w) 1]
  exact Nat.add_le_add_left hsep yBase

/-! ## Part 2: Net-Tagged Left-Edge Channel Router & Clique-Density Optimality -/

/-- Horizontal wire interval `[xLo, xHi]` tagged with its electrical net identifier `netId`. -/
structure TaggedInterval where
  netId : Nat
  xLo   : Nat
  xHi   : Nat
deriving Repr, DecidableEq

/-- Project a `TaggedInterval` to its untagged `[xLo, xHi]` coordinate span. -/
def TaggedInterval.toPair (iv : TaggedInterval) : Nat × Nat :=
  (iv.xLo, iv.xHi)

private theorem vfg_placedRect_beq_refl (r : PlacedRect) : (r == r) = true := by
  change decide (r = r) = true
  exact decide_eq_true rfl

/-- Check whether `iv` is `dMin`-separated from every interval already placed on `tr`. -/
def taggedFitsTrack (dMin : Nat) (iv : TaggedInterval) : List TaggedInterval → Bool
  | [] => true
  | hd :: tl => rtl_intervalDisjointB dMin iv.toPair hd.toPair && taggedFitsTrack dMin iv tl

/-- Greedy Left-Edge track insertion preserving `TaggedInterval` net IDs. -/
def insertTaggedIntoTracks (dMin : Nat) (iv : TaggedInterval) :
    List (List TaggedInterval) → List (List TaggedInterval)
  | [] => [[iv]]
  | tr :: rest =>
    if taggedFitsTrack dMin iv tr then (iv :: tr) :: rest
    else tr :: insertTaggedIntoTracks dMin iv rest

/-- Insertion into left-endpoint-sorted `TaggedInterval` list. -/
def insertTaggedSortedByLeft (iv : TaggedInterval) : List TaggedInterval → List TaggedInterval
  | [] => [iv]
  | x :: xs => if iv.xLo ≤ x.xLo then iv :: x :: xs else x :: insertTaggedSortedByLeft iv xs

/-- Canonical ascending-left-endpoint insertion sort on `List TaggedInterval`. -/
def sortTaggedByLeft : List TaggedInterval → List TaggedInterval
  | [] => []
  | iv :: rest => insertTaggedSortedByLeft iv (sortTaggedByLeft rest)

/-- Left-to-right greedy Left-Edge accumulator over sorted `TaggedInterval`s. -/
def assignTaggedSortedTracksAcc (dMin : Nat) :
    List (List TaggedInterval) → List TaggedInterval → List (List TaggedInterval)
  | acc, [] => acc
  | acc, iv :: rest => assignTaggedSortedTracksAcc dMin (insertTaggedIntoTracks dMin iv acc) rest

/-- Net-preserving greedy Left-Edge channel track allocator. -/
def assignTaggedLeftEdgeTracks (dMin : Nat) (ivs : List TaggedInterval) :
    List (List TaggedInterval) :=
  assignTaggedSortedTracksAcc dMin [] (sortTaggedByLeft ivs)

private theorem taggedFitsTrack_toPair (dMin : Nat) (iv : TaggedInterval) :
    ∀ (tr : List TaggedInterval),
      taggedFitsTrack dMin iv tr = rtl_fitsTrack dMin iv.toPair (tr.map TaggedInterval.toPair)
  | [] => rfl
  | _ :: tl => by
    dsimp only [List.map, taggedFitsTrack, rtl_fitsTrack]
    rw [taggedFitsTrack_toPair dMin iv tl]

private theorem insertTaggedIntoTracks_toPair (dMin : Nat) (iv : TaggedInterval) :
    ∀ (tracks : List (List TaggedInterval)),
      (insertTaggedIntoTracks dMin iv tracks).map (List.map TaggedInterval.toPair) =
        rtl_insertIntoTracks dMin iv.toPair (tracks.map (List.map TaggedInterval.toPair))
  | [] => rfl
  | tr :: rest => by
    dsimp only [List.map, insertTaggedIntoTracks, rtl_insertIntoTracks]
    rw [taggedFitsTrack_toPair dMin iv tr]
    cases rtl_fitsTrack dMin iv.toPair (tr.map TaggedInterval.toPair) with
    | true => rfl
    | false =>
      dsimp only [List.map]
      rw [insertTaggedIntoTracks_toPair dMin iv rest]; rfl

private theorem insertTaggedSortedByLeft_toPair (iv : TaggedInterval) :
    ∀ (xs : List TaggedInterval),
      (insertTaggedSortedByLeft iv xs).map TaggedInterval.toPair =
        rtl_insertSortedByLeft iv.toPair (xs.map TaggedInterval.toPair)
  | [] => rfl
  | x :: xs => by
    dsimp only [List.map, insertTaggedSortedByLeft, rtl_insertSortedByLeft]
    by_cases h : iv.xLo ≤ x.xLo
    · have h' : iv.toPair.1 ≤ x.toPair.1 := h
      rw [if_pos h, if_pos h']
      rfl
    · have h' : ¬ (iv.toPair.1 ≤ x.toPair.1) := h
      rw [if_neg h, if_neg h']
      dsimp only [List.map]
      rw [insertTaggedSortedByLeft_toPair iv xs]

private theorem sortTaggedByLeft_toPair :
    ∀ (ivs : List TaggedInterval),
      (sortTaggedByLeft ivs).map TaggedInterval.toPair =
        rtl_sortIntervalsByLeft (ivs.map TaggedInterval.toPair)
  | [] => rfl
  | iv :: rest => by
    dsimp only [List.map, sortTaggedByLeft, rtl_sortIntervalsByLeft]
    rw [insertTaggedSortedByLeft_toPair, sortTaggedByLeft_toPair rest]

private theorem assignTaggedSortedTracksAcc_toPair (dMin : Nat) :
    ∀ (ivs : List TaggedInterval) (acc : List (List TaggedInterval)),
      (assignTaggedSortedTracksAcc dMin acc ivs).map (List.map TaggedInterval.toPair) =
        rtl_assignSortedTracksAcc dMin (acc.map (List.map TaggedInterval.toPair))
          (ivs.map TaggedInterval.toPair)
  | [], _ => rfl
  | iv :: rest, acc => by
    dsimp only [List.map, assignTaggedSortedTracksAcc, rtl_assignSortedTracksAcc]
    rw [← insertTaggedIntoTracks_toPair dMin iv acc]
    exact assignTaggedSortedTracksAcc_toPair dMin rest (insertTaggedIntoTracks dMin iv acc)

/-- Exact functorial projection from `assignTaggedLeftEdgeTracks` to `rtl_assignLeftEdgeTracks`. -/
theorem assignTaggedLeftEdgeTracks_map_toPair (dMin : Nat) (ivs : List TaggedInterval) :
    (assignTaggedLeftEdgeTracks dMin ivs).map (List.map TaggedInterval.toPair) =
      rtl_assignLeftEdgeTracks dMin (ivs.map TaggedInterval.toPair) := by
  unfold assignTaggedLeftEdgeTracks rtl_assignLeftEdgeTracks rtl_assignSortedTracks
  rw [assignTaggedSortedTracksAcc_toPair, sortTaggedByLeft_toPair]
  rfl

/-- Count occurrences of intervals satisfying `p` in a flat list. -/
def countTaggedPred (p : TaggedInterval → Bool) : List TaggedInterval → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countTaggedPred p xs

/-- Count occurrences of intervals satisfying `p` across all tracks. -/
def countTaggedPredTracks (p : TaggedInterval → Bool) : List (List TaggedInterval) → Nat
  | [] => 0
  | tr :: rest => countTaggedPred p tr + countTaggedPredTracks p rest

private theorem countTaggedPred_insertSorted (p : TaggedInterval → Bool) (iv : TaggedInterval) :
    ∀ (xs : List TaggedInterval),
      countTaggedPred p (insertTaggedSortedByLeft iv xs) =
        (if p iv then 1 else 0) + countTaggedPred p xs
  | [] => rfl
  | x :: xs => by
    dsimp only [insertTaggedSortedByLeft]
    by_cases h : iv.xLo ≤ x.xLo
    · rw [if_pos h]; rfl
    · rw [if_neg h]
      dsimp only [countTaggedPred]
      rw [countTaggedPred_insertSorted p iv xs,
          ← Nat.add_assoc (if p x then 1 else 0) (if p iv then 1 else 0),
          Nat.add_comm (if p x then 1 else 0) (if p iv then 1 else 0),
          Nat.add_assoc]

private theorem countTaggedPred_sort (p : TaggedInterval → Bool) :
    ∀ (ivs : List TaggedInterval),
      countTaggedPred p (sortTaggedByLeft ivs) = countTaggedPred p ivs
  | [] => rfl
  | iv :: rest => by
    dsimp only [sortTaggedByLeft, countTaggedPred]
    rw [countTaggedPred_insertSorted, countTaggedPred_sort p rest]

private theorem countTaggedPredTracks_insert (p : TaggedInterval → Bool)
    (dMin : Nat) (iv : TaggedInterval) :
    ∀ (tracks : List (List TaggedInterval)),
      countTaggedPredTracks p (insertTaggedIntoTracks dMin iv tracks) =
        (if p iv then 1 else 0) + countTaggedPredTracks p tracks
  | [] => rfl
  | tr :: rest => by
    dsimp only [insertTaggedIntoTracks]
    cases taggedFitsTrack dMin iv tr with
    | true =>
      rw [if_pos rfl]
      dsimp only [countTaggedPredTracks, countTaggedPred]
      rw [Nat.add_assoc]
    | false =>
      rw [if_neg Bool.false_ne_true]
      dsimp only [countTaggedPredTracks]
      rw [countTaggedPredTracks_insert p dMin iv rest,
          ← Nat.add_assoc (countTaggedPred p tr) (if p iv then 1 else 0),
          Nat.add_comm (countTaggedPred p tr) (if p iv then 1 else 0),
          Nat.add_assoc]

private theorem countTaggedPredTracks_acc (p : TaggedInterval → Bool) (dMin : Nat) :
    ∀ (ivs : List TaggedInterval) (acc : List (List TaggedInterval)),
      countTaggedPredTracks p (assignTaggedSortedTracksAcc dMin acc ivs) =
        countTaggedPredTracks p acc + countTaggedPred p ivs
  | [], acc => (Nat.add_zero _).symm
  | iv :: rest, acc => by
    dsimp only [assignTaggedSortedTracksAcc, countTaggedPred]
    rw [countTaggedPredTracks_acc p dMin rest (insertTaggedIntoTracks dMin iv acc),
        countTaggedPredTracks_insert p dMin iv acc,
        Nat.add_comm (if p iv then 1 else 0) (countTaggedPredTracks p acc),
        Nat.add_assoc]

/-- Exact multiset count preservation for ANY boolean predicate `p : TaggedInterval → Bool`
    across `assignTaggedLeftEdgeTracks`. -/
theorem countTaggedPredTracks_assignLeftEdge (p : TaggedInterval → Bool)
    (dMin : Nat) (ivs : List TaggedInterval) :
    countTaggedPredTracks p (assignTaggedLeftEdgeTracks dMin ivs) = countTaggedPred p ivs := by
  unfold assignTaggedLeftEdgeTracks
  rw [countTaggedPredTracks_acc, countTaggedPred_sort]
  exact Nat.zero_add _

private theorem countTaggedPred_pos_of_mem (p : TaggedInterval → Bool) :
    ∀ {xs : List TaggedInterval} {iv : TaggedInterval},
      iv ∈ xs → p iv = true → 1 ≤ countTaggedPred p xs
  | [], _, h, _ => nomatch h
  | _ :: xs, _, hmem, hp => by
    dsimp only [countTaggedPred]
    cases hmem with
    | head =>
      rw [hp, if_pos rfl, Nat.add_comm 1 _]
      exact Nat.succ_le_succ (Nat.zero_le _)
    | tail _ htl =>
      exact Nat.le_trans (countTaggedPred_pos_of_mem p htl hp)
        (Nat.le_add_left (countTaggedPred p xs) _)

private theorem countTaggedPredTracks_pos_of_mem (p : TaggedInterval → Bool) :
    ∀ {tracks : List (List TaggedInterval)} {tr : List TaggedInterval} {iv : TaggedInterval},
      tr ∈ tracks → iv ∈ tr → p iv = true → 1 ≤ countTaggedPredTracks p tracks
  | [], _, _, h, _, _ => nomatch h
  | hd :: rest, _, _, htr, hiv, hp => by
    dsimp only [countTaggedPredTracks]
    cases htr with
    | head =>
      exact Nat.le_trans (countTaggedPred_pos_of_mem p hiv hp)
        (Nat.le_add_right (countTaggedPred p hd) _)
    | tail _ htl =>
      exact Nat.le_trans (countTaggedPredTracks_pos_of_mem p htl hiv hp)
        (Nat.le_add_left (countTaggedPredTracks p rest) _)

/-- Exact tagged membership equivalence: `iv` appears in an assigned track iff `iv ∈ ivs`. -/
theorem assignTaggedLeftEdgeTracks_mem_iff (dMin : Nat)
    (ivs : List TaggedInterval) (iv : TaggedInterval) :
    (∃ tr ∈ assignTaggedLeftEdgeTracks dMin ivs, iv ∈ tr) ↔ iv ∈ ivs := by
  let p : TaggedInterval → Bool := fun x => decide (x = iv)
  have hp_self : p iv = true := decide_eq_true rfl
  have hCountEq := countTaggedPredTracks_assignLeftEdge p dMin ivs
  have hPos_iff_mem : ∀ xs : List TaggedInterval, 1 ≤ countTaggedPred p xs ↔ iv ∈ xs := by
    intro xs
    induction xs with
    | nil =>
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
    | cons x rest ih =>
      refine ⟨?_, ?_⟩
      · intro hpos
        dsimp only [countTaggedPred] at hpos
        cases hpx : p x with
        | true =>
          have hx : x = iv := of_decide_eq_true hpx
          rw [hx]; exact List.Mem.head _
        | false =>
          rw [hpx, if_neg Bool.false_ne_true, Nat.zero_add] at hpos
          exact List.Mem.tail _ (ih.mp hpos)
      · intro hmem
        exact countTaggedPred_pos_of_mem p hmem hp_self
  refine ⟨?_, ?_⟩
  · intro ⟨tr, htr, hiv⟩
    have h1 := countTaggedPredTracks_pos_of_mem p htr hiv hp_self
    rw [hCountEq] at h1
    exact (hPos_iff_mem ivs).mp h1
  · intro hmem
    have h1 := (hPos_iff_mem ivs).mpr hmem
    rw [← hCountEq] at h1
    have hTrackEx : ∀ tracks : List (List TaggedInterval),
        1 ≤ countTaggedPredTracks p tracks → ∃ tr ∈ tracks, iv ∈ tr := by
      intro tracks
      induction tracks with
      | nil => intro h; nomatch h
      | cons tr rest ih =>
        intro hpos
        dsimp only [countTaggedPredTracks] at hpos
        cases htr0 : countTaggedPred p tr with
        | zero =>
          rw [htr0, Nat.zero_add] at hpos
          obtain ⟨tr', htr', hiv'⟩ := ih hpos
          exact ⟨tr', List.Mem.tail _ htr', hiv'⟩
        | succ m =>
          exact ⟨tr, List.Mem.head _,
            (hPos_iff_mem tr).mp (htr0 ▸ Nat.succ_le_succ (Nat.zero_le m))⟩
    exact hTrackEx _ h1

private theorem list_mem_map_of_mem {α β : Type} (f : α → β) {x : α} :
    ∀ {xs : List α}, x ∈ xs → f x ∈ xs.map f
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (list_mem_map_of_mem f h)

/-- **Theorem 1A (Net-Tagged Left-Edge Soundness, Exact Multiset Preservation & Clique-Density Optimality)**:
    For ANY well-formed tagged netlist `ivs` (`∀ iv ∈ ivs, iv.xLo ≤ iv.xHi`) and positive spacing `0 < dMin`:
    1. Every emitted track is pairwise `dMin`-disjoint (`rtl_trackPairwiseDisjoint`),
    2. Tagged net membership and exact multiplicity are preserved,
    3. Emitted track count is bounded below by `dMin`-bloated half-open column density
       (counting intervals whose `[iv.xLo, iv.xHi + dMin)` span covers `x`) at every column `x` and
       attains exact equality `(assignTaggedLeftEdgeTracks dMin ivs).length = rtl_columnDensityAt dMin xStar pairs`
       at a critical column `xStar`. -/
theorem assignTaggedLeftEdgeTracks_sound_and_optimal
    (dMin : Nat) (hdMin : 0 < dMin) (ivs : List TaggedInterval)
    (hwf : ∀ iv ∈ ivs, iv.xLo ≤ iv.xHi) :
    let tracks := assignTaggedLeftEdgeTracks dMin ivs
    let pairs := ivs.map TaggedInterval.toPair
    (∀ tr ∈ tracks, rtl_trackPairwiseDisjoint dMin (tr.map TaggedInterval.toPair)) ∧
    (∀ iv : TaggedInterval, (∃ tr ∈ tracks, iv ∈ tr) ↔ iv ∈ ivs) ∧
    (∀ x : Nat, rtl_columnDensityAt dMin x pairs ≤ tracks.length) ∧
    (∃ xStar : Nat, tracks.length = rtl_columnDensityAt dMin xStar pairs) := by
  have hwfPairs : ∀ p ∈ ivs.map TaggedInterval.toPair, p.1 ≤ p.2 := by
    intro p hp
    induction ivs with
    | nil => nomatch hp
    | cons hd tl ih =>
      cases hp with
      | head => exact hwf hd (List.Mem.head _)
      | tail _ htl =>
        exact ih (fun x hx => hwf x (List.Mem.tail _ hx)) htl
  have hMapEq := assignTaggedLeftEdgeTracks_map_toPair dMin ivs
  have hLenEq : (assignTaggedLeftEdgeTracks dMin ivs).length =
      (rtl_assignLeftEdgeTracks dMin (ivs.map TaggedInterval.toPair)).length := by
    rw [← vfgListLengthMap (List.map TaggedInterval.toPair) (assignTaggedLeftEdgeTracks dMin ivs), hMapEq]
  obtain ⟨hUb, xStar, hxStar⟩ :=
    rtl_assignLeftEdgeTracks_achieves_clique_density dMin hdMin (ivs.map TaggedInterval.toPair) hwfPairs
  refine ⟨?_, assignTaggedLeftEdgeTracks_mem_iff dMin ivs, ?_, ⟨xStar, ?_⟩⟩
  · intro tr htr
    have hmemMap : tr.map TaggedInterval.toPair ∈
        (assignTaggedLeftEdgeTracks dMin ivs).map (List.map TaggedInterval.toPair) :=
      list_mem_map_of_mem (List.map TaggedInterval.toPair) htr
    rw [hMapEq] at hmemMap
    exact rtl_assignLeftEdgeTracks_pairwise_disjoint dMin (ivs.map TaggedInterval.toPair)
      (tr.map TaggedInterval.toPair) hmemMap
  · intro x; rw [hLenEq]; exact hUb x
  · rw [hLenEq]; exact hxStar

/-! ## Part 3: 2-Layer Manhattan M1/M2/Via GDSII v6.0 Layout Compiler & Multi-Layer LVS Proof -/

/-- Foundry 2-layer Manhattan channel routing physical grid parameters (e.g. SKY130 `M1 = 68`, `M2 = 69`). -/
structure ChannelGridSpec where
  layerM1   : Nat
  layerM2   : Nat
  datatype  : Nat
  colPitchX : Nat
  trkPitchY : Nat
  yBase     : Nat
  wWire     : Nat
  dMinCols  : Nat
deriving Repr, DecidableEq

/-- Well-formedness of a 2-layer foundry Manhattan channel routing grid. -/
structure ValidChannelGrid (grid : ChannelGridSpec) : Prop where
  layers_distinct : grid.layerM1 ≠ grid.layerM2
  datatype_bound  : grid.datatype < 256
  dMin_pos        : 0 < grid.dMinCols
  wWire_pos       : 0 < grid.wWire
  pitchX_clear    : grid.wWire < grid.colPitchX
  pitchY_clear    : grid.wWire < grid.trkPitchY

/-- Concrete SKY130 (`met1 = 68`, `met2 = 69`, `drawing = 20`, `340 nm` pitch, `140 nm` wire) grid witness. -/
def sky130ChannelGrid : ChannelGridSpec where
  layerM1   := 68
  layerM2   := 69
  datatype  := 20
  colPitchX := 340
  trkPitchY := 340
  yBase     := 100
  wWire     := 140
  dMinCols  := 1

theorem sky130ChannelGrid_valid : ValidChannelGrid sky130ChannelGrid where
  layers_distinct := by decide
  datatype_bound  := by decide
  dMin_pos        := Nat.succ_pos 0
  wWire_pos       := Nat.succ_pos 139
  pitchX_clear    := by decide
  pitchY_clear    := by decide

/-- Pairwise distinctness of net IDs and physical M1 pin column slots across distinct nets. -/
def TaggedPinsDisjoint (a b : TaggedInterval) : Prop :=
  a.netId ≠ b.netId ∧
  a.xLo ≠ b.xLo ∧ a.xLo ≠ b.xHi ∧ a.xHi ≠ b.xLo ∧ a.xHi ≠ b.xHi

theorem TaggedPinsDisjoint.symm {a b : TaggedInterval} (h : TaggedPinsDisjoint a b) :
    TaggedPinsDisjoint b a :=
  ⟨fun e => h.1 e.symm,
   fun e => h.2.1 e.symm,
   fun e => h.2.2.2.1 e.symm,
   fun e => h.2.2.1 e.symm,
   fun e => h.2.2.2.2 e.symm⟩

/-- Well-formedness of a 2-pin tagged channel netlist: non-degenerate spans `[xLo, xHi]` and
    pairwise disjoint net IDs and M1 pin slots across distinct entries. -/
def ValidTaggedChannelNetlist : List TaggedInterval → Prop
  | [] => True
  | iv :: rest =>
    iv.xLo ≤ iv.xHi ∧
    (∀ b ∈ rest, TaggedPinsDisjoint iv b) ∧
    ValidTaggedChannelNetlist rest

def mkStubL (grid : ChannelGridSpec) (trIdx : Nat) (iv : TaggedInterval) : PlacedRect :=
  let xL := iv.xLo * grid.colPitchX
  let yTr := grid.yBase + (trIdx + 1) * grid.trkPitchY
  { layer := grid.layerM1, datatype := grid.datatype, netId := iv.netId
    xLo := xL, yLo := grid.yBase, xHi := xL + grid.wWire, yHi := yTr + grid.wWire }

def mkTrunkM2 (grid : ChannelGridSpec) (trIdx : Nat) (iv : TaggedInterval) : PlacedRect :=
  let xL := iv.xLo * grid.colPitchX
  let xR := iv.xHi * grid.colPitchX
  let yTr := grid.yBase + (trIdx + 1) * grid.trkPitchY
  { layer := grid.layerM2, datatype := grid.datatype, netId := iv.netId
    xLo := xL, yLo := yTr, xHi := xR + grid.wWire, yHi := yTr + grid.wWire }

def mkStubR (grid : ChannelGridSpec) (trIdx : Nat) (iv : TaggedInterval) : PlacedRect :=
  let xR := iv.xHi * grid.colPitchX
  let yTr := grid.yBase + (trIdx + 1) * grid.trkPitchY
  { layer := grid.layerM1, datatype := grid.datatype, netId := iv.netId
    xLo := xR, yLo := grid.yBase, xHi := xR + grid.wWire, yHi := yTr + grid.wWire }

def mkViaL (grid : ChannelGridSpec) (trIdx : Nat) (iv : TaggedInterval) : PlacedVia :=
  { layerBot := grid.layerM1, layerTop := grid.layerM2
    x := iv.xLo * grid.colPitchX, y := grid.yBase + (trIdx + 1) * grid.trkPitchY }

def mkViaR (grid : ChannelGridSpec) (trIdx : Nat) (iv : TaggedInterval) : PlacedVia :=
  { layerBot := grid.layerM1, layerTop := grid.layerM2
    x := iv.xHi * grid.colPitchX, y := grid.yBase + (trIdx + 1) * grid.trkPitchY }

def emitTrackRects (grid : ChannelGridSpec) (trIdx : Nat) : List TaggedInterval → List PlacedRect
  | [] => []
  | iv :: rest =>
    mkStubL grid trIdx iv :: mkTrunkM2 grid trIdx iv :: mkStubR grid trIdx iv ::
      emitTrackRects grid trIdx rest

def emitTrackVias (grid : ChannelGridSpec) (trIdx : Nat) : List TaggedInterval → List PlacedVia
  | [] => []
  | iv :: rest =>
    mkViaL grid trIdx iv :: mkViaR grid trIdx iv :: emitTrackVias grid trIdx rest

def emitAllTracksRects (grid : ChannelGridSpec) :
    Nat → List (List TaggedInterval) → List PlacedRect
  | _, [] => []
  | trIdx, tr :: rest =>
    emitTrackRects grid trIdx tr ++ emitAllTracksRects grid (trIdx + 1) rest

def emitAllTracksVias (grid : ChannelGridSpec) :
    Nat → List (List TaggedInterval) → List PlacedVia
  | _, [] => []
  | trIdx, tr :: rest =>
    emitTrackVias grid trIdx tr ++ emitAllTracksVias grid (trIdx + 1) rest

/-- Synthesized multi-layer GDSII layout bundle (`GdsLibrarySpec`, `PlacedRect`s, `PlacedVia`s, and tracks). -/
structure SynthesizedGdsLayout where
  tracks : List (List TaggedInterval)
  rects  : List PlacedRect
  vias   : List PlacedVia
  gdsLib : GdsLibrarySpec
deriving Repr, DecidableEq

/-- End-to-end 2-layer Manhattan channel synthesizer from a `TaggedInterval` netlist to `GdsLibrarySpec`. -/
def compileTaggedNetlistToGds
    (libName cellName : List Char)
    (grid : ChannelGridSpec)
    (ivs : List TaggedInterval) : SynthesizedGdsLayout :=
  let tracks := assignTaggedLeftEdgeTracks grid.dMinCols ivs
  let rects := emitAllTracksRects grid 0 tracks
  let vias := emitAllTracksVias grid 0 tracks
  { tracks := tracks
    rects  := rects
    vias   := vias
    gdsLib := {
      libName    := libName
      structures := [{ name := cellName, rects := rects }]
    } }

/-- Indexed track lookup `getTrackAt? base tracks idx` returning the track whose global index is `idx`. -/
def getTrackAt? : Nat → List (List TaggedInterval) → Nat → Option (List TaggedInterval)
  | _, [], _ => none
  | base, tr :: rest, idx =>
    if base == idx then some tr else getTrackAt? (base + 1) rest idx

private theorem getTrackAt?_mem :
    ∀ {base : Nat} {tracks : List (List TaggedInterval)} {idx : Nat} {tr : List TaggedInterval},
      getTrackAt? base tracks idx = some tr → tr ∈ tracks
  | _, [], _, _, h => nomatch h
  | base, _ :: _, idx, _, h => by
    dsimp only [getTrackAt?] at h
    cases hbeq : (base == idx) with
    | true =>
      rw [hbeq, if_pos rfl] at h
      injection h with heq
      rw [← heq]; exact List.Mem.head _
    | false =>
      rw [hbeq, if_neg Bool.false_ne_true] at h
      exact List.Mem.tail _ (getTrackAt?_mem h)

private theorem vfg_mem_append_iff {α : Type} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2
  | [], _ => ⟨fun h => Or.inr h, fun h => match h with | Or.inl h0 => nomatch h0 | Or.inr h2 => h2⟩
  | _ :: _, _ =>
    ⟨fun h =>
       match h with
       | List.Mem.head _ => Or.inl (List.Mem.head _)
       | List.Mem.tail _ htl =>
         match vfg_mem_append_iff.mp htl with
         | Or.inl h1 => Or.inl (List.Mem.tail _ h1)
         | Or.inr h2 => Or.inr h2,
     fun h =>
       match h with
       | Or.inl (List.Mem.head _) => List.Mem.head _
       | Or.inl (List.Mem.tail _ h1) => List.Mem.tail _ (vfg_mem_append_iff.mpr (Or.inl h1))
       | Or.inr h2 => List.Mem.tail _ (vfg_mem_append_iff.mpr (Or.inr h2))⟩

private theorem mem_emitTrackRects_iff (grid : ChannelGridSpec) (trIdx : Nat) (r : PlacedRect) :
    ∀ (tr : List TaggedInterval),
      r ∈ emitTrackRects grid trIdx tr ↔
        ∃ iv ∈ tr,
          r = mkStubL grid trIdx iv ∨ r = mkTrunkM2 grid trIdx iv ∨ r = mkStubR grid trIdx iv
  | [] => Iff.intro (fun h => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | iv :: rest => by
    dsimp only [emitTrackRects]
    refine ⟨?_, ?_⟩
    · intro hr
      cases hr with
      | head => exact ⟨iv, List.Mem.head _, Or.inl rfl⟩
      | tail _ hr1 =>
        cases hr1 with
        | head => exact ⟨iv, List.Mem.head _, Or.inr (Or.inl rfl)⟩
        | tail _ hr2 =>
          cases hr2 with
          | head => exact ⟨iv, List.Mem.head _, Or.inr (Or.inr rfl)⟩
          | tail _ hr3 =>
            obtain ⟨iv', hiv', hkind⟩ := (mem_emitTrackRects_iff grid trIdx r rest).mp hr3
            exact ⟨iv', List.Mem.tail _ hiv', hkind⟩
    · intro ⟨iv', hiv', hkind⟩
      cases hiv' with
      | head =>
        rcases hkind with h1 | h2 | h3
        · rw [h1]; exact List.Mem.head _
        · rw [h2]; exact List.Mem.tail _ (List.Mem.head _)
        · rw [h3]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | tail _ htl =>
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          ((mem_emitTrackRects_iff grid trIdx r rest).mpr ⟨iv', htl, hkind⟩)))

private theorem getTrackAt?_lt_base :
    ∀ {base : Nat} {tracks : List (List TaggedInterval)} {idx : Nat},
      idx < base → getTrackAt? base tracks idx = none
  | _, [], _, _ => rfl
  | base, _ :: _, idx, hlt => by
    dsimp only [getTrackAt?]
    have hne : base ≠ idx := fun heq => Nat.lt_irrefl idx (heq ▸ hlt)
    rw [vfg_nat_beq_false_of_ne hne, if_neg Bool.false_ne_true]
    exact getTrackAt?_lt_base (Nat.lt_trans hlt (Nat.lt_succ_self base))

private theorem mem_emitAllTracksRects_iff (grid : ChannelGridSpec) (r : PlacedRect) :
    ∀ (base : Nat) (tracks : List (List TaggedInterval)),
      r ∈ emitAllTracksRects grid base tracks ↔
        ∃ (trIdx : Nat) (tr : List TaggedInterval) (iv : TaggedInterval),
          getTrackAt? base tracks trIdx = some tr ∧ iv ∈ tr ∧
          (r = mkStubL grid trIdx iv ∨ r = mkTrunkM2 grid trIdx iv ∨ r = mkStubR grid trIdx iv)
  | _, [] => Iff.intro (fun h => nomatch h) (fun ⟨_, _, _, h, _⟩ => nomatch h)
  | base, tr :: rest => by
    dsimp only [emitAllTracksRects]
    refine ⟨?_, ?_⟩
    · intro hMem
      cases vfg_mem_append_iff.mp hMem with
      | inl h1 =>
        obtain ⟨iv, hiv, hk⟩ := (mem_emitTrackRects_iff grid base r tr).mp h1
        refine ⟨base, tr, iv, ?_, hiv, hk⟩
        dsimp only [getTrackAt?]; rw [vfg_nat_beq_refl base, if_pos rfl]
      | inr h2 =>
        obtain ⟨trIdx, tr', iv, hget, hiv, hk⟩ :=
          (mem_emitAllTracksRects_iff grid r (base + 1) rest).mp h2
        have hne : base ≠ trIdx := fun heq => by
          rw [← heq, getTrackAt?_lt_base (Nat.lt_succ_self base)] at hget
          nomatch hget
        refine ⟨trIdx, tr', iv, ?_, hiv, hk⟩
        dsimp only [getTrackAt?]; rw [vfg_nat_beq_false_of_ne hne, if_neg Bool.false_ne_true]; exact hget
    · intro ⟨trIdx, tr', iv, hget, hiv, hk⟩
      apply vfg_mem_append_iff.mpr
      dsimp only [getTrackAt?] at hget
      cases hbeq : (base == trIdx) with
      | true =>
        rw [hbeq, if_pos rfl] at hget
        have hidx : base = trIdx := vfg_nat_eq_of_beq hbeq
        injection hget with htr
        rw [← hidx] at hk
        rw [← htr] at hiv
        exact Or.inl ((mem_emitTrackRects_iff grid base r tr).mpr ⟨iv, hiv, hk⟩)
      | false =>
        rw [hbeq, if_neg Bool.false_ne_true] at hget
        exact Or.inr ((mem_emitAllTracksRects_iff grid r (base + 1) rest).mpr
          ⟨trIdx, tr', iv, hget, hiv, hk⟩)

private theorem mem_emitTrackVias_iff (grid : ChannelGridSpec) (trIdx : Nat) (v : PlacedVia) :
    ∀ (tr : List TaggedInterval),
      v ∈ emitTrackVias grid trIdx tr ↔
        ∃ iv ∈ tr, v = mkViaL grid trIdx iv ∨ v = mkViaR grid trIdx iv
  | [] => Iff.intro (fun h => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | iv :: rest => by
    dsimp only [emitTrackVias]
    refine ⟨?_, ?_⟩
    · intro hv
      cases hv with
      | head => exact ⟨iv, List.Mem.head _, Or.inl rfl⟩
      | tail _ hv1 =>
        cases hv1 with
        | head => exact ⟨iv, List.Mem.head _, Or.inr rfl⟩
        | tail _ hv2 =>
          obtain ⟨iv', hiv', hk⟩ := (mem_emitTrackVias_iff grid trIdx v rest).mp hv2
          exact ⟨iv', List.Mem.tail _ hiv', hk⟩
    · intro ⟨iv', hiv', hk⟩
      cases hiv' with
      | head =>
        cases hk with
        | inl h1 => rw [h1]; exact List.Mem.head _
        | inr h2 => rw [h2]; exact List.Mem.tail _ (List.Mem.head _)
      | tail _ htl =>
        exact List.Mem.tail _ (List.Mem.tail _
          ((mem_emitTrackVias_iff grid trIdx v rest).mpr ⟨iv', htl, hk⟩))

private theorem mem_emitAllTracksVias_iff (grid : ChannelGridSpec) (v : PlacedVia) :
    ∀ (base : Nat) (tracks : List (List TaggedInterval)),
      v ∈ emitAllTracksVias grid base tracks ↔
        ∃ (trIdx : Nat) (tr : List TaggedInterval) (iv : TaggedInterval),
          getTrackAt? base tracks trIdx = some tr ∧ iv ∈ tr ∧
          (v = mkViaL grid trIdx iv ∨ v = mkViaR grid trIdx iv)
  | _, [] => Iff.intro (fun h => nomatch h) (fun ⟨_, _, _, h, _⟩ => nomatch h)
  | base, tr :: rest => by
    dsimp only [emitAllTracksVias]
    refine ⟨?_, ?_⟩
    · intro hMem
      cases vfg_mem_append_iff.mp hMem with
      | inl h1 =>
        obtain ⟨iv, hiv, hk⟩ := (mem_emitTrackVias_iff grid base v tr).mp h1
        refine ⟨base, tr, iv, ?_, hiv, hk⟩
        dsimp only [getTrackAt?]; rw [vfg_nat_beq_refl base, if_pos rfl]
      | inr h2 =>
        obtain ⟨trIdx, tr', iv, hget, hiv, hk⟩ :=
          (mem_emitAllTracksVias_iff grid v (base + 1) rest).mp h2
        have hne : base ≠ trIdx := fun heq => by
          rw [← heq, getTrackAt?_lt_base (Nat.lt_succ_self base)] at hget
          nomatch hget
        refine ⟨trIdx, tr', iv, ?_, hiv, hk⟩
        dsimp only [getTrackAt?]; rw [vfg_nat_beq_false_of_ne hne, if_neg Bool.false_ne_true]; exact hget
    · intro ⟨trIdx, tr', iv, hget, hiv, hk⟩
      apply vfg_mem_append_iff.mpr
      dsimp only [getTrackAt?] at hget
      cases hbeq : (base == trIdx) with
      | true =>
        rw [hbeq, if_pos rfl] at hget
        have hidx : base = trIdx := vfg_nat_eq_of_beq hbeq
        injection hget with htr
        rw [← hidx] at hk
        rw [← htr] at hiv
        exact Or.inl ((mem_emitTrackVias_iff grid base v tr).mpr ⟨iv, hiv, hk⟩)
      | false =>
        rw [hbeq, if_neg Bool.false_ne_true] at hget
        exact Or.inr ((mem_emitAllTracksVias_iff grid v (base + 1) rest).mpr
          ⟨trIdx, tr', iv, hget, hiv, hk⟩)

theorem shared_245_validTaggedNetlist_wf :
    ∀ {ivs : List TaggedInterval}, ValidTaggedChannelNetlist ivs →
      ∀ iv ∈ ivs, iv.xLo ≤ iv.xHi
  | [], _, _, h => nomatch h
  | _ :: _, ⟨hwf, _, hrest⟩, iv, hmem => by
    cases hmem with
    | head => exact hwf
    | tail _ htl => exact shared_245_validTaggedNetlist_wf hrest iv htl
private theorem validTaggedNetlist_disjoint_of_ne :
    ∀ {ivs : List TaggedInterval}, ValidTaggedChannelNetlist ivs →
      ∀ {a b : TaggedInterval}, a ∈ ivs → b ∈ ivs → a.netId ≠ b.netId → TaggedPinsDisjoint a b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, ⟨_, hdisj, hrest⟩, a, b, ha, hb, hne => by
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne rfl)
      | tail _ hbtl => exact hdisj b hbtl
    | tail _ hatl =>
      cases hb with
      | head => exact (hdisj a hatl).symm
      | tail _ hbtl => exact validTaggedNetlist_disjoint_of_ne hrest hatl hbtl hne

private theorem validTaggedNetlist_count_netId_le_one (nid : Nat) :
    ∀ {ivs : List TaggedInterval}, ValidTaggedChannelNetlist ivs →
      countTaggedPred (fun x => x.netId == nid) ivs ≤ 1
  | [], _ => Nat.zero_le 1
  | hd :: tl, ⟨_, hdisj, hrest⟩ => by
    dsimp only [countTaggedPred]
    cases hbeq : (hd.netId == nid) with
    | false =>
      rw [if_neg Bool.false_ne_true, Nat.zero_add]
      exact validTaggedNetlist_count_netId_le_one nid hrest
    | true =>
      rw [if_pos rfl]
      have hnid : hd.netId = nid := vfg_nat_eq_of_beq hbeq
      have hZeroRest : ∀ (xs : List TaggedInterval),
          (∀ b ∈ xs, hd.netId ≠ b.netId) →
          countTaggedPred (fun x => x.netId == nid) xs = 0 := by
        intro xs
        induction xs with
        | nil => intros; rfl
        | cons b bs ih =>
          intro hall
          dsimp only [countTaggedPred]
          have hne : b.netId ≠ nid := fun heq => hall b (List.Mem.head _) (hnid.trans heq.symm)
          rw [vfg_nat_beq_false_of_ne hne, if_neg Bool.false_ne_true, Nat.zero_add]
          exact ih (fun c hc => hall c (List.Mem.tail _ hc))
      rw [hZeroRest tl (fun b hb => (hdisj b hb).1), Nat.add_zero]
      exact Nat.le_refl 1

private theorem countTaggedPred_le_one_unique (p : TaggedInterval → Bool) :
    ∀ {xs : List TaggedInterval} {a b : TaggedInterval},
      countTaggedPred p xs ≤ 1 → a ∈ xs → b ∈ xs → p a = true → p b = true → a = b
  | [], _, _, _, ha, _, _, _ => nomatch ha
  | _ :: xs, _, _, hle, ha, hb, hpa, hpb => by
    dsimp only [countTaggedPred] at hle
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hbtl =>
        rw [hpa, if_pos rfl] at hle
        have hpos := countTaggedPred_pos_of_mem p hbtl hpb
        exact False.elim (Nat.not_lt_of_ge hle (Nat.add_le_add_left hpos 1))
    | tail _ hatl =>
      cases hb with
      | head =>
        rw [hpb, if_pos rfl] at hle
        have hpos := countTaggedPred_pos_of_mem p hatl hpa
        exact False.elim (Nat.not_lt_of_ge hle (Nat.add_le_add_left hpos 1))
      | tail _ hbtl =>
        have hle' : countTaggedPred p xs ≤ 1 :=
          Nat.le_trans (Nat.le_add_left (countTaggedPred p xs) _) hle
        exact countTaggedPred_le_one_unique p hle' hatl hbtl hpa hpb

private theorem getTrackAt?_unique_of_count_le_one (p : TaggedInterval → Bool) :
    ∀ {base : Nat} {tracks : List (List TaggedInterval)}
      {i1 i2 : Nat} {tr1 tr2 : List TaggedInterval} {a b : TaggedInterval},
      countTaggedPredTracks p tracks ≤ 1 →
      getTrackAt? base tracks i1 = some tr1 →
      getTrackAt? base tracks i2 = some tr2 →
      a ∈ tr1 → b ∈ tr2 → p a = true → p b = true →
      i1 = i2 ∧ tr1 = tr2 ∧ a = b
  | _, [], _, _, _, _, _, _, _, h1, _, _, _, _, _ => nomatch h1
  | base, hd :: rest, i1, i2, _, _, a, b, hle, hg1, hg2, ha, hb, hpa, hpb => by
    dsimp only [getTrackAt?] at hg1 hg2
    dsimp only [countTaggedPredTracks] at hle
    cases hb1 : (base == i1) with
    | true =>
      rw [hb1, if_pos rfl] at hg1
      injection hg1 with htr1
      have hi1 : base = i1 := vfg_nat_eq_of_beq hb1
      cases hb2 : (base == i2) with
      | true =>
        rw [hb2, if_pos rfl] at hg2
        injection hg2 with htr2
        have hi2 : base = i2 := vfg_nat_eq_of_beq hb2
        have hle_hd : countTaggedPred p hd ≤ 1 :=
          Nat.le_trans (Nat.le_add_right (countTaggedPred p hd) _) hle
        rw [← htr1] at ha
        rw [← htr2] at hb
        exact ⟨hi1.symm.trans hi2, htr1.symm.trans htr2,
          countTaggedPred_le_one_unique p hle_hd ha hb hpa hpb⟩
      | false =>
        rw [hb2, if_neg Bool.false_ne_true] at hg2
        rw [← htr1] at ha
        have hp1 := countTaggedPred_pos_of_mem p ha hpa
        have htr2_mem := getTrackAt?_mem hg2
        have hp2 := countTaggedPredTracks_pos_of_mem p htr2_mem hb hpb
        exact False.elim (Nat.not_lt_of_ge hle (Nat.add_le_add hp1 hp2))
    | false =>
      rw [hb1, if_neg Bool.false_ne_true] at hg1
      cases hb2 : (base == i2) with
      | true =>
        rw [hb2, if_pos rfl] at hg2
        injection hg2 with htr2
        rw [← htr2] at hb
        have htr1_mem := getTrackAt?_mem hg1
        have hp1 := countTaggedPredTracks_pos_of_mem p htr1_mem ha hpa
        have hp2 := countTaggedPred_pos_of_mem p hb hpb
        exact False.elim (Nat.not_lt_of_ge hle (Nat.add_le_add hp2 hp1))
      | false =>
        rw [hb2, if_neg Bool.false_ne_true] at hg2
        have hle_rest : countTaggedPredTracks p rest ≤ 1 :=
          Nat.le_trans (Nat.le_add_left _ _) hle
        exact getTrackAt?_unique_of_count_le_one p hle_rest hg1 hg2 ha hb hpa hpb

private theorem track_ne_elem_disjoint (dMin : Nat) :
    ∀ {tr : List TaggedInterval} {a b : TaggedInterval},
      rtl_trackPairwiseDisjoint dMin (tr.map TaggedInterval.toPair) →
      a ∈ tr → b ∈ tr → a.netId ≠ b.netId →
      rtl_intervalDisjoint dMin a.toPair b.toPair
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, a, b, ⟨hhead, htail⟩, ha, hb, hne => by
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne rfl)
      | tail _ hbtl => exact hhead b.toPair (list_mem_map_of_mem TaggedInterval.toPair hbtl)
    | tail _ hatl =>
      cases hb with
      | head =>
        cases hhead a.toPair (list_mem_map_of_mem TaggedInterval.toPair hatl) with
        | inl h1 => exact Or.inr h1
        | inr h2 => exact Or.inl h2
      | tail _ hbtl =>
        exact track_ne_elem_disjoint dMin htail hatl hbtl hne

private theorem rect_netId_of_kind (grid : ChannelGridSpec) (trIdx : Nat) (iv : TaggedInterval)
    (r : PlacedRect)
    (hk : r = mkStubL grid trIdx iv ∨ r = mkTrunkM2 grid trIdx iv ∨ r = mkStubR grid trIdx iv) :
    r.netId = iv.netId := by
  rcases hk with h | h | h <;> rw [h] <;> rfl

private theorem rect_datatype_of_kind (grid : ChannelGridSpec) (trIdx : Nat) (iv : TaggedInterval)
    (r : PlacedRect)
    (hk : r = mkStubL grid trIdx iv ∨ r = mkTrunkM2 grid trIdx iv ∨ r = mkStubR grid trIdx iv) :
    r.datatype = grid.datatype := by
  rcases hk with h | h | h <;> rw [h] <;> rfl

/-- Distinct-net rectangles emitted by `compileTaggedNetlistToGds` never overlap on the same layer. -/
private theorem synthesized_rects_no_distinct_net_overlap
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid)
    (ivs : List TaggedInterval) (hnet : ValidTaggedChannelNetlist ivs)
    {r q : PlacedRect}
    (hr : r ∈ emitAllTracksRects grid 0 (assignTaggedLeftEdgeTracks grid.dMinCols ivs))
    (hq : q ∈ emitAllTracksRects grid 0 (assignTaggedLeftEdgeTracks grid.dMinCols ivs))
    (hDiffNet : r.netId ≠ q.netId) :
    ¬ (r.layer = q.layer ∧ r.xLo ≤ q.xHi ∧ q.xLo ≤ r.xHi ∧ r.yLo ≤ q.yHi ∧ q.yLo ≤ r.yHi) := by
  let tracks := assignTaggedLeftEdgeTracks grid.dMinCols ivs
  obtain ⟨tr1, trL1, iv1, hg1, hiv1, hk1⟩ := (mem_emitAllTracksRects_iff grid r 0 tracks).mp hr
  obtain ⟨tr2, trL2, iv2, hg2, hiv2, hk2⟩ := (mem_emitAllTracksRects_iff grid q 0 tracks).mp hq
  have hrNet := rect_netId_of_kind grid tr1 iv1 r hk1
  have hqNet := rect_netId_of_kind grid tr2 iv2 q hk2
  have hivNetNe : iv1.netId ≠ iv2.netId := fun heq => hDiffNet (hrNet.trans (heq.trans hqNet.symm))
  have hiv1_in : iv1 ∈ ivs :=
    (assignTaggedLeftEdgeTracks_mem_iff grid.dMinCols ivs iv1).mp ⟨trL1, getTrackAt?_mem hg1, hiv1⟩
  have hiv2_in : iv2 ∈ ivs :=
    (assignTaggedLeftEdgeTracks_mem_iff grid.dMinCols ivs iv2).mp ⟨trL2, getTrackAt?_mem hg2, hiv2⟩
  have hPins := validTaggedNetlist_disjoint_of_ne hnet hiv1_in hiv2_in hivNetNe
  intro ⟨hLay, hx1, hx2, hy1, hy2⟩
  have hM1NoOverlap : ∀ {c1 c2 : Nat}, c1 ≠ c2 →
      c1 * grid.colPitchX ≤ c2 * grid.colPitchX + grid.wWire →
      c2 * grid.colPitchX ≤ c1 * grid.colPitchX + grid.wWire → False := by
    intro c1 c2 hne hle1 hle2
    cases Nat.lt_or_ge c1 c2 with
    | inl hlt =>
      exact Nat.not_le_of_gt (vfg_pitch_sep_of_lt hlt hg.pitchX_clear) hle2
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq => exact hne heq.symm
      | inr hgt =>
        exact Nat.not_le_of_gt (vfg_pitch_sep_of_lt hgt hg.pitchX_clear) hle1
  rcases hk1 with hrL | hrM | hrR <;> rcases hk2 with hqL | hqM | hqR
  · rw [hrL, hqL] at hx1 hx2; exact hM1NoOverlap hPins.2.1 hx1 hx2
  · rw [hrL, hqM] at hLay; exact hg.layers_distinct hLay
  · rw [hrL, hqR] at hx1 hx2; exact hM1NoOverlap hPins.2.2.1 hx1 hx2
  · rw [hrM, hqL] at hLay; exact hg.layers_distinct hLay.symm
  · rw [hrM, hqM] at hx1 hx2 hy1 hy2
    cases Nat.lt_or_ge tr1 tr2 with
    | inl hlt =>
      exact Nat.not_le_of_gt (vfg_track_sep_of_lt hlt hg.pitchY_clear) hy2
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inr hgt =>
        exact Nat.not_le_of_gt (vfg_track_sep_of_lt hgt hg.pitchY_clear) hy1
      | inl htrEq =>
        subst htrEq
        rw [hg1] at hg2; injection hg2 with htrLEq
        rw [← htrLEq] at hiv2
        have hwfAll := _root_.AxiomaticCircuits.VerifiedFoundry.shared_245_validTaggedNetlist_wf hnet
        have hSound := (assignTaggedLeftEdgeTracks_sound_and_optimal
          grid.dMinCols hg.dMin_pos ivs hwfAll).1 trL1 (getTrackAt?_mem hg1)
        cases track_ne_elem_disjoint grid.dMinCols hSound hiv1 hiv2 hivNetNe with
        | inl hsep1 =>
          have hlt1 : iv1.xHi < iv2.xLo :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hsep1
          exact Nat.not_le_of_gt (vfg_pitch_sep_of_lt hlt1 hg.pitchX_clear) hx2
        | inr hsep2 =>
          have hlt2 : iv2.xHi < iv1.xLo :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hsep2
          exact Nat.not_le_of_gt (vfg_pitch_sep_of_lt hlt2 hg.pitchX_clear) hx1
  · rw [hrM, hqR] at hLay; exact hg.layers_distinct hLay.symm
  · rw [hrR, hqL] at hx1 hx2; exact hM1NoOverlap hPins.2.2.2.1 hx1 hx2
  · rw [hrR, hqM] at hLay; exact hg.layers_distinct hLay
  · rw [hrR, hqR] at hx1 hx2; exact hM1NoOverlap hPins.2.2.2.2 hx1 hx2

private theorem extractAllShortEdges_nil_of_pred :
    ∀ (allRects sub : List PlacedRect),
      (∀ x ∈ sub, x ∈ allRects) →
      (∀ r q, r ∈ allRects → q ∈ allRects → r.netId ≠ q.netId →
        ¬ (r.layer = q.layer ∧ r.xLo ≤ q.xHi ∧ q.xLo ≤ r.xHi ∧ r.yLo ≤ q.yHi ∧ q.yLo ≤ r.yHi)) →
      extractAllShortEdges sub = []
  | _, [], _, _ => rfl
  | allRects, r :: rs, hsub, hno => by
    unfold extractAllShortEdges
    have hHead : ∀ (qs : List PlacedRect),
        (∀ q ∈ qs, q ∈ allRects) → extractShortEdges r qs = [] := by
      intro qs
      induction qs with
      | nil => intros; rfl
      | cons q rest ih =>
        intro hqsub
        unfold extractShortEdges
        rw [ih (fun p hp => hqsub p (List.Mem.tail _ hp))]
        cases hl : (r.layer == q.layer) with
        | false => rfl
        | true =>
          cases hn : (r.netId != q.netId) with
          | false => rfl
          | true =>
            cases hx1 : Nat.ble r.xLo q.xHi with
            | false => rfl
            | true =>
              cases hx2 : Nat.ble q.xLo r.xHi with
              | false => rfl
              | true =>
                cases hy1 : Nat.ble r.yLo q.yHi with
                | false => rfl
                | true =>
                  cases hy2 : Nat.ble q.yLo r.yHi with
                  | false => rfl
                  | true =>
                    have hne : r.netId ≠ q.netId := fun heq => by
                      rw [heq, vfg_nat_bne_false_refl] at hn; cases hn
                    exact False.elim (hno r q (hsub r (List.Mem.head _)) (hqsub q (List.Mem.head _)) hne
                      ⟨vfg_nat_eq_of_beq hl,
                       Nat.le_of_ble_eq_true hx1, Nat.le_of_ble_eq_true hx2,
                       Nat.le_of_ble_eq_true hy1, Nat.le_of_ble_eq_true hy2⟩)
    rw [hHead rs (fun q hq => hsub q (List.Mem.tail _ hq)),
        extractAllShortEdges_nil_of_pred allRects rs (fun q hq => hsub q (List.Mem.tail _ hq)) hno]
    rfl

/-- No via of net `iv1` can physically contact a rectangle of a distinct net `iv2`. -/
private theorem synthesized_via_only_contacts_own_net
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid)
    (ivs : List TaggedInterval) (hnet : ValidTaggedChannelNetlist ivs)
    {v : PlacedVia} {q : PlacedRect}
    (hq : q ∈ emitAllTracksRects grid 0 (assignTaggedLeftEdgeTracks grid.dMinCols ivs))
    (hconn : viaConnectsRect v q = true)
    {tr1 : Nat} {trL1 : List TaggedInterval} {iv1 : TaggedInterval}
    (hg1 : getTrackAt? 0 (assignTaggedLeftEdgeTracks grid.dMinCols ivs) tr1 = some trL1)
    (hiv1 : iv1 ∈ trL1)
    (hvk : v = mkViaL grid tr1 iv1 ∨ v = mkViaR grid tr1 iv1) :
    q.netId = iv1.netId := by
  let tracks := assignTaggedLeftEdgeTracks grid.dMinCols ivs
  obtain ⟨tr2, trL2, iv2, hg2, hiv2, hqk⟩ := (mem_emitAllTracksRects_iff grid q 0 tracks).mp hq
  have hqNet := rect_netId_of_kind grid tr2 iv2 q hqk
  cases decEq iv2.netId iv1.netId with
  | isTrue heq => exact hqNet.trans heq
  | isFalse hne =>
    have hiv12_ne : iv1.netId ≠ iv2.netId := fun e => hne e.symm
    have hiv1_in : iv1 ∈ ivs :=
      (assignTaggedLeftEdgeTracks_mem_iff grid.dMinCols ivs iv1).mp ⟨trL1, getTrackAt?_mem hg1, hiv1⟩
    have hiv2_in : iv2 ∈ ivs :=
      (assignTaggedLeftEdgeTracks_mem_iff grid.dMinCols ivs iv2).mp ⟨trL2, getTrackAt?_mem hg2, hiv2⟩
    have hPins := validTaggedNetlist_disjoint_of_ne hnet hiv1_in hiv2_in hiv12_ne
    have hwfAll := _root_.AxiomaticCircuits.VerifiedFoundry.shared_245_validTaggedNetlist_wf hnet
    have hiv1_wf := hwfAll iv1 hiv1_in
    unfold viaConnectsRect pointInRect at hconn
    obtain ⟨_, hpt⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hconn
    obtain ⟨hxy1, hyHi⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hpt
    obtain ⟨hxPair, hyLo'⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hxy1
    obtain ⟨hxLo, hxHi⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hxPair
    have hle_xLo := Nat.le_of_ble_eq_true hxLo
    have hle_xHi := Nat.le_of_ble_eq_true hxHi
    have hle_yLo := Nat.le_of_ble_eq_true hyLo'
    have hle_yHi := Nat.le_of_ble_eq_true hyHi
    have hColNe : ∀ {c1 c2 : Nat}, c1 ≠ c2 →
        c2 * grid.colPitchX ≤ c1 * grid.colPitchX →
        c1 * grid.colPitchX ≤ c2 * grid.colPitchX + grid.wWire → False := by
      intro c1 c2 hcne h1 h2
      cases Nat.lt_or_ge c1 c2 with
      | inl hlt =>
        have hmul : (c1 + 1) * grid.colPitchX ≤ c2 * grid.colPitchX :=
          Nat.mul_le_mul_right grid.colPitchX hlt
        rw [vfgNatSuccMul c1 grid.colPitchX] at hmul
        have hposP : 0 < grid.colPitchX := Nat.lt_trans hg.wWire_pos hg.pitchX_clear
        exact Nat.not_le_of_gt
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hposP) hmul) h1
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact hcne heq.symm
        | inr hgt => exact Nat.not_le_of_gt (vfg_pitch_sep_of_lt hgt hg.pitchX_clear) h2
    have hTrackSameOfY :
        grid.yBase + (tr2 + 1) * grid.trkPitchY ≤ grid.yBase + (tr1 + 1) * grid.trkPitchY →
        grid.yBase + (tr1 + 1) * grid.trkPitchY ≤
          (grid.yBase + (tr2 + 1) * grid.trkPitchY) + grid.wWire →
        tr1 = tr2 := by
      intro hyA hyB
      cases Nat.lt_or_ge tr1 tr2 with
      | inl hlt =>
        have hposY : 0 < grid.trkPitchY := Nat.lt_trans hg.wWire_pos hg.pitchY_clear
        have hm := Nat.mul_le_mul_right grid.trkPitchY (Nat.succ_lt_succ hlt)
        rw [Nat.succ_mul] at hm
        have hltY := Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hposY) hm) grid.yBase
        exact False.elim (Nat.not_le_of_gt hltY hyA)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact heq.symm
        | inr hgt =>
          exact False.elim (Nat.not_le_of_gt (vfg_track_sep_of_lt hgt hg.pitchY_clear) hyB)
    have hM2DisjFalse : ∀ (c1 : Nat), iv1.xLo ≤ c1 → c1 ≤ iv1.xHi →
        tr1 = tr2 →
        iv2.xLo * grid.colPitchX ≤ c1 * grid.colPitchX →
        c1 * grid.colPitchX ≤ iv2.xHi * grid.colPitchX + grid.wWire → False := by
      intro c1 hcLo hcHi htrEq hxA hxB
      subst htrEq
      rw [hg1] at hg2; injection hg2 with htrLEq
      rw [← htrLEq] at hiv2
      have hSound := (assignTaggedLeftEdgeTracks_sound_and_optimal
        grid.dMinCols hg.dMin_pos ivs hwfAll).1 trL1 (getTrackAt?_mem hg1)
      cases track_ne_elem_disjoint grid.dMinCols hSound hiv1 hiv2 hiv12_ne with
      | inl hsep1 =>
        have hlt1 : c1 < iv2.xLo :=
          Nat.lt_of_le_of_lt hcHi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hsep1)
        have hposX : 0 < grid.colPitchX := Nat.lt_trans hg.wWire_pos hg.pitchX_clear
        have hm := Nat.mul_le_mul_right grid.colPitchX hlt1
        rw [Nat.succ_mul] at hm
        exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hposX) hm) hxA
      | inr hsep2 =>
        have hlt2 : iv2.xHi < c1 :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hsep2) hcLo
        exact Nat.not_le_of_gt (vfg_pitch_sep_of_lt hlt2 hg.pitchX_clear) hxB
    cases hvk with
    | inl hvL =>
      rcases hqk with hqL | hqM | hqR
      · rw [hvL, hqL] at hle_xLo hle_xHi; exact False.elim (hColNe hPins.2.1 hle_xLo hle_xHi)
      · rw [hvL, hqM] at hle_xLo hle_xHi hle_yLo hle_yHi
        exact False.elim (hM2DisjFalse iv1.xLo (Nat.le_refl _) hiv1_wf
          (hTrackSameOfY hle_yLo hle_yHi) hle_xLo hle_xHi)
      · rw [hvL, hqR] at hle_xLo hle_xHi; exact False.elim (hColNe hPins.2.2.1 hle_xLo hle_xHi)
    | inr hvR =>
      rcases hqk with hqL | hqM | hqR
      · rw [hvR, hqL] at hle_xLo hle_xHi; exact False.elim (hColNe hPins.2.2.2.1 hle_xLo hle_xHi)
      · rw [hvR, hqM] at hle_xLo hle_xHi hle_yLo hle_yHi
        exact False.elim (hM2DisjFalse iv1.xHi hiv1_wf (Nat.le_refl _)
          (hTrackSameOfY hle_yLo hle_yHi) hle_xLo hle_xHi)
      · rw [hvR, hqR] at hle_xLo hle_xHi; exact False.elim (hColNe hPins.2.2.2.2 hle_xLo hle_xHi)

private theorem filterMap_nil_of_all_none {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = none) → xs.filterMap f = []
  | [], _ => rfl
  | x :: xs, hall => by
    unfold List.filterMap
    rw [hall x (List.Mem.head _)]
    exact filterMap_nil_of_all_none f xs (fun y hy => hall y (List.Mem.tail _ hy))

private theorem extractViaShortEdgesFor_nil (v : PlacedVia) (allRects : List PlacedRect)
    (hSameNet : ∀ r q, r ∈ allRects → q ∈ allRects →
      viaConnectsRect v r = true → viaConnectsRect v q = true → r.netId = q.netId) :
    ∀ (sub : List PlacedRect),
      (∀ x ∈ sub, x ∈ allRects) → extractViaShortEdgesFor v sub = []
  | [], _ => rfl
  | r :: rs, hsub => by
    unfold extractViaShortEdgesFor
    rw [extractViaShortEdgesFor_nil v allRects hSameNet rs (fun x hx => hsub x (List.Mem.tail _ hx))]
    cases hvr : viaConnectsRect v r with
    | false => rfl
    | true =>
      have hfm : rs.filterMap (fun q =>
          if viaConnectsRect v q && (r.netId != q.netId) then
            some ({ netA := r.netId, netB := q.netId, layer := v.layerBot } : LvsShortEdge)
          else none) = [] :=
        filterMap_nil_of_all_none _ rs (fun q hq => by
          cases hvq : viaConnectsRect v q with
          | false => rfl
          | true =>
            have heq := hSameNet r q (hsub r (List.Mem.head _)) (hsub q (List.Mem.tail _ hq)) hvr hvq
            rw [heq, vfg_nat_bne_false_refl]
            rfl)
      rw [hfm]; rfl

private theorem list_any_true_of_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true → xs.any p = true
  | [], _, h, _ => nomatch h
  | y :: _, _, hmem, hp => by
    unfold List.any
    cases hmem with
    | head => rw [hp]; rfl
    | tail _ htl =>
      rw [list_any_true_of_mem p htl hp]
      cases p y <;> rfl

private theorem list_mem_filter_of_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true → x ∈ xs.filter p
  | [], _, h, _ => nomatch h
  | y :: _, _, hmem, hp => by
    unfold List.filter
    cases hmem with
    | head => rw [hp]; exact List.Mem.head _
    | tail _ htl =>
      cases p y with
      | true => exact List.Mem.tail _ (list_mem_filter_of_mem p htl hp)
      | false => exact list_mem_filter_of_mem p htl hp

private theorem list_all_true_of_forall {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true) → xs.all p = true
  | [], _ => rfl
  | x :: xs, hall => by
    unfold List.all
    rw [hall x (List.Mem.head _),
        list_all_true_of_forall p xs (fun y hy => hall y (List.Mem.tail _ hy))]
    rfl

/-- Monotonicity of `expandNetFrontier`: any rectangle `q ∈ rects` already in `frontier`
    remains in `expandNetFrontier rects vias fuel frontier` for all remaining `fuel`. -/
private theorem expandNetFrontier_mono_self
    (rects : List PlacedRect) (vias : List PlacedVia) :
    ∀ (fuel : Nat) {frontier : List PlacedRect} {q : PlacedRect},
      q ∈ rects → q ∈ frontier → q ∈ expandNetFrontier rects vias fuel frontier
  | 0, _, _, _, hqf => hqf
  | fuel + 1, frontier, q, hqr, hqf => by
    unfold expandNetFrontier
    have hKeep : (frontier.any (fun f => rectSameNetAdjacent vias f q) ||
        frontier.any (fun f => f == q)) = true := by
      have hself : frontier.any (fun f => f == q) = true :=
        list_any_true_of_mem (fun f => f == q) hqf (vfg_placedRect_beq_refl q)
      rw [hself]
      cases frontier.any (fun f => rectSameNetAdjacent vias f q) <;> rfl
    exact expandNetFrontier_mono_self rects vias fuel hqr
      (list_mem_filter_of_mem _ hqr hKeep)

/-- One-step adjacency expansion of `expandNetFrontier`. -/
private theorem expandNetFrontier_step_adj
    (rects : List PlacedRect) (vias : List PlacedVia)
    {fuel : Nat} {frontier : List PlacedRect} {f q : PlacedRect}
    (hqr : q ∈ rects) (hff : f ∈ frontier) (hadj : rectSameNetAdjacent vias f q = true) :
    q ∈ expandNetFrontier rects vias (fuel + 1) frontier := by
  unfold expandNetFrontier
  have hAdjAny : (frontier.any (fun x => rectSameNetAdjacent vias x q) ||
      frontier.any (fun x => x == q)) = true := by
    rw [list_any_true_of_mem (fun x => rectSameNetAdjacent vias x q) hff hadj]
    rfl
  exact expandNetFrontier_mono_self rects vias fuel hqr (list_mem_filter_of_mem _ hqr hAdjAny)

private theorem length_ge_three_of_triple_mem {α : Type} [DecidableEq α]
    {xs : List α} {a b c : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ xs.length := by
  have hErase : ∀ (ys : List α) (x : α), x ∈ ys →
      ∃ zs : List α, ys.length = zs.length + 1 ∧ ∀ w ∈ ys, w ≠ x → w ∈ zs := by
    intro ys
    induction ys with
    | nil => intro _ h; nomatch h
    | cons y rest ih =>
      intro x hx
      cases hx with
      | head =>
        refine ⟨rest, rfl, fun w hw hne => ?_⟩
        cases hw with
        | head => exact False.elim (hne rfl)
        | tail _ htl => exact htl
      | tail _ htl =>
        obtain ⟨zs, hlen, hmem⟩ := ih x htl
        refine ⟨y :: zs, congrArg Nat.succ hlen, fun w hw hne => ?_⟩
        cases hw with
        | head => exact List.Mem.head _
        | tail _ hwtl => exact List.Mem.tail _ (hmem w hwtl hne)
  obtain ⟨z1, hl1, hm1⟩ := hErase xs a ha
  obtain ⟨z2, hl2, hm2⟩ := hErase z1 b (hm1 b hb (fun e => hab e.symm))
  obtain ⟨z3, hl3, _⟩ := hErase z2 c (hm2 c (hm1 c hc (fun e => hac e.symm)) (fun e => hbc e.symm))
  rw [hl1, hl2, hl3]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le z3.length)))

/-- **Theorem 1B (End-to-End 2-Layer M1/M2/Via GDSII Synthesizer Multi-Layer LVS & Binary Round-Trip)**:
    For ANY `ValidChannelGrid grid` and ANY `ValidTaggedChannelNetlist ivs`,
    `out := compileTaggedNetlistToGds libName cellName grid ivs` satisfies:
    1. `lvsMultiLayerClean out.rects out.vias = true`,
    2. `extractAllShortEdges out.rects = []` (zero same-layer distinct-net polygon shorts),
    3. `extractViaShortEdges out.vias out.rects = []` (zero via-induced cross-net shorts),
    4. Full inter-layer same-net via reachability (`∀ a b ∈ out.rects, a.netId = b.netId → netViaReachable out.rects out.vias a b = true`),
    5. Datatype bound (`∀ r ∈ out.rects, r.datatype < 256`, implying GDSII 2-byte signed `< 32768`), and
    6. Exact whole-stream GDSII v6.0 binary byte round-trip
       `parseGdsiiBytes (compileLayoutToGdsiiBytes out.gdsLib) = some out.gdsLib`. -/
theorem compileTaggedNetlistToGds_lvsClean_and_gdsii_roundtrip
    (libName cellName : List Char)
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid)
    (ivs : List TaggedInterval) (hnet : ValidTaggedChannelNetlist ivs) :
    let out := compileTaggedNetlistToGds libName cellName grid ivs
    lvsMultiLayerClean out.rects out.vias = true ∧
    extractAllShortEdges out.rects = [] ∧
    extractViaShortEdges out.vias out.rects = [] ∧
    (∀ a b : PlacedRect, a ∈ out.rects → b ∈ out.rects → a.netId = b.netId →
      netViaReachable out.rects out.vias a b = true) ∧
    (∀ r ∈ out.rects, r.datatype < 256) ∧
    parseGdsiiBytes (compileLayoutToGdsiiBytes out.gdsLib) = some out.gdsLib := by
  let out := compileTaggedNetlistToGds libName cellName grid ivs
  have hShortsNil : extractAllShortEdges out.rects = [] :=
    extractAllShortEdges_nil_of_pred out.rects out.rects (fun _ h => h)
      (fun _ _ hr hq hne => synthesized_rects_no_distinct_net_overlap grid hg ivs hnet hr hq hne)
  have hViaShortsNil : extractViaShortEdges out.vias out.rects = [] := by
    have hWalk : ∀ vs : List PlacedVia,
        (∀ v ∈ vs, v ∈ out.vias) → extractViaShortEdges vs out.rects = [] := by
      intro vs
      induction vs with
      | nil => intros; rfl
      | cons v rest ih =>
        intro hvsub
        unfold extractViaShortEdges
        have hv_in : v ∈ out.vias := hvsub v (List.Mem.head _)
        obtain ⟨tr1, trL1, iv1, hg1, hiv1, hvk⟩ :=
          (mem_emitAllTracksVias_iff grid v 0 out.tracks).mp hv_in
        have hForNil := extractViaShortEdgesFor_nil v out.rects
          (fun r q hr hq hcr hcq =>
            let h1 := synthesized_via_only_contacts_own_net grid hg ivs hnet hr hcr hg1 hiv1 hvk
            let h2 := synthesized_via_only_contacts_own_net grid hg ivs hnet hq hcq hg1 hiv1 hvk
            h1.trans h2.symm)
          out.rects (fun _ h => h)
        rw [hForNil, ih (fun w hw => hvsub w (List.Mem.tail _ hw))]
        rfl
    exact hWalk out.vias (fun _ h => h)
  have hViaConn : sameNetAllViaConnected out.rects out.vias = true := by
    unfold sameNetAllViaConnected
    apply list_all_true_of_forall; intro a ha
    apply list_all_true_of_forall; intro b hb
    cases hbeq : (a.netId == b.netId) with
    | false => rfl
    | true =>
      rw [if_pos rfl]
      have hSameId : a.netId = b.netId := vfg_nat_eq_of_beq hbeq
      obtain ⟨tr1, trL1, iv1, hg1, hiv1, hka⟩ :=
        (mem_emitAllTracksRects_iff grid a 0 out.tracks).mp ha
      obtain ⟨tr2, trL2, iv2, hg2, hiv2, hkb⟩ :=
        (mem_emitAllTracksRects_iff grid b 0 out.tracks).mp hb
      have haId := rect_netId_of_kind grid tr1 iv1 a hka
      have hbId := rect_netId_of_kind grid tr2 iv2 b hkb
      have hivId : iv1.netId = iv2.netId := haId.symm.trans (hSameId.trans hbId)
      let pNet : TaggedInterval → Bool := fun x => x.netId == iv1.netId
      have hCountLe1 : countTaggedPredTracks pNet out.tracks ≤ 1 := by
        change countTaggedPredTracks pNet (assignTaggedLeftEdgeTracks grid.dMinCols ivs) ≤ 1
        rw [countTaggedPredTracks_assignLeftEdge]
        exact validTaggedNetlist_count_netId_le_one iv1.netId hnet
      have hp1 : pNet iv1 = true := vfg_nat_beq_refl iv1.netId
      have hp2 : pNet iv2 = true := by
        show (iv2.netId == iv1.netId) = true
        rw [← hivId]; exact vfg_nat_beq_refl iv1.netId
      obtain ⟨htrIdxEq, _, hivEq⟩ :=
        getTrackAt?_unique_of_count_le_one pNet hCountLe1 hg1 hg2 hiv1 hiv2 hp1 hp2
      subst htrIdxEq; subst hivEq
      let sL := mkStubL grid tr1 iv1
      let tM := mkTrunkM2 grid tr1 iv1
      let sR := mkStubR grid tr1 iv1
      let vL := mkViaL grid tr1 iv1
      let vR := mkViaR grid tr1 iv1
      have hsL_in : sL ∈ out.rects :=
        (mem_emitAllTracksRects_iff grid sL 0 out.tracks).mpr ⟨tr1, trL1, iv1, hg1, hiv1, Or.inl rfl⟩
      have htM_in : tM ∈ out.rects :=
        (mem_emitAllTracksRects_iff grid tM 0 out.tracks).mpr ⟨tr1, trL1, iv1, hg1, hiv1, Or.inr (Or.inl rfl)⟩
      have hsR_in : sR ∈ out.rects :=
        (mem_emitAllTracksRects_iff grid sR 0 out.tracks).mpr ⟨tr1, trL1, iv1, hg1, hiv1, Or.inr (Or.inr rfl)⟩
      have hvL_in : vL ∈ out.vias :=
        (mem_emitAllTracksVias_iff grid vL 0 out.tracks).mpr ⟨tr1, trL1, iv1, hg1, hiv1, Or.inl rfl⟩
      have hvR_in : vR ∈ out.vias :=
        (mem_emitAllTracksVias_iff grid vR 0 out.tracks).mpr ⟨tr1, trL1, iv1, hg1, hiv1, Or.inr rfl⟩
      have hiv1_in : iv1 ∈ ivs :=
        (assignTaggedLeftEdgeTracks_mem_iff grid.dMinCols ivs iv1).mp ⟨trL1, getTrackAt?_mem hg1, hiv1⟩
      have hiv1_wf : iv1.xLo ≤ iv1.xHi := _root_.AxiomaticCircuits.VerifiedFoundry.shared_245_validTaggedNetlist_wf hnet iv1 hiv1_in
      let yTr := grid.yBase + (tr1 + 1) * grid.trkPitchY
      have hyBase_le_yTr : grid.yBase ≤ yTr := Nat.le_add_right grid.yBase _
      have hyTr_le_hi : yTr ≤ yTr + grid.wWire := Nat.le_add_right yTr grid.wWire
      have hxL_le_xR : iv1.xLo * grid.colPitchX ≤ iv1.xHi * grid.colPitchX :=
        Nat.mul_le_mul_right grid.colPitchX hiv1_wf
      have hConn_vL_sL : viaConnectsRect vL sL = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vL, sL, mkViaL, mkStubL]
        rw [vfg_nat_beq_refl grid.layerM1,
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_refl _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_add_right _ _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hyBase_le_yTr,
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hyTr_le_hi]
        rfl
      have hConn_vL_tM : viaConnectsRect vL tM = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vL, tM, mkViaL, mkTrunkM2]
        rw [vfg_nat_beq_refl grid.layerM2,
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_refl _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_trans hxL_le_xR (Nat.le_add_right _ _)),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_refl _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hyTr_le_hi]
        cases (grid.layerM2 == grid.layerM1) <;> rfl
      have hConn_vR_tM : viaConnectsRect vR tM = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vR, tM, mkViaR, mkTrunkM2]
        rw [vfg_nat_beq_refl grid.layerM2,
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hxL_le_xR,
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_add_right _ _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_refl _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hyTr_le_hi]
        cases (grid.layerM2 == grid.layerM1) <;> rfl
      have hConn_vR_sR : viaConnectsRect vR sR = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vR, sR, mkViaR, mkStubR]
        rw [vfg_nat_beq_refl grid.layerM1,
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_refl _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_add_right _ _),
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hyBase_le_yTr,
            _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hyTr_le_hi]
        rfl
      have hAdj_sL_tM : rectSameNetAdjacent out.vias sL tM = true := by
        unfold rectSameNetAdjacent
        have hv : rectPairConnectedByVia out.vias sL tM = true :=
          list_any_true_of_mem _ hvL_in (vfg_bool_and_true hConn_vL_sL hConn_vL_tM)
        have hId : (sL.netId == tM.netId) = true := vfg_nat_beq_refl iv1.netId
        rw [hId, hv]
        cases rectsOverlapSameLayerB sL tM <;> rfl
      have hAdj_tM_sL : rectSameNetAdjacent out.vias tM sL = true := by
        unfold rectSameNetAdjacent
        have hv : rectPairConnectedByVia out.vias tM sL = true :=
          list_any_true_of_mem _ hvL_in (vfg_bool_and_true hConn_vL_tM hConn_vL_sL)
        have hId : (tM.netId == sL.netId) = true := vfg_nat_beq_refl iv1.netId
        rw [hId, hv]
        cases rectsOverlapSameLayerB tM sL <;> rfl
      have hAdj_sR_tM : rectSameNetAdjacent out.vias sR tM = true := by
        unfold rectSameNetAdjacent
        have hv : rectPairConnectedByVia out.vias sR tM = true :=
          list_any_true_of_mem _ hvR_in (vfg_bool_and_true hConn_vR_sR hConn_vR_tM)
        have hId : (sR.netId == tM.netId) = true := vfg_nat_beq_refl iv1.netId
        rw [hId, hv]
        cases rectsOverlapSameLayerB sR tM <;> rfl
      have hAdj_tM_sR : rectSameNetAdjacent out.vias tM sR = true := by
        unfold rectSameNetAdjacent
        have hv : rectPairConnectedByVia out.vias tM sR = true :=
          list_any_true_of_mem _ hvR_in (vfg_bool_and_true hConn_vR_tM hConn_vR_sR)
        have hId : (tM.netId == sR.netId) = true := vfg_nat_beq_refl iv1.netId
        rw [hId, hv]
        cases rectsOverlapSameLayerB tM sR <;> rfl
      have hLenGe2 : 2 ≤ out.rects.length := by
        have hsL_ne_tM : sL ≠ tM := fun heq =>
          hg.layers_distinct (congrArg PlacedRect.layer heq)
        have hTwoGen : ∀ {α : Type} {x y : α}, x ≠ y →
            ∀ (xs : List α), x ∈ xs → y ∈ xs → 2 ≤ xs.length := by
          intro α x y hxy xs
          induction xs with
          | nil => intro h _; nomatch h
          | cons _ rest ih =>
            intro h1 h2
            cases h1 with
            | head =>
              cases h2 with
              | head => exact False.elim (hxy rfl)
              | tail _ h2tl =>
                have h1len : 1 ≤ rest.length := by
                  cases rest with
                  | nil => nomatch h2tl
                  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
                exact Nat.succ_le_succ h1len
            | tail _ h1tl =>
              cases h2 with
              | head =>
                have h1len : 1 ≤ rest.length := by
                  cases rest with
                  | nil => nomatch h1tl
                  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
                exact Nat.succ_le_succ h1len
              | tail _ h2tl =>
                exact Nat.le_trans (ih h1tl h2tl) (Nat.le_succ _)
        exact hTwoGen hsL_ne_tM out.rects hsL_in htM_in
      have hSub2 : (out.rects.length - 2) + 2 = out.rects.length := vfgNatSubAddCancel hLenGe2
      let rem := out.rects.length - 2
      let f1 := out.rects.filter (fun q =>
        ([a]).any (fun f => rectSameNetAdjacent out.vias f q) || ([a]).any (fun f => f == q))
      have htM_in_f1 : tM ∈ f1 := by
        apply list_mem_filter_of_mem _ htM_in
        rcases hka with haL | haM | haR
        · have haL' : a = sL := haL
          rw [haL']
          have hadj : ([sL]).any (fun f => rectSameNetAdjacent out.vias f tM) = true :=
            list_any_true_of_mem _ (List.Mem.head _) hAdj_sL_tM
          rw [hadj]; rfl
        · have haM' : a = tM := haM
          rw [haM']
          have hself : ([tM]).any (fun f => f == tM) = true :=
            list_any_true_of_mem _ (List.Mem.head _) (vfg_placedRect_beq_refl tM)
          rw [hself]
          cases ([tM]).any (fun f => rectSameNetAdjacent out.vias f tM) <;> rfl
        · have haR' : a = sR := haR
          rw [haR']
          have hadj : ([sR]).any (fun f => rectSameNetAdjacent out.vias f tM) = true :=
            list_any_true_of_mem _ (List.Mem.head _) hAdj_sR_tM
          rw [hadj]; rfl
      have hb_in_end : b ∈ expandNetFrontier out.rects out.vias (rem + 1) f1 := by
        rcases hkb with hbL | hbM | hbR
        · rw [hbL]; exact expandNetFrontier_step_adj out.rects out.vias hsL_in htM_in_f1 hAdj_tM_sL
        · rw [hbM]; exact expandNetFrontier_mono_self out.rects out.vias (rem + 1) htM_in htM_in_f1
        · rw [hbR]; exact expandNetFrontier_step_adj out.rects out.vias hsR_in htM_in_f1 hAdj_tM_sR
      unfold netViaReachable
      rw [← hSub2]
      change (expandNetFrontier out.rects out.vias (rem + 1) f1).any (fun r => r == b) = true
      exact list_any_true_of_mem _ hb_in_end (vfg_placedRect_beq_refl b)
  have hDtBound : ∀ r ∈ out.rects, r.datatype < 256 := by
    intro r hr
    obtain ⟨trIdx, _, iv, _, _, hk⟩ := (mem_emitAllTracksRects_iff grid r 0 out.tracks).mp hr
    rw [rect_datatype_of_kind grid trIdx iv r hk]
    exact hg.datatype_bound
  have hClean : lvsMultiLayerClean out.rects out.vias = true := by
    unfold lvsMultiLayerClean
    rw [hShortsNil, hViaShortsNil, hViaConn]
    rfl
  have hImpl := lvsMultiLayerClean_implies_no_shorts_and_via_connected out.rects out.vias hClean
  exact ⟨hClean, hShortsNil, hViaShortsNil, hImpl.2.2, hDtBound, gdsii_bytes_roundtrip out.gdsLib⟩

/-! ## Part 4: Concrete Multi-Net SKY130 2-Layer GDSII v6.0 Witness -/

/-- Concrete 3-net channel netlist with overlapping spans `[0, 4]`, `[1, 5]`, `[6, 9]`
    (achieves 2-track Left-Edge packing with 3 distinct nets and 6 inter-layer M1/M2 vias). -/
def demoThreeNetChannel : List TaggedInterval :=
  [ { netId := 1, xLo := 0, xHi := 4 }
  , { netId := 2, xLo := 1, xHi := 5 }
  , { netId := 3, xLo := 6, xHi := 9 } ]

theorem demoThreeNetChannel_valid : ValidTaggedChannelNetlist demoThreeNetChannel := by
  refine ⟨by decide, ?_, ⟨by decide, ?_, ⟨by decide, ?_, True.intro⟩⟩⟩
  · intro b hb
    cases hb with
    | head => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    | tail _ hb2 =>
      cases hb2 with
      | head => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      | tail _ hb3 => nomatch hb3
  · intro b hb
    cases hb with
    | head => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    | tail _ hb2 => nomatch hb2
  · intro _ h; nomatch h

theorem demoThreeNetChannel_synthesized_clean :
    let out := compileTaggedNetlistToGds "SKY130_LIB".toList "CHAN3".toList
      sky130ChannelGrid demoThreeNetChannel
    out.tracks.length = 2 ∧
    out.vias.length = 6 ∧
    lvsMultiLayerClean out.rects out.vias = true ∧
    parseGdsiiBytes (compileLayoutToGdsiiBytes out.gdsLib) = some out.gdsLib := by
  have hMain := compileTaggedNetlistToGds_lvsClean_and_gdsii_roundtrip
    "SKY130_LIB".toList "CHAN3".toList
    sky130ChannelGrid sky130ChannelGrid_valid
    demoThreeNetChannel demoThreeNetChannel_valid
  exact ⟨rfl, rfl, hMain.1, hMain.2.2.2.2.2⟩


/-! ## Part 5: G8 Multiplicity Conservation & G6 Deduplicated Zero-Length Geometry -/

/-- Exact occurrence count of `iv` in `xs` (by decidable equality on `TaggedInterval`). -/
def countTagged (iv : TaggedInterval) (xs : List TaggedInterval) : Nat :=
  countTaggedPred (fun x => decide (x = iv)) xs

private theorem foldl_countTaggedPred_eq (p : TaggedInterval → Bool) :
    ∀ (tracks : List (List TaggedInterval)) (init : Nat),
      tracks.foldl (fun acc tr => acc + countTaggedPred p tr) init =
        init + countTaggedPredTracks p tracks
  | [], init => (Nat.add_zero init).symm
  | tr :: rest, init => by
    dsimp only [List.foldl, countTaggedPredTracks]
    rw [foldl_countTaggedPred_eq p rest (init + countTaggedPred p tr),
        Nat.add_assoc]

/-- **G8 (`assignTaggedLeftEdgeTracks_multiplicity_preserved`)**:
    For every `dMin`, input list `ivs`, and interval `iv`, the total number of
    occurrences of `iv` across all assigned tracks equals its exact input
    multiplicity `countTagged iv ivs`. -/
theorem assignTaggedLeftEdgeTracks_multiplicity_preserved
    (dMin : Nat) (ivs : List TaggedInterval) (iv : TaggedInterval) :
    (assignTaggedLeftEdgeTracks dMin ivs).foldl
      (fun acc tr => acc + countTagged iv tr) 0 = countTagged iv ivs := by
  unfold countTagged
  rw [foldl_countTaggedPred_eq (fun x => decide (x = iv))
        (assignTaggedLeftEdgeTracks dMin ivs) 0,
      Nat.zero_add,
      countTaggedPredTracks_assignLeftEdge]

/-- Constructive duplicate-free list predicate (`0` axioms). -/
def VfgNoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ VfgNoDup xs

theorem shared_64_vfg_nodup_append {α : Type} :
    ∀ {xs ys : List α},
      VfgNoDup xs → VfgNoDup ys →
      (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) →
      VfgNoDup (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, ⟨hx, hxs⟩, hys, hcross => by
    refine ⟨?_, shared_64_vfg_nodup_append hxs hys (fun a ha b hb => hcross a (List.Mem.tail _ ha) b hb)⟩
    intro y hy
    cases vfg_mem_append_iff.mp hy with
    | inl h1 => exact hx y h1
    | inr h2 => exact hcross x (List.Mem.head _) y h2

/-- **G6**: Deduplicated track rectangle emission (emits 1 stub when `iv.xLo == iv.xHi`). -/
def emitTrackRectsDedup (grid : ChannelGridSpec) (trIdx : Nat) :
    List TaggedInterval → List PlacedRect
  | [] => []
  | iv :: rest =>
    if iv.xLo == iv.xHi then
      mkStubL grid trIdx iv :: mkTrunkM2 grid trIdx iv :: emitTrackRectsDedup grid trIdx rest
    else
      mkStubL grid trIdx iv :: mkTrunkM2 grid trIdx iv :: mkStubR grid trIdx iv ::
        emitTrackRectsDedup grid trIdx rest

/-- **G6**: Deduplicated track via emission (emits 1 via when `iv.xLo == iv.xHi`). -/
def emitTrackViasDedup (grid : ChannelGridSpec) (trIdx : Nat) :
    List TaggedInterval → List PlacedVia
  | [] => []
  | iv :: rest =>
    if iv.xLo == iv.xHi then
      mkViaL grid trIdx iv :: emitTrackViasDedup grid trIdx rest
    else
      mkViaL grid trIdx iv :: mkViaR grid trIdx iv :: emitTrackViasDedup grid trIdx rest

/-- Deduplicated rectangle emission across all tracks. -/
def emitAllTracksRectsDedup (grid : ChannelGridSpec) :
    Nat → List (List TaggedInterval) → List PlacedRect
  | _, [] => []
  | trIdx, tr :: rest =>
    emitTrackRectsDedup grid trIdx tr ++ emitAllTracksRectsDedup grid (trIdx + 1) rest

/-- Deduplicated via emission across all tracks. -/
def emitAllTracksViasDedup (grid : ChannelGridSpec) :
    Nat → List (List TaggedInterval) → List PlacedVia
  | _, [] => []
  | trIdx, tr :: rest =>
    emitTrackViasDedup grid trIdx tr ++ emitAllTracksViasDedup grid (trIdx + 1) rest

private theorem mem_emitTrackRectsDedup_imp (grid : ChannelGridSpec) (trIdx : Nat) (r : PlacedRect) :
    ∀ {tr : List TaggedInterval},
      r ∈ emitTrackRectsDedup grid trIdx tr →
        ∃ iv ∈ tr,
          r = mkStubL grid trIdx iv ∨ r = mkTrunkM2 grid trIdx iv ∨ r = mkStubR grid trIdx iv
  | [], h => nomatch h
  | iv :: rest, hr => by
    dsimp only [emitTrackRectsDedup] at hr
    cases hbeq : (iv.xLo == iv.xHi) with
    | true =>
      rw [hbeq, if_pos rfl] at hr
      cases hr with
      | head => exact ⟨iv, List.Mem.head _, Or.inl rfl⟩
      | tail _ hr1 =>
        cases hr1 with
        | head => exact ⟨iv, List.Mem.head _, Or.inr (Or.inl rfl)⟩
        | tail _ hr2 =>
          obtain ⟨iv', hiv', hk⟩ := mem_emitTrackRectsDedup_imp grid trIdx r hr2
          exact ⟨iv', List.Mem.tail _ hiv', hk⟩
    | false =>
      rw [hbeq, if_neg Bool.false_ne_true] at hr
      cases hr with
      | head => exact ⟨iv, List.Mem.head _, Or.inl rfl⟩
      | tail _ hr1 =>
        cases hr1 with
        | head => exact ⟨iv, List.Mem.head _, Or.inr (Or.inl rfl)⟩
        | tail _ hr2 =>
          cases hr2 with
          | head => exact ⟨iv, List.Mem.head _, Or.inr (Or.inr rfl)⟩
          | tail _ hr3 =>
            obtain ⟨iv', hiv', hk⟩ := mem_emitTrackRectsDedup_imp grid trIdx r hr3
            exact ⟨iv', List.Mem.tail _ hiv', hk⟩

private theorem mem_emitTrackViasDedup_imp (grid : ChannelGridSpec) (trIdx : Nat) (v : PlacedVia) :
    ∀ {tr : List TaggedInterval},
      v ∈ emitTrackViasDedup grid trIdx tr →
        ∃ iv ∈ tr, v = mkViaL grid trIdx iv ∨ v = mkViaR grid trIdx iv
  | [], h => nomatch h
  | iv :: rest, hv => by
    dsimp only [emitTrackViasDedup] at hv
    cases hbeq : (iv.xLo == iv.xHi) with
    | true =>
      rw [hbeq, if_pos rfl] at hv
      cases hv with
      | head => exact ⟨iv, List.Mem.head _, Or.inl rfl⟩
      | tail _ hv1 =>
        obtain ⟨iv', hiv', hk⟩ := mem_emitTrackViasDedup_imp grid trIdx v hv1
        exact ⟨iv', List.Mem.tail _ hiv', hk⟩
    | false =>
      rw [hbeq, if_neg Bool.false_ne_true] at hv
      cases hv with
      | head => exact ⟨iv, List.Mem.head _, Or.inl rfl⟩
      | tail _ hv1 =>
        cases hv1 with
        | head => exact ⟨iv, List.Mem.head _, Or.inr rfl⟩
        | tail _ hv2 =>
          obtain ⟨iv', hiv', hk⟩ := mem_emitTrackViasDedup_imp grid trIdx v hv2
          exact ⟨iv', List.Mem.tail _ hiv', hk⟩

private theorem emitTrackRectsDedup_nodup_of_distinct
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid) :
    ∀ (tr : List TaggedInterval) (trIdx : Nat),
      (∀ (a b : TaggedInterval), a ∈ tr → b ∈ tr → a.netId = b.netId → a = b) →
      VfgNoDup tr →
      VfgNoDup (emitTrackRectsDedup grid trIdx tr)
  | [], _, _, _ => True.intro
  | iv :: rest, trIdx, hUniq, ⟨hNoHead, hNoRest⟩ => by
    have hrest := emitTrackRectsDedup_nodup_of_distinct grid hg rest trIdx
      (fun a b ha hb => hUniq a b (List.Mem.tail _ ha) (List.Mem.tail _ hb)) hNoRest
    have hDiffFromRest : ∀ (r : PlacedRect), r.netId = iv.netId →
        ∀ q ∈ emitTrackRectsDedup grid trIdx rest, r ≠ q := by
      intro r hrId q hq heq
      obtain ⟨iv', hiv', hqk⟩ := mem_emitTrackRectsDedup_imp grid trIdx q hq
      have hqId := rect_netId_of_kind grid trIdx iv' q hqk
      have hivEq : iv = iv' := hUniq iv iv' (List.Mem.head _) (List.Mem.tail _ hiv')
        (hrId.symm.trans ((congrArg PlacedRect.netId heq).trans hqId))
      exact hNoHead iv' hiv' hivEq
    dsimp only [emitTrackRectsDedup]
    cases hbeq : (iv.xLo == iv.xHi) with
    | true =>
      rw [if_pos rfl]
      refine ⟨?_, ?_, hrest⟩
      · intro y hy
        cases hy with
        | head => exact fun heq => hg.layers_distinct (congrArg PlacedRect.layer heq)
        | tail _ htl => exact hDiffFromRest _ rfl y htl
      · intro y hy; exact hDiffFromRest _ rfl y hy
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hxNe : iv.xLo ≠ iv.xHi := fun heq => by
        rw [heq, vfg_nat_beq_refl] at hbeq; cases hbeq
      have hposP : 0 < grid.colPitchX := Nat.lt_trans hg.wWire_pos hg.pitchX_clear
      have hsL_ne_sR : mkStubL grid trIdx iv ≠ mkStubR grid trIdx iv := fun heq =>
        hxNe (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP (congrArg PlacedRect.xLo heq))
      refine ⟨?_, ?_, ?_, hrest⟩
      · intro y hy
        cases hy with
        | head => exact fun heq => hg.layers_distinct (congrArg PlacedRect.layer heq)
        | tail _ hy1 =>
          cases hy1 with
          | head => exact hsL_ne_sR
          | tail _ hy2 => exact hDiffFromRest _ rfl y hy2
      · intro y hy
        cases hy with
        | head => exact fun heq => hg.layers_distinct (congrArg PlacedRect.layer heq).symm
        | tail _ hy1 => exact hDiffFromRest _ rfl y hy1
      · intro y hy; exact hDiffFromRest _ rfl y hy

private theorem emitTrackViasDedup_nodup_of_pins
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid) :
    ∀ (tr : List TaggedInterval) (trIdx : Nat),
      (∀ (a b : TaggedInterval), a ∈ tr → b ∈ tr → a ≠ b → TaggedPinsDisjoint a b) →
      VfgNoDup tr →
      VfgNoDup (emitTrackViasDedup grid trIdx tr)
  | [], _, _, _ => True.intro
  | iv :: rest, trIdx, hPins, ⟨hNoHead, hNoRest⟩ => by
    have hrest := emitTrackViasDedup_nodup_of_pins grid hg rest trIdx
      (fun a b ha hb => hPins a b (List.Mem.tail _ ha) (List.Mem.tail _ hb)) hNoRest
    have hposP : 0 < grid.colPitchX := Nat.lt_trans hg.wWire_pos hg.pitchX_clear
    have hDiffFromRest : ∀ (v : PlacedVia), (v = mkViaL grid trIdx iv ∨ v = mkViaR grid trIdx iv) →
        ∀ w ∈ emitTrackViasDedup grid trIdx rest, v ≠ w := by
      intro v hv w hw heq
      obtain ⟨iv', hiv', hwk⟩ := mem_emitTrackViasDedup_imp grid trIdx w hw
      have hDisj := hPins iv iv' (List.Mem.head _) (List.Mem.tail _ hiv') (hNoHead iv' hiv')
      have hxEq : v.x = w.x := congrArg PlacedVia.x heq
      cases hv with
      | inl hvL =>
        rw [hvL] at hxEq
        cases hwk with
        | inl hwL =>
          rw [hwL] at hxEq
          exact hDisj.2.1 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)
        | inr hwR =>
          rw [hwR] at hxEq
          exact hDisj.2.2.1 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)
      | inr hvR =>
        rw [hvR] at hxEq
        cases hwk with
        | inl hwL =>
          rw [hwL] at hxEq
          exact hDisj.2.2.2.1 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)
        | inr hwR =>
          rw [hwR] at hxEq
          exact hDisj.2.2.2.2 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)
    dsimp only [emitTrackViasDedup]
    cases hbeq : (iv.xLo == iv.xHi) with
    | true =>
      rw [if_pos rfl]
      refine ⟨fun w hw => hDiffFromRest _ (Or.inl rfl) w hw, hrest⟩
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hxNe : iv.xLo ≠ iv.xHi := fun heq => by
        rw [heq, vfg_nat_beq_refl] at hbeq; cases hbeq
      have hvL_ne_vR : mkViaL grid trIdx iv ≠ mkViaR grid trIdx iv := fun heq =>
        hxNe (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP (congrArg PlacedVia.x heq))
      refine ⟨?_, fun w hw => hDiffFromRest _ (Or.inr rfl) w hw, hrest⟩
      intro w hw
      cases hw with
      | head => exact hvL_ne_vR
      | tail _ htl => exact hDiffFromRest _ (Or.inl rfl) w htl

private theorem countTaggedPredTracks_le_one_of_list_le_one (p : TaggedInterval → Bool)
    (dMin : Nat) (ivs : List TaggedInterval) (hle : countTaggedPred p ivs ≤ 1) :
    countTaggedPredTracks p (assignTaggedLeftEdgeTracks dMin ivs) ≤ 1 := by
  rw [countTaggedPredTracks_assignLeftEdge]
  exact hle

private theorem nodup_of_count_le_one :
    ∀ {tracks : List (List TaggedInterval)},
      (∀ iv : TaggedInterval, countTaggedPredTracks (fun x => decide (x = iv)) tracks ≤ 1) →
      ∀ tr ∈ tracks, VfgNoDup tr
  | [], _, _, h => nomatch h
  | tr :: rest, hAll, tr', hmem => by
    cases hmem with
    | head =>
      have hTr : ∀ xs : List TaggedInterval,
          (∀ iv : TaggedInterval, countTaggedPred (fun x => decide (x = iv)) xs ≤ 1) →
          VfgNoDup xs := by
        intro xs
        induction xs with
        | nil => intros; exact True.intro
        | cons x tl ih =>
          intro hle
          refine ⟨?_, ih (fun iv => Nat.le_trans (Nat.le_add_left _ _) (hle iv))⟩
          intro y hy heq
          subst heq
          have hx := hle x
          dsimp only [countTaggedPred] at hx
          have hself : decide (x = x) = true := decide_eq_true rfl
          rw [hself, if_pos rfl] at hx
          have hpos := countTaggedPred_pos_of_mem (fun z => decide (z = x)) hy hself
          exact Nat.not_lt_of_ge hx (Nat.add_le_add_left hpos 1)
      exact hTr tr (fun iv => Nat.le_trans (Nat.le_add_right _ _) (hAll iv))
    | tail _ htl =>
      exact nodup_of_count_le_one
        (fun iv => Nat.le_trans (Nat.le_add_left _ _) (hAll iv)) tr' htl

private theorem validTaggedNetlist_count_iv_le_one (iv : TaggedInterval)
    (ivs : List TaggedInterval) (hnet : ValidTaggedChannelNetlist ivs) :
    countTaggedPred (fun x => decide (x = iv)) ivs ≤ 1 := by
  have hLeNet : ∀ xs : List TaggedInterval,
      countTaggedPred (fun x => decide (x = iv)) xs ≤
      countTaggedPred (fun x => x.netId == iv.netId) xs := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x rest ih =>
      dsimp only [countTaggedPred]
      cases hx : decide (x = iv) with
      | false =>
        rw [if_neg Bool.false_ne_true, Nat.zero_add]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      | true =>
        have hEq : x = iv := of_decide_eq_true hx
        rw [if_pos rfl, hEq, vfg_nat_beq_refl iv.netId, if_pos rfl]
        exact Nat.add_le_add_left ih 1
  exact Nat.le_trans (hLeNet ivs) (validTaggedNetlist_count_netId_le_one iv.netId hnet)

private theorem emitAllTracksRectsDedup_nodup_aux
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid) :
    ∀ (base : Nat) (tracks : List (List TaggedInterval)),
      (∀ nid : Nat, countTaggedPredTracks (fun x => x.netId == nid) tracks ≤ 1) →
      (∀ iv : TaggedInterval, countTaggedPredTracks (fun x => decide (x = iv)) tracks ≤ 1) →
      VfgNoDup (emitAllTracksRectsDedup grid base tracks)
  | _, [], _, _ => True.intro
  | base, tr :: rest, hNetLe, hIvLe => by
    dsimp only [emitAllTracksRectsDedup]
    have hHeadNoDup : VfgNoDup (emitTrackRectsDedup grid base tr) :=
      emitTrackRectsDedup_nodup_of_distinct grid hg tr base
        (fun a b ha hb heq =>
          countTaggedPred_le_one_unique (fun x => x.netId == a.netId)
            (Nat.le_trans (Nat.le_add_right _ _) (hNetLe a.netId))
            ha hb (vfg_nat_beq_refl a.netId)
            (by show (b.netId == a.netId) = true; rw [← heq]; exact vfg_nat_beq_refl a.netId))
        (nodup_of_count_le_one hIvLe tr (List.Mem.head _))
    have hTailNoDup : VfgNoDup (emitAllTracksRectsDedup grid (base + 1) rest) :=
      emitAllTracksRectsDedup_nodup_aux grid hg (base + 1) rest
        (fun nid => Nat.le_trans (Nat.le_add_left _ _) (hNetLe nid))
        (fun iv => Nat.le_trans (Nat.le_add_left _ _) (hIvLe iv))
    have hMemAll : ∀ (b0 : Nat) (ts : List (List TaggedInterval)) (q : PlacedRect),
        q ∈ emitAllTracksRectsDedup grid b0 ts →
          ∃ trIdx tr' iv', tr' ∈ ts ∧
            (q = mkStubL grid trIdx iv' ∨ q = mkTrunkM2 grid trIdx iv' ∨ q = mkStubR grid trIdx iv') ∧
            iv' ∈ tr' := by
      intro b0 ts
      induction ts generalizing b0 with
      | nil => intro _ h; nomatch h
      | cons hd tl ih =>
        intro q hq
        cases vfg_mem_append_iff.mp hq with
        | inl h1 =>
          obtain ⟨iv', hiv', hk⟩ := mem_emitTrackRectsDedup_imp grid b0 q h1
          exact ⟨b0, hd, iv', List.Mem.head _, hk, hiv'⟩
        | inr h2 =>
          obtain ⟨idx, tr', iv', htr', hk, hiv'⟩ := ih (b0 + 1) q h2
          exact ⟨idx, tr', iv', List.Mem.tail _ htr', hk, hiv'⟩
    refine _root_.AxiomaticCircuits.VerifiedFoundry.shared_64_vfg_nodup_append hHeadNoDup hTailNoDup ?_
    intro x hx y hy heq
    obtain ⟨iva, hiva, hxa⟩ := mem_emitTrackRectsDedup_imp grid base x hx
    obtain ⟨idxb, trb, ivb, htrb, hyb, hivb⟩ := hMemAll (base + 1) rest y hy
    have hSameId : iva.netId = ivb.netId :=
      (rect_netId_of_kind grid base iva x hxa).symm.trans
        ((congrArg PlacedRect.netId heq).trans (rect_netId_of_kind grid idxb ivb y hyb))
    have hp1 := countTaggedPred_pos_of_mem (fun z => z.netId == iva.netId) hiva (vfg_nat_beq_refl iva.netId)
    have hp2 := countTaggedPredTracks_pos_of_mem (fun z => z.netId == iva.netId) htrb hivb
      (by show (ivb.netId == iva.netId) = true; rw [← hSameId]; exact vfg_nat_beq_refl iva.netId)
    have hle := hNetLe iva.netId
    dsimp only [countTaggedPredTracks] at hle
    exact Nat.not_lt_of_ge hle (Nat.add_le_add hp1 hp2)

private theorem emitAllTracksViasDedup_nodup_aux
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid) :
    ∀ (base : Nat) (tracks : List (List TaggedInterval)),
      (∀ (a b : TaggedInterval),
        (∃ ta ∈ tracks, a ∈ ta) → (∃ tb ∈ tracks, b ∈ tb) → a ≠ b → TaggedPinsDisjoint a b) →
      (∀ iv : TaggedInterval, countTaggedPredTracks (fun x => decide (x = iv)) tracks ≤ 1) →
      VfgNoDup (emitAllTracksViasDedup grid base tracks)
  | _, [], _, _ => True.intro
  | base, tr :: rest, hPins, hIvLe => by
    dsimp only [emitAllTracksViasDedup]
    have hposP : 0 < grid.colPitchX := Nat.lt_trans hg.wWire_pos hg.pitchX_clear
    have hHeadNoDup : VfgNoDup (emitTrackViasDedup grid base tr) :=
      emitTrackViasDedup_nodup_of_pins grid hg tr base
        (fun a b ha hb hne => hPins a b ⟨tr, List.Mem.head _, ha⟩ ⟨tr, List.Mem.head _, hb⟩ hne)
        (nodup_of_count_le_one hIvLe tr (List.Mem.head _))
    have hTailNoDup : VfgNoDup (emitAllTracksViasDedup grid (base + 1) rest) :=
      emitAllTracksViasDedup_nodup_aux grid hg (base + 1) rest
        (fun a b ⟨ta, hta, ha⟩ ⟨tb, htb, hb⟩ hne =>
          hPins a b ⟨ta, List.Mem.tail _ hta, ha⟩ ⟨tb, List.Mem.tail _ htb, hb⟩ hne)
        (fun iv => Nat.le_trans (Nat.le_add_left _ _) (hIvLe iv))
    have hMemAll : ∀ (b0 : Nat) (ts : List (List TaggedInterval)) (w : PlacedVia),
        w ∈ emitAllTracksViasDedup grid b0 ts →
          ∃ trIdx tr' iv', tr' ∈ ts ∧
            (w = mkViaL grid trIdx iv' ∨ w = mkViaR grid trIdx iv') ∧
            iv' ∈ tr' := by
      intro b0 ts
      induction ts generalizing b0 with
      | nil => intro _ h; nomatch h
      | cons hd tl ih =>
        intro w hw
        cases vfg_mem_append_iff.mp hw with
        | inl h1 =>
          obtain ⟨iv', hiv', hk⟩ := mem_emitTrackViasDedup_imp grid b0 w h1
          exact ⟨b0, hd, iv', List.Mem.head _, hk, hiv'⟩
        | inr h2 =>
          obtain ⟨idx, tr', iv', htr', hk, hiv'⟩ := ih (b0 + 1) w h2
          exact ⟨idx, tr', iv', List.Mem.tail _ htr', hk, hiv'⟩
    refine _root_.AxiomaticCircuits.VerifiedFoundry.shared_64_vfg_nodup_append hHeadNoDup hTailNoDup ?_
    intro x hx y hy heq
    obtain ⟨iva, hiva, hxa⟩ := mem_emitTrackViasDedup_imp grid base x hx
    obtain ⟨idxb, trb, ivb, htrb, hyb, hivb⟩ := hMemAll (base + 1) rest y hy
    have hIvsNe : iva ≠ ivb := fun e => by
      subst e
      have hself : decide (iva = iva) = true := decide_eq_true rfl
      have hp1 := countTaggedPred_pos_of_mem (fun z => decide (z = iva)) hiva hself
      have hp2 := countTaggedPredTracks_pos_of_mem (fun z => decide (z = iva)) htrb hivb hself
      have hle := hIvLe iva
      dsimp only [countTaggedPredTracks] at hle
      exact Nat.not_lt_of_ge hle (Nat.add_le_add hp1 hp2)
    have hDisj := hPins iva ivb ⟨tr, List.Mem.head _, hiva⟩ ⟨trb, List.Mem.tail _ htrb, hivb⟩ hIvsNe
    have hxEq : x.x = y.x := congrArg PlacedVia.x heq
    cases hxa with
    | inl hL =>
      rw [hL] at hxEq
      cases hyb with
      | inl hL2 => rw [hL2] at hxEq; exact hDisj.2.1 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)
      | inr hR2 => rw [hR2] at hxEq; exact hDisj.2.2.1 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)
    | inr hR =>
      rw [hR] at hxEq
      cases hyb with
      | inl hL2 => rw [hL2] at hxEq; exact hDisj.2.2.2.1 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)
      | inr hR2 => rw [hR2] at hxEq; exact hDisj.2.2.2.2 (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposP hxEq)

/-- **G6 (`compileTaggedNetlistToGdsDedup_nodup`)**:
    Deduplicated geometry emission guarantees pairwise distinct `PlacedRect`s and `PlacedVia`s
    even when zero-length intervals `iv.xLo = iv.xHi` are present. -/
theorem compileTaggedNetlistToGdsDedup_nodup
    (grid : ChannelGridSpec) (hg : ValidChannelGrid grid)
    (ivs : List TaggedInterval) (hnet : ValidTaggedChannelNetlist ivs) :
    let tracks := assignTaggedLeftEdgeTracks grid.dMinCols ivs
    VfgNoDup (emitAllTracksRectsDedup grid 0 tracks) ∧
    VfgNoDup (emitAllTracksViasDedup grid 0 tracks) := by
  let tracks := assignTaggedLeftEdgeTracks grid.dMinCols ivs
  have hNetLe : ∀ nid : Nat, countTaggedPredTracks (fun x => x.netId == nid) tracks ≤ 1 :=
    fun nid => countTaggedPredTracks_le_one_of_list_le_one _ grid.dMinCols ivs
      (validTaggedNetlist_count_netId_le_one nid hnet)
  have hIvLe : ∀ iv : TaggedInterval,
      countTaggedPredTracks (fun x => decide (x = iv)) tracks ≤ 1 :=
    fun iv => countTaggedPredTracks_le_one_of_list_le_one _ grid.dMinCols ivs
      (validTaggedNetlist_count_iv_le_one iv ivs hnet)
  have hPins : ∀ (a b : TaggedInterval),
      (∃ ta ∈ tracks, a ∈ ta) → (∃ tb ∈ tracks, b ∈ tb) → a ≠ b → TaggedPinsDisjoint a b := by
    intro a b ha hb hne
    have haIn := (assignTaggedLeftEdgeTracks_mem_iff grid.dMinCols ivs a).mp ha
    have hbIn := (assignTaggedLeftEdgeTracks_mem_iff grid.dMinCols ivs b).mp hb
    have hIdNe : a.netId ≠ b.netId := fun e => by
      have heq := countTaggedPred_le_one_unique (fun x => x.netId == a.netId)
        (validTaggedNetlist_count_netId_le_one a.netId hnet)
        haIn hbIn (vfg_nat_beq_refl a.netId)
        (by show (b.netId == a.netId) = true; rw [← e]; exact vfg_nat_beq_refl a.netId)
      exact hne heq
    exact validTaggedNetlist_disjoint_of_ne hnet haIn hbIn hIdNe
  exact ⟨emitAllTracksRectsDedup_nodup_aux grid hg 0 tracks hNetLe hIvLe,
         emitAllTracksViasDedup_nodup_aux grid hg 0 tracks hPins hIvLe⟩

/-! ## Part 6: G3 Positive-Spacing SKY130 DRC, Centered Via-Cut & 4-Sided Enclosure -/

/-- Full DRC-aware foundry 2-layer channel grid specification including positive minimum
    spacing rules, finite-area via-cut layer/size, and 4-sided metal enclosure requirements. -/
structure DrcChannelGridSpec where
  layerM1     : Nat
  layerM2     : Nat
  layerViaCut : Nat
  datatype    : Nat
  colPitchX   : Nat
  trkPitchY   : Nat
  yBase       : Nat
  wWire       : Nat
  minSpaceM1  : Nat
  minSpaceM2  : Nat
  minSpaceVia : Nat
  viaCutSize  : Nat
  viaEncM1    : Nat
  viaEncM2    : Nat
  dMinCols    : Nat
deriving Repr, DecidableEq

/-- Global minimum spacing across `M1`, `M2`, and `viaCut`. -/
def minDrcSpace (grid : DrcChannelGridSpec) : Nat :=
  let m12 := if Nat.ble grid.minSpaceM1 grid.minSpaceM2 then grid.minSpaceM1 else grid.minSpaceM2
  if Nat.ble m12 grid.minSpaceVia then m12 else grid.minSpaceVia

private theorem minDrcSpace_le_m1 (grid : DrcChannelGridSpec) :
    minDrcSpace grid ≤ grid.minSpaceM1 := by
  unfold minDrcSpace
  cases h12 : Nat.ble grid.minSpaceM1 grid.minSpaceM2 with
  | true =>
    dsimp only
    rw [if_pos rfl]
    cases h3 : Nat.ble grid.minSpaceM1 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact Nat.le_refl _
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases Nat.lt_or_ge grid.minSpaceVia grid.minSpaceM1 with
      | inl hlt => exact Nat.le_of_lt hlt
      | inr hge => rw [Nat.ble_eq_true_of_le hge] at h3; cases h3
  | false =>
    dsimp only
    rw [if_neg Bool.false_ne_true]
    have hm2_le_m1 : grid.minSpaceM2 ≤ grid.minSpaceM1 := by
      cases Nat.lt_or_ge grid.minSpaceM2 grid.minSpaceM1 with
      | inl hlt => exact Nat.le_of_lt hlt
      | inr hge => rw [Nat.ble_eq_true_of_le hge] at h12; cases h12
    cases h3 : Nat.ble grid.minSpaceM2 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact hm2_le_m1
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hvia_le_m2 : grid.minSpaceVia ≤ grid.minSpaceM2 := by
        cases Nat.lt_or_ge grid.minSpaceVia grid.minSpaceM2 with
        | inl hlt => exact Nat.le_of_lt hlt
        | inr hge => rw [Nat.ble_eq_true_of_le hge] at h3; cases h3
      exact Nat.le_trans hvia_le_m2 hm2_le_m1

private theorem minDrcSpace_le_m2 (grid : DrcChannelGridSpec) :
    minDrcSpace grid ≤ grid.minSpaceM2 := by
  unfold minDrcSpace
  cases h12 : Nat.ble grid.minSpaceM1 grid.minSpaceM2 with
  | true =>
    dsimp only
    rw [if_pos rfl]
    have hm1_le_m2 := Nat.le_of_ble_eq_true h12
    cases h3 : Nat.ble grid.minSpaceM1 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact hm1_le_m2
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hvia_le_m1 : grid.minSpaceVia ≤ grid.minSpaceM1 := by
        cases Nat.lt_or_ge grid.minSpaceVia grid.minSpaceM1 with
        | inl hlt => exact Nat.le_of_lt hlt
        | inr hge => rw [Nat.ble_eq_true_of_le hge] at h3; cases h3
      exact Nat.le_trans hvia_le_m1 hm1_le_m2
  | false =>
    dsimp only
    rw [if_neg Bool.false_ne_true]
    cases h3 : Nat.ble grid.minSpaceM2 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact Nat.le_refl _
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases Nat.lt_or_ge grid.minSpaceVia grid.minSpaceM2 with
      | inl hlt => exact Nat.le_of_lt hlt
      | inr hge => rw [Nat.ble_eq_true_of_le hge] at h3; cases h3

private theorem minDrcSpace_le_via (grid : DrcChannelGridSpec) :
    minDrcSpace grid ≤ grid.minSpaceVia := by
  unfold minDrcSpace
  cases h12 : Nat.ble grid.minSpaceM1 grid.minSpaceM2 with
  | true =>
    dsimp only
    rw [if_pos rfl]
    cases h3 : Nat.ble grid.minSpaceM1 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact Nat.le_of_ble_eq_true h3
    | false => rw [if_neg Bool.false_ne_true]; exact Nat.le_refl _
  | false =>
    dsimp only
    rw [if_neg Bool.false_ne_true]
    cases h3 : Nat.ble grid.minSpaceM2 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact Nat.le_of_ble_eq_true h3
    | false => rw [if_neg Bool.false_ne_true]; exact Nat.le_refl _

/-- Centered offset `(wWire - viaCutSize) / 2` for finite-area `viaCut` placement. -/
def viaCutOffset (grid : DrcChannelGridSpec) : Nat :=
  (grid.wWire - grid.viaCutSize) / 2

/-- Well-formedness of a positive-spacing DRC channel grid with 15-bit signed GDSII
    `LAYER`/`DATATYPE` bounds (`< 32768`) and 4-sided via enclosure inequalities. -/
structure ValidDrcChannelGrid (grid : DrcChannelGridSpec) : Prop where
  m1_ne_m2          : grid.layerM1 ≠ grid.layerM2
  m1_ne_via         : grid.layerM1 ≠ grid.layerViaCut
  m2_ne_via         : grid.layerM2 ≠ grid.layerViaCut
  layerM1_bound     : grid.layerM1 < 32768
  layerM2_bound     : grid.layerM2 < 32768
  layerViaCut_bound : grid.layerViaCut < 32768
  datatype_bound    : grid.datatype < 32768
  dMin_pos          : 0 < grid.dMinCols
  wWire_pos         : 0 < grid.wWire
  minSpaceM1_pos    : 0 < grid.minSpaceM1
  minSpaceM2_pos    : 0 < grid.minSpaceM2
  minSpaceVia_pos   : 0 < grid.minSpaceVia
  viaCutSize_pos    : 0 < grid.viaCutSize
  pitchX_drc        : grid.wWire + grid.minSpaceM1 ≤ grid.colPitchX
  pitchY_drc        : grid.wWire + grid.minSpaceM2 ≤ grid.trkPitchY
  pitchY_m1_drc     : grid.wWire + grid.minSpaceM1 ≤ grid.trkPitchY
  viaSpace_x_drc    : grid.viaCutSize + grid.minSpaceVia ≤ grid.colPitchX
  viaSpace_y_drc    : grid.viaCutSize + grid.minSpaceVia ≤ grid.trkPitchY
  viaEncM1_drc      : grid.viaCutSize + 2 * grid.viaEncM1 ≤ grid.wWire
  viaEncM2_drc      : grid.viaCutSize + 2 * grid.viaEncM2 ≤ grid.wWire
  viaOff_encM1_lo   : grid.viaEncM1 ≤ viaCutOffset grid
  viaOff_encM1_hi   : viaCutOffset grid + grid.viaCutSize + grid.viaEncM1 ≤ grid.wWire
  viaOff_encM2_lo   : grid.viaEncM2 ≤ viaCutOffset grid
  viaOff_encM2_hi   : viaCutOffset grid + grid.viaCutSize + grid.viaEncM2 ≤ grid.wWire
  pitchX_i32_pos    : grid.colPitchX < 2147483648
  pitchY_i32_pos    : grid.trkPitchY < 2147483648
  yBase_i32         : grid.yBase < 2147483648

private theorem validDrcGrid_minSpace_pos (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) : 0 < minDrcSpace grid := by
  unfold minDrcSpace
  cases h12 : Nat.ble grid.minSpaceM1 grid.minSpaceM2 with
  | true =>
    dsimp only
    rw [if_pos rfl]
    cases h3 : Nat.ble grid.minSpaceM1 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact hg.minSpaceM1_pos
    | false => rw [if_neg Bool.false_ne_true]; exact hg.minSpaceVia_pos
  | false =>
    dsimp only
    rw [if_neg Bool.false_ne_true]
    cases h3 : Nat.ble grid.minSpaceM2 grid.minSpaceVia with
    | true => rw [if_pos rfl]; exact hg.minSpaceM2_pos
    | false => rw [if_neg Bool.false_ne_true]; exact hg.minSpaceVia_pos

/-- Concrete SKY130 full-DRC grid witness (`minSpace = 140 nm`, `viaCut = 150 nm`,
    `viaEnc = 55 nm`, `wWire = 260 nm`, `pitch = 400 nm`, `viaSpace = 170 nm`). -/
def sky130FullDrcChannelGrid : DrcChannelGridSpec where
  layerM1     := 68
  layerM2     := 69
  layerViaCut := 6801
  datatype    := 20
  colPitchX   := 400
  trkPitchY   := 400
  yBase       := 100
  wWire       := 260
  minSpaceM1  := 140
  minSpaceM2  := 140
  minSpaceVia := 170
  viaCutSize  := 150
  viaEncM1    := 55
  viaEncM2    := 55
  dMinCols    := 1

theorem sky130FullDrcChannelGrid_valid : ValidDrcChannelGrid sky130FullDrcChannelGrid where
  m1_ne_m2          := by decide
  m1_ne_via         := by decide
  m2_ne_via         := by decide
  layerM1_bound     := by decide
  layerM2_bound     := by decide
  layerViaCut_bound := by decide
  datatype_bound    := by decide
  dMin_pos          := Nat.succ_pos 0
  wWire_pos         := Nat.succ_pos 259
  minSpaceM1_pos    := Nat.succ_pos 139
  minSpaceM2_pos    := Nat.succ_pos 139
  minSpaceVia_pos   := Nat.succ_pos 169
  viaCutSize_pos    := Nat.succ_pos 149
  pitchX_drc        := by decide
  pitchY_drc        := by decide
  pitchY_m1_drc     := by decide
  viaSpace_x_drc    := by decide
  viaSpace_y_drc    := by decide
  viaEncM1_drc      := by decide
  viaEncM2_drc      := by decide
  viaOff_encM1_lo   := by decide
  viaOff_encM1_hi   := by decide
  viaOff_encM2_lo   := by decide
  viaOff_encM2_hi   := by decide
  pitchX_i32_pos    := by decide
  pitchY_i32_pos    := by decide
  yBase_i32         := by decide

/-- 4-sided metal enclosure predicate: `inner` sits inside `outer` with margin `≥ enc` on all 4 sides. -/
def rectEnclosedBy (inner outer : PlacedRect) (enc : Nat) : Prop :=
  outer.xLo + enc ≤ inner.xLo ∧
  inner.xHi + enc ≤ outer.xHi ∧
  outer.yLo + enc ≤ inner.yLo ∧
  inner.yHi + enc ≤ outer.yHi

/-- Centered finite-area `layerViaCut` rectangle placed inside an `M1`/`M2` intersection square. -/
def mkViaCutRect (grid : DrcChannelGridSpec) (netId xCol yTr : Nat) : PlacedRect :=
  let off := viaCutOffset grid
  let x := xCol * grid.colPitchX
  { layer    := grid.layerViaCut
    datatype := grid.datatype
    netId    := netId
    xLo      := x + off
    yLo      := yTr + off
    xHi      := x + off + grid.viaCutSize
    yHi      := yTr + off + grid.viaCutSize }

/-! ## Part 7: G2 Top/Bottom Shared-Column VCG Channel Routing & G4 Tag-Blind LVS -/

/-- Physical channel boundary where a terminal pin connects to an `M1` stub. -/
inductive PinBoundary where
  | top
  | bot
deriving Repr, DecidableEq

/-- A single terminal pin located at column `xCol` on boundary `side`. -/
structure BoundaryPin where
  xCol : Nat
  side : PinBoundary
deriving Repr, DecidableEq

/-- A multi-pin electrical net defined by its `netId` and list of boundary terminals. -/
structure BoundaryPinNet where
  netId : Nat
  pins  : List BoundaryPin
deriving Repr, DecidableEq

/-- Y-coordinate of a channel boundary (`yBase` for `.bot`, `yBase + (numTracks + 1) * trkPitchY` for `.top`). -/
def boundaryY (grid : DrcChannelGridSpec) (numTracks : Nat) : PinBoundary → Nat
  | .bot => grid.yBase
  | .top => grid.yBase + (numTracks + 1) * grid.trkPitchY

/-- Y-coordinate of track `trIdx`. -/
def trackY (grid : DrcChannelGridSpec) (trIdx : Nat) : Nat :=
  grid.yBase + (trIdx + 1) * grid.trkPitchY

/-- Minimum column coordinate among a list of pins. -/
def pinsMinCol : List BoundaryPin → Nat
  | [] => 0
  | [p] => p.xCol
  | p :: rest =>
    let m := pinsMinCol rest
    if Nat.ble p.xCol m then p.xCol else m

/-- Maximum column coordinate among a list of pins. -/
def pinsMaxCol : List BoundaryPin → Nat
  | [] => 0
  | [p] => p.xCol
  | p :: rest =>
    let m := pinsMaxCol rest
    if Nat.ble m p.xCol then p.xCol else m

private theorem pinsMinCol_le_mem :
    ∀ {ps : List BoundaryPin} {p : BoundaryPin}, p ∈ ps → pinsMinCol ps ≤ p.xCol
  | [], _, h => nomatch h
  | [_], _, List.Mem.head _ => Nat.le_refl _
  | [_], _, List.Mem.tail _ h => nomatch h
  | a :: b :: rest, p, hp => by
    dsimp only [pinsMinCol]
    cases hp with
    | head =>
      cases hble : Nat.ble a.xCol (pinsMinCol (b :: rest)) with
      | true => exact Nat.le_refl _
      | false =>
        cases Nat.lt_or_ge (pinsMinCol (b :: rest)) a.xCol with
        | inl hlt => exact Nat.le_of_lt hlt
        | inr hge => rw [Nat.ble_eq_true_of_le hge] at hble; cases hble
    | tail _ htl =>
      have ih := pinsMinCol_le_mem htl
      cases hble : Nat.ble a.xCol (pinsMinCol (b :: rest)) with
      | true => exact Nat.le_trans (Nat.le_of_ble_eq_true hble) ih
      | false => exact ih

private theorem mem_le_pinsMaxCol :
    ∀ {ps : List BoundaryPin} {p : BoundaryPin}, p ∈ ps → p.xCol ≤ pinsMaxCol ps
  | [], _, h => nomatch h
  | [_], _, List.Mem.head _ => Nat.le_refl _
  | [_], _, List.Mem.tail _ h => nomatch h
  | a :: b :: rest, p, hp => by
    dsimp only [pinsMaxCol]
    cases hp with
    | head =>
      cases hble : Nat.ble (pinsMaxCol (b :: rest)) a.xCol with
      | true => exact Nat.le_refl _
      | false =>
        cases Nat.lt_or_ge a.xCol (pinsMaxCol (b :: rest)) with
        | inl hlt => exact Nat.le_of_lt hlt
        | inr hge => rw [Nat.ble_eq_true_of_le hge] at hble; cases hble
    | tail _ htl =>
      have ih := mem_le_pinsMaxCol htl
      cases hble : Nat.ble (pinsMaxCol (b :: rest)) a.xCol with
      | true => exact Nat.le_trans ih (Nat.le_of_ble_eq_true hble)
      | false => exact ih

/-- Dogleg 2-segment splitter for cyclic VCG resolution: splits a multi-pin net at column
    `splitCol` into two sub-segments sharing `net.netId` joined at `(splitCol, .bot)` / `(splitCol, .top)`. -/
def doglegSplitNet (splitCol : Nat) (net : BoundaryPinNet) : List BoundaryPinNet :=
  let leftPins  := net.pins.filter (fun p => Nat.ble p.xCol splitCol)
  let rightPins := net.pins.filter (fun p => Nat.blt splitCol p.xCol)
  [ { netId := net.netId, pins := leftPins  ++ [{ xCol := splitCol, side := .bot }] },
    { netId := net.netId, pins := { xCol := splitCol, side := .top } :: rightPins } ]

/-- Synthesize the horizontal `M2` trunk for a multi-pin `BoundaryPinNet` on track `trIdx`. -/
def mkBoundaryTrunkM2 (grid : DrcChannelGridSpec) (trIdx : Nat) (net : BoundaryPinNet) : PlacedRect :=
  let yTr := trackY grid trIdx
  { layer    := grid.layerM2
    datatype := grid.datatype
    netId    := net.netId
    xLo      := pinsMinCol net.pins * grid.colPitchX
    yLo      := yTr
    xHi      := pinsMaxCol net.pins * grid.colPitchX + grid.wWire
    yHi      := yTr + grid.wWire }

/-- Synthesize the vertical `M1` stub for a single `BoundaryPin` on track `trIdx`.
    Bottom pins descend to `yBase`; top pins rise to `yTop + wWire`. -/
def mkBoundaryStubM1 (grid : DrcChannelGridSpec) (numTracks trIdx : Nat)
    (netId : Nat) (pin : BoundaryPin) : PlacedRect :=
  let x := pin.xCol * grid.colPitchX
  let yTr := trackY grid trIdx
  let yLo := match pin.side with | .bot => grid.yBase | .top => yTr
  let yHi := match pin.side with
    | .bot => yTr + grid.wWire
    | .top => boundaryY grid numTracks .top + grid.wWire
  { layer    := grid.layerM1
    datatype := grid.datatype
    netId    := netId
    xLo      := x
    yLo      := yLo
    xHi      := x + grid.wWire
    yHi      := yHi }

/-- Emit `M1` stub + centered `viaCut` for each pin in a `BoundaryPinNet`. -/
def emitBoundaryNetPinRects (grid : DrcChannelGridSpec) (numTracks trIdx netId : Nat) :
    List BoundaryPin → List PlacedRect
  | [] => []
  | p :: ps =>
    mkBoundaryStubM1 grid numTracks trIdx netId p ::
    mkViaCutRect grid netId p.xCol (trackY grid trIdx) ::
    emitBoundaryNetPinRects grid numTracks trIdx netId ps

/-- Emit all rectangles (`M2` trunk + per-pin `M1` stubs + centered `viaCut`s) for a boundary channel. -/
def emitBoundaryChannelRects (grid : DrcChannelGridSpec) (numTracks : Nat) :
    List (BoundaryPinNet × Nat) → List PlacedRect
  | [] => []
  | (net, trIdx) :: rest =>
    mkBoundaryTrunkM2 grid trIdx net ::
    emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins ++
    emitBoundaryChannelRects grid numTracks rest

/-- Constructive validity predicate for a top/bottom shared-column VCG multi-pin channel assignment. -/
def ValidBoundaryAssignment (grid : DrcChannelGridSpec) (numTracks : Nat)
    (assigned : List (BoundaryPinNet × Nat)) : Prop :=
  (∀ entry ∈ assigned,
    entry.1.pins ≠ [] ∧
    entry.2 < numTracks ∧
    VfgNoDup (entry.1.pins.map BoundaryPin.xCol)) ∧
  (∀ e1 ∈ assigned, ∀ e2 ∈ assigned, e1 ≠ e2 →
    e1.1.netId ≠ e2.1.netId ∧
    (e1.2 = e2.2 →
      rtl_intervalDisjoint grid.dMinCols
        (pinsMinCol e1.1.pins, pinsMaxCol e1.1.pins)
        (pinsMinCol e2.1.pins, pinsMaxCol e2.1.pins)) ∧
    (∀ p1 ∈ e1.1.pins, ∀ p2 ∈ e2.1.pins, p1.xCol = p2.xCol →
      (p1.side = .bot ∧ p2.side = .top ∧ e1.2 < e2.2) ∨
      (p1.side = .top ∧ p2.side = .bot ∧ e2.2 < e1.2))) ∧
  VfgNoDup assigned

private theorem vfg_gap_of_pitch_drc {c1 c2 pitch w sp : Nat}
    (hc : c1 < c2) (hp : w + sp ≤ pitch) :
    c1 * pitch + w + sp ≤ c2 * pitch := by
  have h1 : c1 * pitch + (w + sp) ≤ c1 * pitch + pitch := Nat.add_le_add_left hp _
  have h2 : c1 * pitch + pitch = (c1 + 1) * pitch := (vfgNatSuccMul c1 pitch).symm
  have h3 : (c1 + 1) * pitch ≤ c2 * pitch := Nat.mul_le_mul_right pitch hc
  rw [Nat.add_assoc]
  exact Nat.le_trans (h2 ▸ h1) h3

private theorem vfg_track_gap_of_pitch_drc {t1 t2 yBase pitch w sp : Nat}
    (ht : t1 < t2) (hp : w + sp ≤ pitch) :
    (yBase + (t1 + 1) * pitch + w) + sp ≤ yBase + (t2 + 1) * pitch := by
  have hsep : (t1 + 1) * pitch + w + sp ≤ (t2 + 1) * pitch :=
    vfg_gap_of_pitch_drc (Nat.succ_lt_succ ht) hp
  rw [Nat.add_assoc yBase ((t1 + 1) * pitch) w,
      Nat.add_assoc yBase ((t1 + 1) * pitch + w) sp]
  exact Nat.add_le_add_left hsep yBase

private theorem vfg_via_gap_of_pitch_drc {c1 c2 pitch off sz sp : Nat}
    (hc : c1 < c2) (hp : sz + sp ≤ pitch) :
    (c1 * pitch + off + sz) + sp ≤ c2 * pitch + off := by
  have h1 : c1 * pitch + sz + sp ≤ c2 * pitch := vfg_gap_of_pitch_drc hc hp
  have h2 : c1 * pitch + sz + sp + off ≤ c2 * pitch + off := Nat.add_le_add_right h1 off
  rw [Nat.add_assoc (c1 * pitch) off sz, Nat.add_comm off sz,
      ← Nat.add_assoc (c1 * pitch) sz off,
      Nat.add_assoc (c1 * pitch + sz) off sp, Nat.add_comm off sp,
      ← Nat.add_assoc (c1 * pitch + sz) sp off]
  exact h2


/- Zero-axiom replacements for Lean 4.15 Init lemmas that pull `propext`. -/





private theorem vfg_mod_two_add_two : ∀ (n : Nat), (n + 2) % 2 = n % 2
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h1 : ∀ k : Nat, (k + 2) % 2 = k % 2 := fun k => by
      rw [Nat.mod_eq]; rw [if_pos (⟨by decide, Nat.le_add_left 2 k⟩ : 0 < 2 ∧ 2 ≤ k + 2)]
      rw [show k + 2 - 2 = k by rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]]
    exact h1 (n + 2)

private theorem vfg_mod_two_add_four (n : Nat) : (n + 4) % 2 = n % 2 := by
  change ((n + 2) + 2) % 2 = n % 2
  rw [vfg_mod_two_add_two, vfg_mod_two_add_two]

private theorem vfg_mod_two_even_add : ∀ {a b : Nat}, a % 2 = 0 → b % 2 = 0 → (a + b) % 2 = 0
  | a, 0, ha, _ => ha
  | _, 1, _, hb => nomatch hb
  | a, b + 2, ha, hb => by
    rw [vfg_mod_two_add_two b] at hb
    rw [show a + (b + 2) = (a + b) + 2 from rfl, vfg_mod_two_add_two]
    exact vfg_mod_two_even_add ha hb

private theorem vfg_mod_two_odd_add_one : ∀ {n : Nat}, n % 2 = 1 → (n + 1) % 2 = 0
  | 0, h => nomatch h
  | 1, _ => rfl
  | n + 2, h => by
    rw [vfg_mod_two_add_two n] at h
    rw [show (n + 2) + 1 = (n + 1) + 2 by rw [Nat.add_assoc n 2 1, Nat.add_comm 2 1, ← Nat.add_assoc n 1 2],
        vfg_mod_two_add_two]
    exact vfg_mod_two_odd_add_one h

private theorem vfg_rectsSep_x_left {d : Nat} {a b : PlacedRect} (h : a.xHi + d ≤ b.xLo) :
    rectsSeparated d a b := by
  refine Or.inr (Or.inl ?_)
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : a.xHi < b.xLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    rw [if_pos hlt]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le (by rw [Nat.add_comm (k + 1) a.xHi]; exact h)

private theorem vfg_rectsSep_x_right {d : Nat} {a b : PlacedRect}
    (ha : a.xLo ≤ a.xHi) (hb : b.xLo ≤ b.xHi) (h : b.xHi + d ≤ a.xLo) :
    rectsSeparated d a b := by
  refine Or.inr (Or.inl ?_)
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt2 : b.xHi < a.xLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    have hnot1 : ¬ (a.xHi < b.xLo) :=
      Nat.not_lt_of_ge (Nat.le_trans hb (Nat.le_trans (Nat.le_of_lt hlt2) ha))
    rw [if_neg hnot1, if_pos hlt2]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le (by rw [Nat.add_comm (k + 1) b.xHi]; exact h)

private theorem vfg_rectsSep_y_left {d : Nat} {a b : PlacedRect} (h : a.yHi + d ≤ b.yLo) :
    rectsSeparated d a b := by
  refine Or.inr (Or.inr ?_)
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : a.yHi < b.yLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    rw [if_pos hlt]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le (by rw [Nat.add_comm (k + 1) a.yHi]; exact h)

private theorem vfg_rectsSep_y_right {d : Nat} {a b : PlacedRect}
    (ha : a.yLo ≤ a.yHi) (hb : b.yLo ≤ b.yHi) (h : b.yHi + d ≤ a.yLo) :
    rectsSeparated d a b := by
  refine Or.inr (Or.inr ?_)
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt2 : b.yHi < a.yLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    have hnot1 : ¬ (a.yHi < b.yLo) :=
      Nat.not_lt_of_ge (Nat.le_trans hb (Nat.le_trans (Nat.le_of_lt hlt2) ha))
    rw [if_neg hnot1, if_pos hlt2]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le (by rw [Nat.add_comm (k + 1) b.yHi]; exact h)

private theorem vfg_drcPairwise_append :
    ∀ {d : Nat} {xs ys : List PlacedRect},
      drcPairwiseClear d xs → drcPairwiseClear d ys →
      (∀ x ∈ xs, ∀ y ∈ ys, rectsSeparated d x y) →
      drcPairwiseClear d (xs ++ ys)
  | _, [], _, _, hys, _ => hys
  | d, x :: xs, ys, ⟨hx, hxs⟩, hys, hcross => by
    refine ⟨?_, vfg_drcPairwise_append hxs hys (fun a ha b hb => hcross a (List.Mem.tail _ ha) b hb)⟩
    intro q hq
    cases vfg_mem_append_iff.mp hq with
    | inl h1 => exact hx q h1
    | inr h2 => exact hcross x (List.Mem.head _) q h2

private theorem mem_emitBoundaryNetPinRects_iff (grid : DrcChannelGridSpec)
    (numTracks trIdx netId : Nat) (r : PlacedRect) :
    ∀ {ps : List BoundaryPin},
      r ∈ emitBoundaryNetPinRects grid numTracks trIdx netId ps ↔
        ∃ p ∈ ps,
          r = mkBoundaryStubM1 grid numTracks trIdx netId p ∨
          r = mkViaCutRect grid netId p.xCol (trackY grid trIdx)
  | [] => Iff.intro (fun h => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | p :: ps => by
    dsimp only [emitBoundaryNetPinRects]
    refine ⟨?_, ?_⟩
    · intro hr
      cases hr with
      | head => exact ⟨p, List.Mem.head _, Or.inl rfl⟩
      | tail _ hr1 =>
        cases hr1 with
        | head => exact ⟨p, List.Mem.head _, Or.inr rfl⟩
        | tail _ hr2 =>
          obtain ⟨p', hp', hk⟩ := (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx netId r).mp hr2
          exact ⟨p', List.Mem.tail _ hp', hk⟩
    · intro ⟨p', hp', hk⟩
      cases hp' with
      | head =>
        cases hk with
        | inl h1 => rw [h1]; exact List.Mem.head _
        | inr h2 => rw [h2]; exact List.Mem.tail _ (List.Mem.head _)
      | tail _ htl =>
        exact List.Mem.tail _ (List.Mem.tail _
          ((mem_emitBoundaryNetPinRects_iff grid numTracks trIdx netId r).mpr ⟨p', htl, hk⟩))

private theorem mem_emitBoundaryChannelRects_iff (grid : DrcChannelGridSpec)
    (numTracks : Nat) (r : PlacedRect) :
    ∀ {assigned : List (BoundaryPinNet × Nat)},
      r ∈ emitBoundaryChannelRects grid numTracks assigned ↔
        ∃ entry ∈ assigned,
          r = mkBoundaryTrunkM2 grid entry.2 entry.1 ∨
          ∃ p ∈ entry.1.pins,
            r = mkBoundaryStubM1 grid numTracks entry.2 entry.1.netId p ∨
            r = mkViaCutRect grid entry.1.netId p.xCol (trackY grid entry.2)
  | [] => Iff.intro (fun h => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | (net, trIdx) :: rest => by
    dsimp only [emitBoundaryChannelRects]
    refine ⟨?_, ?_⟩
    · intro hr
      cases hr with
      | head => exact ⟨(net, trIdx), List.Mem.head _, Or.inl rfl⟩
      | tail _ htl =>
        cases vfg_mem_append_iff.mp htl with
        | inl h1 =>
          obtain ⟨p, hp, hk⟩ :=
            (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx net.netId r).mp h1
          exact ⟨(net, trIdx), List.Mem.head _, Or.inr ⟨p, hp, hk⟩⟩
        | inr h2 =>
          obtain ⟨e, he, hk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks r).mp h2
          exact ⟨e, List.Mem.tail _ he, hk⟩
    · intro ⟨e, he, hk⟩
      cases he with
      | head =>
        cases hk with
        | inl ht => rw [ht]; exact List.Mem.head _
        | inr hp =>
          exact List.Mem.tail _ (vfg_mem_append_iff.mpr (Or.inl
            ((mem_emitBoundaryNetPinRects_iff grid numTracks trIdx net.netId r).mpr hp)))
      | tail _ htl =>
        exact List.Mem.tail _ (vfg_mem_append_iff.mpr (Or.inr
          ((mem_emitBoundaryChannelRects_iff grid numTracks r).mpr ⟨e, htl, hk⟩)))

private theorem boundaryStub_wf (grid : DrcChannelGridSpec) (numTracks trIdx netId : Nat)
    (ht : trIdx < numTracks) (p : BoundaryPin) :
    let s := mkBoundaryStubM1 grid numTracks trIdx netId p
    s.xLo ≤ s.xHi ∧ s.yLo ≤ s.yHi := by
  dsimp only [mkBoundaryStubM1]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  cases p.side with
  | bot =>
    dsimp only [trackY]
    exact Nat.le_trans (Nat.le_add_right grid.yBase _) (Nat.le_add_right _ _)
  | top =>
    dsimp only [trackY, boundaryY]
    have hmul : (trIdx + 1) * grid.trkPitchY ≤ (numTracks + 1) * grid.trkPitchY :=
      Nat.mul_le_mul_right grid.trkPitchY (Nat.succ_le_succ (Nat.le_of_lt ht))
    exact Nat.le_trans (Nat.add_le_add_left hmul grid.yBase) (Nat.le_add_right _ _)

private theorem boundaryVia_wf (grid : DrcChannelGridSpec) (netId xCol yTr : Nat) :
    let vc := mkViaCutRect grid netId xCol yTr
    vc.xLo ≤ vc.xHi ∧ vc.yLo ≤ vc.yHi :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private theorem boundaryTrunk_wf (grid : DrcChannelGridSpec) (trIdx : Nat)
    (net : BoundaryPinNet) (hne : net.pins ≠ []) :
    let t := mkBoundaryTrunkM2 grid trIdx net
    t.xLo ≤ t.xHi ∧ t.yLo ≤ t.yHi := by
  dsimp only [mkBoundaryTrunkM2]
  have hspan : pinsMinCol net.pins ≤ pinsMaxCol net.pins := by
    cases hps : net.pins with
    | nil => exact False.elim (hne hps)
    | cons p rest =>
      exact Nat.le_trans
        (pinsMinCol_le_mem (ps := p :: rest) (List.Mem.head _))
        (mem_le_pinsMaxCol (ps := p :: rest) (List.Mem.head _))
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right grid.colPitchX hspan) (Nat.le_add_right _ _),
         Nat.le_add_right _ _⟩

private theorem boundary_rects_sep_pair (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) (numTracks : Nat)
    {t1 t2 : Nat} {net1 net2 : BoundaryPinNet}
    (ht1 : t1 < numTracks) (ht2 : t2 < numTracks)
    (hne1 : net1.pins ≠ []) (hne2 : net2.pins ≠ [])
    (hSameTr : t1 = t2 →
      rtl_intervalDisjoint grid.dMinCols
        (pinsMinCol net1.pins, pinsMaxCol net1.pins)
        (pinsMinCol net2.pins, pinsMaxCol net2.pins))
    (hVcg : ∀ p1 ∈ net1.pins, ∀ p2 ∈ net2.pins, p1.xCol = p2.xCol →
      (p1.side = .bot ∧ p2.side = .top ∧ t1 < t2) ∨
      (p1.side = .top ∧ p2.side = .bot ∧ t2 < t1))
    {r q : PlacedRect}
    (hr : r = mkBoundaryTrunkM2 grid t1 net1 ∨
      ∃ p1 ∈ net1.pins, r = mkBoundaryStubM1 grid numTracks t1 net1.netId p1 ∨
        r = mkViaCutRect grid net1.netId p1.xCol (trackY grid t1))
    (hq : q = mkBoundaryTrunkM2 grid t2 net2 ∨
      ∃ p2 ∈ net2.pins, q = mkBoundaryStubM1 grid numTracks t2 net2.netId p2 ∨
        q = mkViaCutRect grid net2.netId p2.xCol (trackY grid t2)) :
    rectsSeparated (minDrcSpace grid) r q := by
  have hM1SepX : ∀ {c1 c2 : Nat}, c1 < c2 →
      c1 * grid.colPitchX + grid.wWire + minDrcSpace grid ≤ c2 * grid.colPitchX := fun hc =>
    Nat.le_trans (Nat.add_le_add_left (minDrcSpace_le_m1 grid) _)
      (vfg_gap_of_pitch_drc hc hg.pitchX_drc)
  have hM2SepY : ∀ {a b : Nat}, a < b →
      trackY grid a + grid.wWire + minDrcSpace grid ≤ trackY grid b := fun hab =>
    Nat.le_trans (Nat.add_le_add_left (minDrcSpace_le_m2 grid) _)
      (vfg_track_gap_of_pitch_drc hab hg.pitchY_drc)
  have hM1SepY : ∀ {a b : Nat}, a < b →
      trackY grid a + grid.wWire + minDrcSpace grid ≤ trackY grid b := fun hab =>
    Nat.le_trans (Nat.add_le_add_left (minDrcSpace_le_m1 grid) _)
      (vfg_track_gap_of_pitch_drc hab hg.pitchY_m1_drc)
  have hViaSepX : ∀ {c1 c2 : Nat}, c1 < c2 →
      c1 * grid.colPitchX + viaCutOffset grid + grid.viaCutSize + minDrcSpace grid ≤
        c2 * grid.colPitchX + viaCutOffset grid := fun hc =>
    Nat.le_trans (Nat.add_le_add_left (minDrcSpace_le_via grid) _)
      (vfg_via_gap_of_pitch_drc hc hg.viaSpace_x_drc)
  have hViaSepY : ∀ {a b : Nat}, a < b →
      trackY grid a + viaCutOffset grid + grid.viaCutSize + minDrcSpace grid ≤
        trackY grid b + viaCutOffset grid := fun {a b} hab => by
    have h1 := vfg_via_gap_of_pitch_drc (off := viaCutOffset grid)
      (Nat.succ_lt_succ hab) hg.viaSpace_y_drc
    have h2 : grid.yBase + ((a + 1) * grid.trkPitchY + viaCutOffset grid + grid.viaCutSize + grid.minSpaceVia) ≤
        grid.yBase + ((b + 1) * grid.trkPitchY + viaCutOffset grid) :=
      Nat.add_le_add_left h1 grid.yBase
    have h3 := Nat.le_trans
      (Nat.add_le_add_left (Nat.add_le_add_left (minDrcSpace_le_via grid)
        ((a + 1) * grid.trkPitchY + viaCutOffset grid + grid.viaCutSize)) grid.yBase) h2
    dsimp only [trackY]
    rw [Nat.add_assoc grid.yBase ((a + 1) * grid.trkPitchY) (viaCutOffset grid),
        Nat.add_assoc grid.yBase ((a + 1) * grid.trkPitchY + viaCutOffset grid) grid.viaCutSize,
        Nat.add_assoc grid.yBase ((a + 1) * grid.trkPitchY + viaCutOffset grid + grid.viaCutSize) (minDrcSpace grid),
        Nat.add_assoc grid.yBase ((b + 1) * grid.trkPitchY) (viaCutOffset grid)]
    exact h3
  rcases hr with hrT | ⟨p1, hp1, hrS | hrV⟩
  · rcases hq with hqT | ⟨p2, _, hqS | hqV⟩
    · rw [hrT, hqT]
      cases Nat.lt_or_ge t1 t2 with
      | inl hlt => exact vfg_rectsSep_y_left (hM2SepY hlt)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt =>
          exact vfg_rectsSep_y_right (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hM2SepY hgt)
        | inl heq =>
          cases hSameTr heq.symm with
          | inl hs1 =>
            have hlt : pinsMaxCol net1.pins < pinsMinCol net2.pins :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs1
            exact vfg_rectsSep_x_left (hM1SepX hlt)
          | inr hs2 =>
            have hlt : pinsMaxCol net2.pins < pinsMinCol net1.pins :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs2
            have hwf1 := (boundaryTrunk_wf grid t1 net1 hne1).1
            have hwf2 := (boundaryTrunk_wf grid t2 net2 hne2).1
            exact vfg_rectsSep_x_right hwf1 hwf2 (hM1SepX hlt)
    · rw [hrT, hqS]; exact Or.inl (fun e => hg.m1_ne_m2 e.symm)
    · rw [hrT, hqV]; exact Or.inl (fun e => hg.m2_ne_via e)
  · rcases hq with hqT | ⟨p2, hp2, hqS | hqV⟩
    · rw [hrS, hqT]; exact Or.inl hg.m1_ne_m2
    · rw [hrS, hqS]
      cases Nat.lt_or_ge p1.xCol p2.xCol with
      | inl hlt => exact vfg_rectsSep_x_left (hM1SepX hlt)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt =>
          exact vfg_rectsSep_x_right (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hM1SepX hgt)
        | inl heq =>
          rcases hVcg p1 hp1 p2 hp2 heq.symm with ⟨hs1, hs2, htlt⟩ | ⟨hs1, hs2, htgt⟩
          · dsimp only [mkBoundaryStubM1]; rw [hs1, hs2]
            exact vfg_rectsSep_y_left (hM1SepY htlt)
          · dsimp only [mkBoundaryStubM1]; rw [hs1, hs2]
            have hwf1 := (boundaryStub_wf grid numTracks t1 net1.netId ht1 p1).2
            have hwf2 := (boundaryStub_wf grid numTracks t2 net2.netId ht2 p2).2
            rw [show (mkBoundaryStubM1 grid numTracks t1 net1.netId p1).yLo = trackY grid t1 by
                  dsimp only [mkBoundaryStubM1]; rw [hs1]] at hwf1
            rw [show (mkBoundaryStubM1 grid numTracks t1 net1.netId p1).yHi = boundaryY grid numTracks .top + grid.wWire by
                  dsimp only [mkBoundaryStubM1]; rw [hs1]] at hwf1
            rw [show (mkBoundaryStubM1 grid numTracks t2 net2.netId p2).yLo = grid.yBase by
                  dsimp only [mkBoundaryStubM1]; rw [hs2]] at hwf2
            rw [show (mkBoundaryStubM1 grid numTracks t2 net2.netId p2).yHi = trackY grid t2 + grid.wWire by
                  dsimp only [mkBoundaryStubM1]; rw [hs2]] at hwf2
            exact vfg_rectsSep_y_right hwf1 hwf2 (hM1SepY htgt)
    · rw [hrS, hqV]; exact Or.inl hg.m1_ne_via
  · rcases hq with hqT | ⟨p2, hp2, hqS | hqV⟩
    · rw [hrV, hqT]; exact Or.inl (fun e => hg.m2_ne_via e.symm)
    · rw [hrV, hqS]; exact Or.inl (fun e => hg.m1_ne_via e.symm)
    · rw [hrV, hqV]
      cases Nat.lt_or_ge p1.xCol p2.xCol with
      | inl hlt => exact vfg_rectsSep_x_left (hViaSepX hlt)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt =>
          exact vfg_rectsSep_x_right (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hViaSepX hgt)
        | inl heq =>
          rcases hVcg p1 hp1 p2 hp2 heq.symm with ⟨_, _, htlt⟩ | ⟨_, _, htgt⟩
          · exact vfg_rectsSep_y_left (hViaSepY htlt)
          · exact vfg_rectsSep_y_right (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hViaSepY htgt)

private theorem emitBoundaryNetPinRects_drc (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) (numTracks trIdx netId : Nat) :
    ∀ (ps : List BoundaryPin),
      VfgNoDup (ps.map BoundaryPin.xCol) →
      drcPairwiseClear (minDrcSpace grid) (emitBoundaryNetPinRects grid numTracks trIdx netId ps)
  | [], _ => True.intro
  | p :: ps, ⟨hHead, hRest⟩ => by
    dsimp only [emitBoundaryNetPinRects]
    have hrest := emitBoundaryNetPinRects_drc grid hg numTracks trIdx netId ps hRest
    have hSepFromRest : ∀ (hc : ∀ q ∈ ps, p.xCol ≠ q.xCol),
        ∀ r ∈ emitBoundaryNetPinRects grid numTracks trIdx netId ps,
          (r.layer = grid.layerM1 →
            rectsSeparated (minDrcSpace grid)
              (mkBoundaryStubM1 grid numTracks trIdx netId p) r) ∧
          (r.layer = grid.layerViaCut →
            rectsSeparated (minDrcSpace grid)
              (mkViaCutRect grid netId p.xCol (trackY grid trIdx)) r) := by
      intro hc r hr
      obtain ⟨p2, hp2, hk⟩ :=
        (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx netId r).mp hr
      have hne : p.xCol ≠ p2.xCol := hc p2 hp2
      have hM1SepX : ∀ {c1 c2 : Nat}, c1 < c2 →
          c1 * grid.colPitchX + grid.wWire + minDrcSpace grid ≤ c2 * grid.colPitchX := fun hc' =>
        Nat.le_trans (Nat.add_le_add_left (minDrcSpace_le_m1 grid) _)
          (vfg_gap_of_pitch_drc hc' hg.pitchX_drc)
      have hViaSepX : ∀ {c1 c2 : Nat}, c1 < c2 →
          c1 * grid.colPitchX + viaCutOffset grid + grid.viaCutSize + minDrcSpace grid ≤
            c2 * grid.colPitchX + viaCutOffset grid := fun hc' =>
        Nat.le_trans (Nat.add_le_add_left (minDrcSpace_le_via grid) _)
          (vfg_via_gap_of_pitch_drc hc' hg.viaSpace_x_drc)
      cases hk with
      | inl hS =>
        rw [hS]
        refine ⟨fun _ => ?_, fun hL => False.elim (hg.m1_ne_via hL)⟩
        cases Nat.lt_or_ge p.xCol p2.xCol with
        | inl hlt => exact vfg_rectsSep_x_left (hM1SepX hlt)
        | inr hge =>
          cases Nat.eq_or_lt_of_le hge with
          | inl heq => exact False.elim (hne heq.symm)
          | inr hgt =>
            exact vfg_rectsSep_x_right (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hM1SepX hgt)
      | inr hV =>
        rw [hV]
        refine ⟨fun hL => False.elim (hg.m1_ne_via hL.symm), fun _ => ?_⟩
        cases Nat.lt_or_ge p.xCol p2.xCol with
        | inl hlt => exact vfg_rectsSep_x_left (hViaSepX hlt)
        | inr hge =>
          cases Nat.eq_or_lt_of_le hge with
          | inl heq => exact False.elim (hne heq.symm)
          | inr hgt =>
            exact vfg_rectsSep_x_right (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hViaSepX hgt)
    have hHeadColNe : ∀ q ∈ ps, p.xCol ≠ q.xCol := fun q hq =>
      hHead q.xCol (list_mem_map_of_mem BoundaryPin.xCol hq)
    refine ⟨?_, ?_, hrest⟩
    · intro r hr
      cases hr with
      | head => exact Or.inl hg.m1_ne_via
      | tail _ htl =>
        obtain ⟨p2, _, hk⟩ := (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx netId r).mp htl
        cases hk with
        | inl hS => exact (hSepFromRest hHeadColNe r htl).1 (by rw [hS]; rfl)
        | inr hV => rw [hV]; exact Or.inl hg.m1_ne_via
    · intro r hr
      obtain ⟨p2, _, hk⟩ := (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx netId r).mp hr
      cases hk with
      | inl hS => rw [hS]; exact Or.inl (fun e => hg.m1_ne_via e.symm)
      | inr hV => exact (hSepFromRest hHeadColNe r hr).2 (by rw [hV]; rfl)

private theorem emitBoundaryChannelRects_drc_aux (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) (numTracks : Nat) :
    ∀ (assigned : List (BoundaryPinNet × Nat)),
      ValidBoundaryAssignment grid numTracks assigned →
      drcPairwiseClear (minDrcSpace grid) (emitBoundaryChannelRects grid numTracks assigned)
  | [], _ => True.intro
  | (net, trIdx) :: rest, ⟨hSelf, hPair, hNoDup⟩ => by
    have hRestValid : ValidBoundaryAssignment grid numTracks rest :=
      ⟨fun e he => hSelf e (List.Mem.tail _ he),
       fun e1 he1 e2 he2 => hPair e1 (List.Mem.tail _ he1) e2 (List.Mem.tail _ he2),
       hNoDup.2⟩
    have hRestDrc := emitBoundaryChannelRects_drc_aux grid hg numTracks rest hRestValid
    obtain ⟨hNe1, hTr1, hNodup1⟩ := hSelf (net, trIdx) (List.Mem.head _)
    have hPinsDrc := emitBoundaryNetPinRects_drc grid hg numTracks trIdx net.netId net.pins hNodup1
    have hTrunkVsPins : ∀ r ∈ emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins,
        rectsSeparated (minDrcSpace grid) (mkBoundaryTrunkM2 grid trIdx net) r := by
      intro r hr
      obtain ⟨p, _, hk⟩ := (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx net.netId r).mp hr
      cases hk with
      | inl hS => rw [hS]; exact Or.inl (fun e => hg.m1_ne_m2 e.symm)
      | inr hV => rw [hV]; exact Or.inl hg.m2_ne_via
    have hNetDrc : drcPairwiseClear (minDrcSpace grid)
        (mkBoundaryTrunkM2 grid trIdx net ::
          emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins) :=
      ⟨hTrunkVsPins, hPinsDrc⟩
    have hCross : ∀ x ∈ (mkBoundaryTrunkM2 grid trIdx net ::
        emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins),
        ∀ y ∈ emitBoundaryChannelRects grid numTracks rest,
          rectsSeparated (minDrcSpace grid) x y := by
      intro x hx y hy
      obtain ⟨e2, he2, hyk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks y).mp hy
      obtain ⟨hNe2, hTr2, _⟩ := hSelf e2 (List.Mem.tail _ he2)
      have hne12 : (net, trIdx) ≠ e2 := hNoDup.1 e2 he2
      have hP := hPair (net, trIdx) (List.Mem.head _) e2 (List.Mem.tail _ he2) hne12
      have hxk : x = mkBoundaryTrunkM2 grid trIdx net ∨
          ∃ p1 ∈ net.pins, x = mkBoundaryStubM1 grid numTracks trIdx net.netId p1 ∨
            x = mkViaCutRect grid net.netId p1.xCol (trackY grid trIdx) := by
        cases hx with
        | head => exact Or.inl rfl
        | tail _ htl =>
          exact Or.inr ((mem_emitBoundaryNetPinRects_iff grid numTracks trIdx net.netId x).mp htl)
      exact boundary_rects_sep_pair grid hg numTracks hTr1 hTr2 hNe1 hNe2 hP.2.1 hP.2.2 hxk hyk
    exact vfg_drcPairwise_append hNetDrc hRestDrc hCross

/-- **G3 (`mkViaCutRect_enclosed_in_m1_m2`)**:
    Every emitted finite-area `layerViaCut` rectangle is strictly enclosed on all 4 sides
    by `≥ viaEncM1` inside its `M1` boundary stub and `≥ viaEncM2` inside its `M2` trunk. -/
theorem mkViaCutRect_enclosed_in_m1_m2 (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) (numTracks trIdx : Nat) (ht : trIdx < numTracks)
    (net : BoundaryPinNet) (p : BoundaryPin) (hp : p ∈ net.pins) :
    let vc := mkViaCutRect grid net.netId p.xCol (trackY grid trIdx)
    let m1 := mkBoundaryStubM1 grid numTracks trIdx net.netId p
    let m2 := mkBoundaryTrunkM2 grid trIdx net
    rectEnclosedBy vc m1 grid.viaEncM1 ∧ rectEnclosedBy vc m2 grid.viaEncM2 := by
  have hyBase_le_yTr : grid.yBase ≤ trackY grid trIdx := Nat.le_add_right grid.yBase _
  have hyTr_le_yTop : trackY grid trIdx ≤ boundaryY grid numTracks .top := by
    dsimp only [trackY, boundaryY]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_right grid.trkPitchY (Nat.succ_le_succ (Nat.le_of_lt ht))) grid.yBase
  have hxMin_le : pinsMinCol net.pins * grid.colPitchX ≤ p.xCol * grid.colPitchX :=
    Nat.mul_le_mul_right grid.colPitchX (pinsMinCol_le_mem hp)
  have hx_le_Max : p.xCol * grid.colPitchX ≤ pinsMaxCol net.pins * grid.colPitchX :=
    Nat.mul_le_mul_right grid.colPitchX (mem_le_pinsMaxCol hp)
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [mkViaCutRect, mkBoundaryStubM1]
      exact Nat.add_le_add_left hg.viaOff_encM1_lo _
    · dsimp only [mkViaCutRect, mkBoundaryStubM1]
      rw [Nat.add_assoc (p.xCol * grid.colPitchX) (viaCutOffset grid) grid.viaCutSize,
          Nat.add_assoc (p.xCol * grid.colPitchX) (viaCutOffset grid + grid.viaCutSize) grid.viaEncM1]
      exact Nat.add_le_add_left hg.viaOff_encM1_hi _
    · dsimp only [mkViaCutRect, mkBoundaryStubM1]
      cases p.side with
      | bot =>
        exact Nat.le_trans (Nat.add_le_add_right hyBase_le_yTr _)
          (Nat.add_le_add_left hg.viaOff_encM1_lo _)
      | top => exact Nat.add_le_add_left hg.viaOff_encM1_lo _
    · dsimp only [mkViaCutRect, mkBoundaryStubM1]
      cases p.side with
      | bot =>
        rw [Nat.add_assoc (trackY grid trIdx) (viaCutOffset grid) grid.viaCutSize,
            Nat.add_assoc (trackY grid trIdx) (viaCutOffset grid + grid.viaCutSize) grid.viaEncM1]
        exact Nat.add_le_add_left hg.viaOff_encM1_hi _
      | top =>
        rw [Nat.add_assoc (trackY grid trIdx) (viaCutOffset grid) grid.viaCutSize,
            Nat.add_assoc (trackY grid trIdx) (viaCutOffset grid + grid.viaCutSize) grid.viaEncM1]
        exact Nat.le_trans (Nat.add_le_add_left hg.viaOff_encM1_hi _)
          (Nat.add_le_add_right hyTr_le_yTop _)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [mkViaCutRect, mkBoundaryTrunkM2]
      exact Nat.le_trans (Nat.add_le_add_right hxMin_le _)
        (Nat.add_le_add_left hg.viaOff_encM2_lo _)
    · dsimp only [mkViaCutRect, mkBoundaryTrunkM2]
      rw [Nat.add_assoc (p.xCol * grid.colPitchX) (viaCutOffset grid) grid.viaCutSize,
          Nat.add_assoc (p.xCol * grid.colPitchX) (viaCutOffset grid + grid.viaCutSize) grid.viaEncM2]
      exact Nat.le_trans (Nat.add_le_add_left hg.viaOff_encM2_hi _)
        (Nat.add_le_add_right hx_le_Max _)
    · dsimp only [mkViaCutRect, mkBoundaryTrunkM2]
      exact Nat.add_le_add_left hg.viaOff_encM2_lo _
    · dsimp only [mkViaCutRect, mkBoundaryTrunkM2]
      rw [Nat.add_assoc (trackY grid trIdx) (viaCutOffset grid) grid.viaCutSize,
          Nat.add_assoc (trackY grid trIdx) (viaCutOffset grid + grid.viaCutSize) grid.viaEncM2]
      exact Nat.add_le_add_left hg.viaOff_encM2_hi _

/-- **G4 Tag-Blind Same-Layer Touch/Overlap** (reads ONLY coordinates & `layer`, NEVER `.netId`). -/
def rectsTouchOrOverlapBlind (a b : PlacedRect) : Bool :=
  (a.layer == b.layer) &&
  Nat.ble a.xLo b.xHi && Nat.ble b.xLo a.xHi &&
  Nat.ble a.yLo b.yHi && Nat.ble b.yLo a.yHi

/-- **G4 Tag-Blind Physical Adjacency via Finite-Area `layerViaCut`** (NEVER reads `.netId`). -/
def rectsAdjViaCutBlind (layerViaCut : Nat) (a b : PlacedRect) : Bool :=
  rectsTouchOrOverlapBlind a b ||
  (((a.layer == layerViaCut) || (b.layer == layerViaCut)) &&
   Nat.ble a.xLo b.xHi && Nat.ble b.xLo a.xHi &&
   Nat.ble a.yLo b.yHi && Nat.ble b.yLo a.yHi)

/-- **G4 Tag-Blind BFS Frontier Expansion** (NEVER reads `.netId`). -/
def expandBlindFrontier (layerViaCut : Nat) (rects : List PlacedRect) :
    Nat → List PlacedRect → List PlacedRect
  | 0, frontier => frontier
  | fuel + 1, frontier =>
    let next := rects.filter (fun q =>
      frontier.any (fun f => rectsAdjViaCutBlind layerViaCut f q) ||
      frontier.any (fun f => f == q))
    expandBlindFrontier layerViaCut rects fuel next

/-- **G4 Tag-Blind Geometric Reachability** (NEVER reads `.netId`). -/
def geomViaCutReachableBlind (layerViaCut : Nat) (rects : List PlacedRect)
    (a b : PlacedRect) : Bool :=
  (expandBlindFrontier layerViaCut rects rects.length [a]).any (fun r => r == b)

private theorem vfg_mem_of_list_any {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.any p = true → ∃ x ∈ xs, p x = true
  | [], h => by cases h
  | y :: rest, h => by
    unfold List.any at h
    cases hp : p y with
    | true => exact ⟨y, List.Mem.head _, hp⟩
    | false =>
      rw [hp] at h
      obtain ⟨x, hx, hpx⟩ := vfg_mem_of_list_any h
      exact ⟨x, List.Mem.tail _ hx, hpx⟩


private theorem expandBlindFrontier_preserves_netId (layerViaCut : Nat)
    (rects : List PlacedRect) (nid : Nat)
    (hNoCross : ∀ f q, f ∈ rects → q ∈ rects → f.netId ≠ q.netId →
      rectsAdjViaCutBlind layerViaCut f q = false) :
    ∀ (fuel : Nat) (frontier : List PlacedRect),
      (∀ f ∈ frontier, f ∈ rects ∧ f.netId = nid) →
      ∀ b ∈ expandBlindFrontier layerViaCut rects fuel frontier, b.netId = nid
  | 0, _, hf, b, hb => (hf b hb).2
  | fuel + 1, frontier, hf, b, hb => by
    unfold expandBlindFrontier at hb
    apply expandBlindFrontier_preserves_netId layerViaCut rects nid hNoCross fuel _ ?_ b hb
    intro q hq
    obtain ⟨hqIn, hcond⟩ := _root_.AxiomaticCircuits.shared_598_mem_of_mem_filter hq
    refine ⟨hqIn, ?_⟩
    cases hAdj : frontier.any (fun f => rectsAdjViaCutBlind layerViaCut f q) with
    | true =>
      obtain ⟨f, hfIn, hfq⟩ := vfg_mem_of_list_any hAdj
      obtain ⟨fRect, fId⟩ := hf f hfIn
      cases decEq f.netId q.netId with
      | isTrue heq => exact heq.symm.trans fId
      | isFalse hne =>
        rw [hNoCross f q fRect hqIn hne] at hfq
        cases hfq
    | false =>
      rw [hAdj] at hcond
      obtain ⟨f, hfIn, hfq⟩ := vfg_mem_of_list_any hcond
      have hEq : f = q := of_decide_eq_true hfq
      exact hEq ▸ (hf f hfIn).2

private theorem expandBlindFrontier_mono_self (layerViaCut : Nat) (rects : List PlacedRect) :
    ∀ (fuel : Nat) {frontier : List PlacedRect} {q : PlacedRect},
      q ∈ rects → q ∈ frontier → q ∈ expandBlindFrontier layerViaCut rects fuel frontier
  | 0, _, _, _, hqf => hqf
  | fuel + 1, frontier, q, hqr, hqf => by
    unfold expandBlindFrontier
    have hself : frontier.any (fun f => f == q) = true :=
      list_any_true_of_mem _ hqf (vfg_placedRect_beq_refl q)
    have hkeep : (frontier.any (fun f => rectsAdjViaCutBlind layerViaCut f q) ||
        frontier.any (fun f => f == q)) = true := by
      rw [hself]; cases frontier.any (fun f => rectsAdjViaCutBlind layerViaCut f q) <;> rfl
    exact expandBlindFrontier_mono_self layerViaCut rects fuel hqr
      (list_mem_filter_of_mem _ hqr hkeep)

private theorem expandBlindFrontier_step_adj (layerViaCut : Nat) (rects : List PlacedRect)
    {fuel : Nat} {frontier : List PlacedRect} {f q : PlacedRect}
    (hqr : q ∈ rects) (hff : f ∈ frontier) (hadj : rectsAdjViaCutBlind layerViaCut f q = true) :
    q ∈ expandBlindFrontier layerViaCut rects (fuel + 1) frontier := by
  unfold expandBlindFrontier
  have hkeep : (frontier.any (fun x => rectsAdjViaCutBlind layerViaCut x q) ||
      frontier.any (fun x => x == q)) = true := by
    rw [list_any_true_of_mem _ hff hadj]; rfl
  exact expandBlindFrontier_mono_self layerViaCut rects fuel hqr
    (list_mem_filter_of_mem _ hqr hkeep)

private theorem rectsAdjViaCutBlind_of_enclosed {layerViaCut enc : Nat}
    {vc outer : PlacedRect} (hL : vc.layer = layerViaCut)
    (henc : rectEnclosedBy vc outer enc)
    (hvc : vc.xLo ≤ vc.xHi ∧ vc.yLo ≤ vc.yHi) :
    rectsAdjViaCutBlind layerViaCut vc outer = true ∧
    rectsAdjViaCutBlind layerViaCut outer vc = true := by
  have hx1 : outer.xLo ≤ vc.xHi := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ enc) henc.1) hvc.1
  have hx2 : vc.xLo ≤ outer.xHi := Nat.le_trans hvc.1 (Nat.le_trans (Nat.le_add_right _ enc) henc.2.1)
  have hy1 : outer.yLo ≤ vc.yHi := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ enc) henc.2.2.1) hvc.2
  have hy2 : vc.yLo ≤ outer.yHi := Nat.le_trans hvc.2 (Nat.le_trans (Nat.le_add_right _ enc) henc.2.2.2)
  have hA : rectsAdjViaCutBlind layerViaCut vc outer = true := by
    unfold rectsAdjViaCutBlind
    rw [show (vc.layer == layerViaCut) = true by rw [hL]; exact vfg_nat_beq_refl layerViaCut,
        _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hx2, _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hx1,
        _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hy2, _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hy1]
    cases rectsTouchOrOverlapBlind vc outer <;> rfl
  have hB : rectsAdjViaCutBlind layerViaCut outer vc = true := by
    unfold rectsAdjViaCutBlind
    rw [show (vc.layer == layerViaCut) = true by rw [hL]; exact vfg_nat_beq_refl layerViaCut,
        _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hx1, _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hx2,
        _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hy1, _root_.AxiomaticCircuits.shared_551_p188_ble_of_le hy2]
    cases (outer.layer == layerViaCut) <;> cases rectsTouchOrOverlapBlind outer vc <;> rfl
  exact ⟨hA, hB⟩

private theorem no_blind_adj_of_sep (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) {f q : PlacedRect}
    (hsep : rectsSeparated (minDrcSpace grid) f q)
    (hviaLayer : f.layer = grid.layerViaCut ∨ q.layer = grid.layerViaCut →
      ¬ (f.xLo ≤ q.xHi ∧ q.xLo ≤ f.xHi ∧ f.yLo ≤ q.yHi ∧ q.yLo ≤ f.yHi)) :
    rectsAdjViaCutBlind grid.layerViaCut f q = false := by
  have hd : 0 < minDrcSpace grid := validDrcGrid_minSpace_pos grid hg
  have hSameFalse : rectsTouchOrOverlapBlind f q = false := by
    unfold rectsTouchOrOverlapBlind
    cases hl : (f.layer == q.layer) with
    | false => rfl
    | true =>
      cases hx1 : Nat.ble f.xLo q.xHi with
      | false => rfl
      | true =>
        cases hx2 : Nat.ble q.xLo f.xHi with
        | false => rfl
        | true =>
          cases hy1 : Nat.ble f.yLo q.yHi with
          | false => rfl
          | true =>
            cases hy2 : Nat.ble q.yLo f.yHi with
            | false => rfl
            | true =>
              exact False.elim (lvs_no_overlap_of_manhattan_spacing (minDrcSpace grid) f q hd hsep
                ⟨vfg_nat_eq_of_beq hl, Nat.le_of_ble_eq_true hx1, Nat.le_of_ble_eq_true hx2,
                 Nat.le_of_ble_eq_true hy1, Nat.le_of_ble_eq_true hy2⟩)
  unfold rectsAdjViaCutBlind
  rw [hSameFalse]
  cases hfV : (f.layer == grid.layerViaCut) with
  | true =>
    cases hx1 : Nat.ble f.xLo q.xHi with
    | false => rfl
    | true =>
      cases hx2 : Nat.ble q.xLo f.xHi with
      | false => rfl
      | true =>
        cases hy1 : Nat.ble f.yLo q.yHi with
        | false => rfl
        | true =>
          cases hy2 : Nat.ble q.yLo f.yHi with
          | false => rfl
          | true =>
            exact False.elim (hviaLayer (Or.inl (vfg_nat_eq_of_beq hfV))
              ⟨Nat.le_of_ble_eq_true hx1, Nat.le_of_ble_eq_true hx2,
               Nat.le_of_ble_eq_true hy1, Nat.le_of_ble_eq_true hy2⟩)
  | false =>
    cases hqV : (q.layer == grid.layerViaCut) with
    | false => rfl
    | true =>
      cases hx1 : Nat.ble f.xLo q.xHi with
      | false => rfl
      | true =>
        cases hx2 : Nat.ble q.xLo f.xHi with
        | false => rfl
        | true =>
          cases hy1 : Nat.ble f.yLo q.yHi with
          | false => rfl
          | true =>
            cases hy2 : Nat.ble q.yLo f.yHi with
            | false => rfl
            | true =>
              exact False.elim (hviaLayer (Or.inr (vfg_nat_eq_of_beq hqV))
                ⟨Nat.le_of_ble_eq_true hx1, Nat.le_of_ble_eq_true hx2,
                 Nat.le_of_ble_eq_true hy1, Nat.le_of_ble_eq_true hy2⟩)


private theorem boundary_no_cross_net_via_box (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) (numTracks : Nat)
    {t1 t2 : Nat} {net1 net2 : BoundaryPinNet}
    (hSameTr : t1 = t2 →
      rtl_intervalDisjoint grid.dMinCols
        (pinsMinCol net1.pins, pinsMaxCol net1.pins)
        (pinsMinCol net2.pins, pinsMaxCol net2.pins))
    (hVcg : ∀ p1 ∈ net1.pins, ∀ p2 ∈ net2.pins, p1.xCol = p2.xCol →
      (p1.side = .bot ∧ p2.side = .top ∧ t1 < t2) ∨
      (p1.side = .top ∧ p2.side = .bot ∧ t2 < t1))
    {r q : PlacedRect}
    (hr : r = mkBoundaryTrunkM2 grid t1 net1 ∨
      ∃ p1 ∈ net1.pins, r = mkBoundaryStubM1 grid numTracks t1 net1.netId p1 ∨
        r = mkViaCutRect grid net1.netId p1.xCol (trackY grid t1))
    (hq : q = mkBoundaryTrunkM2 grid t2 net2 ∨
      ∃ p2 ∈ net2.pins, q = mkBoundaryStubM1 grid numTracks t2 net2.netId p2 ∨
        q = mkViaCutRect grid net2.netId p2.xCol (trackY grid t2))
    (hviaL : r.layer = grid.layerViaCut ∨ q.layer = grid.layerViaCut) :
    ¬ (r.xLo ≤ q.xHi ∧ q.xLo ≤ r.xHi ∧ r.yLo ≤ q.yHi ∧ q.yLo ≤ r.yHi) := by
  intro ⟨hx1, hx2, hy1, hy2⟩
  have hXNoOv : ∀ {c1 c2 : Nat}, c1 < c2 →
      c2 * grid.colPitchX ≤ c1 * grid.colPitchX + grid.wWire → False := fun hc hle =>
    Nat.not_le_of_gt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.minSpaceM1_pos)
        (vfg_gap_of_pitch_drc hc hg.pitchX_drc)) hle
  have hYNoOv : ∀ {a b : Nat}, a < b →
      trackY grid b ≤ trackY grid a + grid.wWire → False := fun hab hle =>
    Nat.not_le_of_gt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.minSpaceM2_pos)
        (vfg_track_gap_of_pitch_drc hab hg.pitchY_drc)) hle
  have hXNoOvVia : ∀ {c1 c2 : Nat}, c1 < c2 →
      c2 * grid.colPitchX + viaCutOffset grid ≤ c1 * grid.colPitchX + grid.wWire → False := fun hc hle =>
    Nat.not_le_of_gt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.minSpaceM1_pos)
        (Nat.le_trans (vfg_gap_of_pitch_drc hc hg.pitchX_drc) (Nat.le_add_right _ _))) hle
  have hYNoOvVia : ∀ {a b : Nat}, a < b →
      trackY grid b + viaCutOffset grid ≤ trackY grid a + grid.wWire → False := fun hab hle =>
    Nat.not_le_of_gt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.minSpaceM2_pos)
        (Nat.le_trans (vfg_track_gap_of_pitch_drc hab hg.pitchY_drc) (Nat.le_add_right _ _))) hle
  have hViaXHi_le : ∀ (c : Nat),
      c * grid.colPitchX + viaCutOffset grid + grid.viaCutSize ≤ c * grid.colPitchX + grid.wWire := fun c => by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right _ grid.viaEncM1) hg.viaOff_encM1_hi) _
  have hViaYHi_le : ∀ (t : Nat),
      trackY grid t + viaCutOffset grid + grid.viaCutSize ≤ trackY grid t + grid.wWire := fun t => by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right _ grid.viaEncM2) hg.viaOff_encM2_hi) _
  rcases hr with hrT | ⟨p1, hp1, hrS | hrV⟩
  · rcases hq with hqT | ⟨p2, hp2, hqS | hqV⟩
    · rw [hrT, hqT] at hviaL
      cases hviaL with
      | inl h => exact hg.m2_ne_via h
      | inr h => exact hg.m2_ne_via h
    · rw [hrT, hqS] at hviaL
      cases hviaL with
      | inl h => exact hg.m2_ne_via h
      | inr h => exact hg.m1_ne_via h
    · rw [hrT, hqV] at hx1 hx2 hy1 hy2
      cases Nat.lt_or_ge t1 t2 with
      | inl hlt => exact hYNoOvVia hlt hy2
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt => exact hYNoOv hgt (Nat.le_trans hy1 (hViaYHi_le t2))
        | inl heq =>
          cases hSameTr heq.symm with
          | inl hs1 =>
            have hlt : pinsMaxCol net1.pins < p2.xCol :=
              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs1)
                (pinsMinCol_le_mem hp2)
            exact hXNoOvVia hlt hx2
          | inr hs2 =>
            have hlt : p2.xCol < pinsMinCol net1.pins :=
              Nat.lt_of_le_of_lt (mem_le_pinsMaxCol hp2)
                (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs2)
            exact hXNoOv hlt (Nat.le_trans hx1 (hViaXHi_le p2.xCol))
  · rcases hq with hqT | ⟨p2, hp2, hqS | hqV⟩
    · rw [hrS, hqT] at hviaL
      cases hviaL with
      | inl h => exact hg.m1_ne_via h
      | inr h => exact hg.m2_ne_via h
    · rw [hrS, hqS] at hviaL
      cases hviaL with
      | inl h => exact hg.m1_ne_via h
      | inr h => exact hg.m1_ne_via h
    · rw [hrS, hqV] at hx1 hx2 hy1 hy2
      cases Nat.lt_or_ge p1.xCol p2.xCol with
      | inl hlt => exact hXNoOvVia hlt hx2
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt => exact hXNoOv hgt (Nat.le_trans hx1 (hViaXHi_le p2.xCol))
        | inl heq =>
          rcases hVcg p1 hp1 p2 hp2 heq.symm with ⟨hs1, _, htlt⟩ | ⟨hs1, _, htgt⟩
          · dsimp only [mkBoundaryStubM1] at hy2; rw [hs1] at hy2
            exact hYNoOvVia htlt hy2
          · dsimp only [mkBoundaryStubM1] at hy1; rw [hs1] at hy1
            exact hYNoOv htgt (Nat.le_trans hy1 (hViaYHi_le t2))
  · rcases hq with hqT | ⟨p2, hp2, hqS | hqV⟩
    · rw [hrV, hqT] at hx1 hx2 hy1 hy2
      cases Nat.lt_or_ge t1 t2 with
      | inl hlt => exact hYNoOv hlt (Nat.le_trans hy2 (hViaYHi_le t1))
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt => exact hYNoOvVia hgt hy1
        | inl heq =>
          cases hSameTr heq.symm with
          | inl hs1 =>
            have hlt : p1.xCol < pinsMinCol net2.pins :=
              Nat.lt_of_le_of_lt (mem_le_pinsMaxCol hp1)
                (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs1)
            exact hXNoOv hlt (Nat.le_trans hx2 (hViaXHi_le p1.xCol))
          | inr hs2 =>
            have hlt : pinsMaxCol net2.pins < p1.xCol :=
              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs2)
                (pinsMinCol_le_mem hp1)
            exact hXNoOvVia hlt hx1
    · rw [hrV, hqS] at hx1 hx2 hy1 hy2
      cases Nat.lt_or_ge p1.xCol p2.xCol with
      | inl hlt => exact hXNoOv hlt (Nat.le_trans hx2 (hViaXHi_le p1.xCol))
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt => exact hXNoOvVia hgt hx1
        | inl heq =>
          rcases hVcg p1 hp1 p2 hp2 heq.symm with ⟨_, hs2, htlt⟩ | ⟨_, hs2, htgt⟩
          · dsimp only [mkBoundaryStubM1] at hy2; rw [hs2] at hy2
            exact hYNoOv htlt (Nat.le_trans hy2 (hViaYHi_le t1))
          · dsimp only [mkBoundaryStubM1] at hy1; rw [hs2] at hy1
            exact hYNoOvVia htgt hy1
    · rw [hrV, hqV] at hx1 hx2 hy1 hy2
      cases Nat.lt_or_ge p1.xCol p2.xCol with
      | inl hlt => exact hXNoOvVia hlt (Nat.le_trans hx2 (hViaXHi_le p1.xCol))
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt => exact hXNoOvVia hgt (Nat.le_trans hx1 (hViaXHi_le p2.xCol))
        | inl heq =>
          rcases hVcg p1 hp1 p2 hp2 heq.symm with ⟨_, _, htlt⟩ | ⟨_, _, htgt⟩
          · exact hYNoOvVia htlt (Nat.le_trans hy2 (hViaYHi_le t1))
          · exact hYNoOvVia htgt (Nat.le_trans hy1 (hViaYHi_le t2))

private theorem boundary_rect_netId_of_kind (grid : DrcChannelGridSpec)
    (numTracks : Nat) (e : BoundaryPinNet × Nat) {r : PlacedRect}
    (hk : r = mkBoundaryTrunkM2 grid e.2 e.1 ∨
      ∃ p ∈ e.1.pins, r = mkBoundaryStubM1 grid numTracks e.2 e.1.netId p ∨
        r = mkViaCutRect grid e.1.netId p.xCol (trackY grid e.2)) :
    r.netId = e.1.netId := by
  rcases hk with ht | ⟨_, _, hs | hv⟩
  · rw [ht]; rfl
  · rw [hs]; rfl
  · rw [hv]; rfl

private theorem vfg_length_ge_five_of_distinct (a b c d e : PlacedRect)
    (xs : List PlacedRect)
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hd : d ∈ xs) (he : e ∈ xs)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    5 ≤ xs.length := by
  have hErase : ∀ (ys : List PlacedRect) (x : PlacedRect), x ∈ ys →
      ∃ zs : List PlacedRect, ys.length = zs.length + 1 ∧ ∀ w ∈ ys, w ≠ x → w ∈ zs := by
    intro ys
    induction ys with
    | nil => intro _ h; nomatch h
    | cons y rest ih =>
      intro x hx
      cases hx with
      | head =>
        refine ⟨rest, rfl, fun w hw hne => ?_⟩
        cases hw with
        | head => exact False.elim (hne rfl)
        | tail _ htl => exact htl
      | tail _ htl =>
        obtain ⟨zs, hlen, hmem⟩ := ih x htl
        refine ⟨y :: zs, congrArg Nat.succ hlen, fun w hw hne => ?_⟩
        cases hw with
        | head => exact List.Mem.head _
        | tail _ hwtl => exact List.Mem.tail _ (hmem w hwtl hne)
  obtain ⟨z1, hl1, hm1⟩ := hErase xs a ha
  obtain ⟨z2, hl2, hm2⟩ := hErase z1 b (hm1 b hb hab.symm)
  obtain ⟨z3, hl3, hm3⟩ := hErase z2 c (hm2 c (hm1 c hc hac.symm) hbc.symm)
  obtain ⟨z4, hl4, hm4⟩ := hErase z3 d
    (hm3 d (hm2 d (hm1 d hd had.symm) hbd.symm) hcd.symm)
  obtain ⟨z5, hl5, _⟩ := hErase z4 e
    (hm4 e (hm3 e (hm2 e (hm1 e he hae.symm) hbe.symm) hce.symm) hde.symm)
  rw [hl1, hl2, hl3, hl4, hl5]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le z5.length)))))

/-- **G2 + G3 + G4 (`boundary_channel_drc_enclosure_and_blind_lvs`)**:
    For ANY `ValidDrcChannelGrid grid` and ANY `ValidBoundaryAssignment grid numTracks assigned`,
    the emitted `rects := emitBoundaryChannelRects grid numTracks assigned` satisfy:
    1. Positive-spacing DRC (`drcPairwiseClear (minDrcSpace grid) rects`),
    2. 4-sided metal enclosure on every emitted `viaCut` rectangle,
    3. Terminal pin coverage (every pin `(xCol, side)` is covered by an `M1` rect of its net),
    4. Zero phantom geometry (`∀ r ∈ rects, ∃ e ∈ assigned, r.netId = e.1.netId`), and
    5. Tag-blind geometric LVS isomorphism: for all `a, b ∈ rects`,
       `geomViaCutReachableBlind grid.layerViaCut rects a b = true ↔ a.netId = b.netId`. -/
theorem boundary_channel_drc_enclosure_and_blind_lvs
    (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat))
    (hvalid : ValidBoundaryAssignment grid numTracks assigned) :
    let rects := emitBoundaryChannelRects grid numTracks assigned
    drcPairwiseClear (minDrcSpace grid) rects ∧
    (∀ e ∈ assigned, ∀ p ∈ e.1.pins,
      rectEnclosedBy (mkViaCutRect grid e.1.netId p.xCol (trackY grid e.2))
        (mkBoundaryStubM1 grid numTracks e.2 e.1.netId p) grid.viaEncM1 ∧
      rectEnclosedBy (mkViaCutRect grid e.1.netId p.xCol (trackY grid e.2))
        (mkBoundaryTrunkM2 grid e.2 e.1) grid.viaEncM2) ∧
    (∀ e ∈ assigned, ∀ p ∈ e.1.pins,
      ∃ r ∈ rects, r.layer = grid.layerM1 ∧ r.netId = e.1.netId ∧
        pointInRect r (p.xCol * grid.colPitchX) (boundaryY grid numTracks p.side) = true) ∧
    (∀ r ∈ rects, ∃ e ∈ assigned, r.netId = e.1.netId) ∧
    (∀ a b : PlacedRect, a ∈ rects → b ∈ rects →
      (geomViaCutReachableBlind grid.layerViaCut rects a b = true ↔ a.netId = b.netId)) := by
  let rects := emitBoundaryChannelRects grid numTracks assigned
  have hDrc : drcPairwiseClear (minDrcSpace grid) rects :=
    emitBoundaryChannelRects_drc_aux grid hg numTracks assigned hvalid
  obtain ⟨hSelf, hPair, _⟩ := hvalid
  have hEnc : ∀ e ∈ assigned, ∀ p ∈ e.1.pins,
      rectEnclosedBy (mkViaCutRect grid e.1.netId p.xCol (trackY grid e.2))
        (mkBoundaryStubM1 grid numTracks e.2 e.1.netId p) grid.viaEncM1 ∧
      rectEnclosedBy (mkViaCutRect grid e.1.netId p.xCol (trackY grid e.2))
        (mkBoundaryTrunkM2 grid e.2 e.1) grid.viaEncM2 :=
    fun e he p hp => mkViaCutRect_enclosed_in_m1_m2 grid hg numTracks e.2 (hSelf e he).2.1 e.1 p hp
  have hPinCov : ∀ e ∈ assigned, ∀ p ∈ e.1.pins,
      ∃ r ∈ rects, r.layer = grid.layerM1 ∧ r.netId = e.1.netId ∧
        pointInRect r (p.xCol * grid.colPitchX) (boundaryY grid numTracks p.side) = true := by
    intro e he p hp
    let s := mkBoundaryStubM1 grid numTracks e.2 e.1.netId p
    have hsIn : s ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks s).mpr
      ⟨e, he, Or.inr ⟨p, hp, Or.inl rfl⟩⟩
    refine ⟨s, hsIn, rfl, rfl, ?_⟩
    unfold pointInRect
    dsimp only [s, mkBoundaryStubM1]
    have ht := (hSelf e he).2.1
    rw [_root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_refl _), _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_add_right _ _)]
    cases p.side with
    | bot =>
      dsimp only [boundaryY, trackY]
      rw [_root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_refl _),
          _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_trans (Nat.le_add_right grid.yBase _) (Nat.le_add_right _ _))]
      rfl
    | top =>
      dsimp only [boundaryY, trackY]
      have hmul : (e.2 + 1) * grid.trkPitchY ≤ (numTracks + 1) * grid.trkPitchY :=
        Nat.mul_le_mul_right grid.trkPitchY (Nat.succ_le_succ (Nat.le_of_lt ht))
      rw [_root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.add_le_add_left hmul grid.yBase),
          _root_.AxiomaticCircuits.shared_551_p188_ble_of_le (Nat.le_add_right _ _)]
      rfl
  have hNoPhantom : ∀ r ∈ rects, ∃ e ∈ assigned, r.netId = e.1.netId := by
    intro r hr
    obtain ⟨e, he, hk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks r).mp hr
    exact ⟨e, he, boundary_rect_netId_of_kind grid numTracks e hk⟩
  have hNoCrossBlind : ∀ f q, f ∈ rects → q ∈ rects → f.netId ≠ q.netId →
      rectsAdjViaCutBlind grid.layerViaCut f q = false := by
    intro f q hf hq hne
    obtain ⟨e1, he1, hfk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks f).mp hf
    obtain ⟨e2, he2, hqk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks q).mp hq
    have hfId := boundary_rect_netId_of_kind grid numTracks e1 hfk
    have hqId := boundary_rect_netId_of_kind grid numTracks e2 hqk
    have heNe : e1 ≠ e2 := fun e => hne (hfId.trans ((congrArg (fun z => z.1.netId) e).trans hqId.symm))
    have hP := hPair e1 he1 e2 he2 heNe
    have hsep := boundary_rects_sep_pair grid hg numTracks (hSelf e1 he1).2.1 (hSelf e2 he2).2.1
      (hSelf e1 he1).1 (hSelf e2 he2).1 hP.2.1 hP.2.2 hfk hqk
    have hvia := fun hv =>
      boundary_no_cross_net_via_box grid hg numTracks hP.2.1 hP.2.2 hfk hqk hv
    exact no_blind_adj_of_sep grid hg hsep hvia
  have hBlindIff : ∀ a b : PlacedRect, a ∈ rects → b ∈ rects →
      (geomViaCutReachableBlind grid.layerViaCut rects a b = true ↔ a.netId = b.netId) := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · intro hreach
      obtain ⟨r, hrIn, hrb⟩ := vfg_mem_of_list_any hreach
      have hEq : r = b := of_decide_eq_true hrb
      have hId := expandBlindFrontier_preserves_netId grid.layerViaCut rects a.netId hNoCrossBlind
        rects.length [a]
        (fun f hf => by cases hf with | head => exact ⟨ha, rfl⟩ | tail _ h0 => nomatch h0)
        r hrIn
      exact (hEq ▸ hId).symm
    · intro hSameId
      obtain ⟨e1, he1, hak⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks a).mp ha
      obtain ⟨e2, he2, hbk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks b).mp hb
      have haId := boundary_rect_netId_of_kind grid numTracks e1 hak
      have hbId := boundary_rect_netId_of_kind grid numTracks e2 hbk
      have heEq : e1 = e2 := by
        cases decEq e1 e2 with
        | isTrue e => exact e
        | isFalse hne =>
          exact False.elim ((hPair e1 he1 e2 he2 hne).1 (haId.symm.trans (hSameId.trans hbId)))
      subst heEq
      let tM := mkBoundaryTrunkM2 grid e1.2 e1.1
      have htM_in : tM ∈ rects :=
        (mem_emitBoundaryChannelRects_iff grid numTracks tM).mpr ⟨e1, he1, Or.inl rfl⟩
      have hStepToTrunk : ∀ (x : PlacedRect),
          (x = tM ∨ ∃ p ∈ e1.1.pins,
            x = mkBoundaryStubM1 grid numTracks e1.2 e1.1.netId p ∨
            x = mkViaCutRect grid e1.1.netId p.xCol (trackY grid e1.2)) →
          ∀ (k : Nat), 2 ≤ k →
            tM ∈ expandBlindFrontier grid.layerViaCut rects k [x] := by
        intro x hx k hk
        cases k with
        | zero => nomatch hk
        | succ k1 =>
          cases k1 with
          | zero => nomatch Nat.le_of_succ_le_succ hk
          | succ k2 =>
            rcases hx with hT | ⟨p, hp, hS | hV⟩
            · rw [hT]
              exact expandBlindFrontier_mono_self grid.layerViaCut rects (k2 + 2) htM_in (List.Mem.head _)
            · let vc := mkViaCutRect grid e1.1.netId p.xCol (trackY grid e1.2)
              let s := mkBoundaryStubM1 grid numTracks e1.2 e1.1.netId p
              have hvc_in : vc ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks vc).mpr
                ⟨e1, he1, Or.inr ⟨p, hp, Or.inr rfl⟩⟩
              have ⟨hEncM1, hEncM2⟩ := hEnc e1 he1 p hp
              have hAdj1 := (rectsAdjViaCutBlind_of_enclosed (rfl : vc.layer = grid.layerViaCut)
                hEncM1 (boundaryVia_wf grid _ _ _)).2
              have hAdj2 := (rectsAdjViaCutBlind_of_enclosed (rfl : vc.layer = grid.layerViaCut)
                hEncM2 (boundaryVia_wf grid _ _ _)).1
              rw [hS]
              have hvc_in1 : vc ∈ expandBlindFrontier grid.layerViaCut rects 1 [s] :=
                expandBlindFrontier_step_adj grid.layerViaCut rects hvc_in (List.Mem.head _) hAdj1
              have htM_in2 : tM ∈ expandBlindFrontier grid.layerViaCut rects (k2 + 1)
                  (expandBlindFrontier grid.layerViaCut rects 1 [s]) :=
                expandBlindFrontier_step_adj grid.layerViaCut rects htM_in hvc_in1 hAdj2
              have hComp : ∀ (n m : Nat) (fr : List PlacedRect),
                  expandBlindFrontier grid.layerViaCut rects (n + m) fr =
                  expandBlindFrontier grid.layerViaCut rects m
                    (expandBlindFrontier grid.layerViaCut rects n fr) := by
                intro n; induction n with
                | zero => intros; rw [Nat.zero_add]; rfl
                | succ n' ih =>
                  intro m fr
                  rw [show n' + 1 + m = (n' + m) + 1 by
                    rw [Nat.add_comm n' 1, Nat.add_assoc 1 n' m, Nat.add_comm 1 (n' + m)]]
                  change expandBlindFrontier grid.layerViaCut rects (n' + m) _ =
                    expandBlindFrontier grid.layerViaCut rects m (expandBlindFrontier grid.layerViaCut rects n' _)
                  exact ih m _
              rw [show k2 + 2 = 1 + (k2 + 1) by rw [Nat.add_comm 1 (k2 + 1)], hComp 1 (k2 + 1) [s]]
              exact htM_in2
            · let vc := mkViaCutRect grid e1.1.netId p.xCol (trackY grid e1.2)
              have ⟨_, hEncM2⟩ := hEnc e1 he1 p hp
              have hAdj := (rectsAdjViaCutBlind_of_enclosed (rfl : vc.layer = grid.layerViaCut)
                hEncM2 (boundaryVia_wf grid _ _ _)).1
              rw [hV]
              exact expandBlindFrontier_step_adj grid.layerViaCut rects htM_in (List.Mem.head _) hAdj
      have hStepFromTrunk : ∀ (y : PlacedRect),
          (y = tM ∨ ∃ p ∈ e1.1.pins,
            y = mkBoundaryStubM1 grid numTracks e1.2 e1.1.netId p ∨
            y = mkViaCutRect grid e1.1.netId p.xCol (trackY grid e1.2)) →
          ∀ (fr : List PlacedRect) (k : Nat), tM ∈ fr → 2 ≤ k →
            y ∈ expandBlindFrontier grid.layerViaCut rects k fr := by
        intro y hy fr k htMf hk
        cases k with
        | zero => nomatch hk
        | succ k1 =>
          cases k1 with
          | zero => nomatch Nat.le_of_succ_le_succ hk
          | succ k2 =>
            rcases hy with hT | ⟨p, hp, hS | hV⟩
            · rw [hT]
              exact expandBlindFrontier_mono_self grid.layerViaCut rects (k2 + 2) htM_in htMf
            · let vc := mkViaCutRect grid e1.1.netId p.xCol (trackY grid e1.2)
              let s := mkBoundaryStubM1 grid numTracks e1.2 e1.1.netId p
              have hvc_in : vc ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks vc).mpr
                ⟨e1, he1, Or.inr ⟨p, hp, Or.inr rfl⟩⟩
              have hs_in : s ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks s).mpr
                ⟨e1, he1, Or.inr ⟨p, hp, Or.inl rfl⟩⟩
              have ⟨hEncM1, hEncM2⟩ := hEnc e1 he1 p hp
              have hAdj1 := (rectsAdjViaCutBlind_of_enclosed (rfl : vc.layer = grid.layerViaCut)
                hEncM2 (boundaryVia_wf grid _ _ _)).2
              have hAdj2 := (rectsAdjViaCutBlind_of_enclosed (rfl : vc.layer = grid.layerViaCut)
                hEncM1 (boundaryVia_wf grid _ _ _)).1
              rw [hS]
              have hComp : ∀ (n m : Nat) (f0 : List PlacedRect),
                  expandBlindFrontier grid.layerViaCut rects (n + m) f0 =
                  expandBlindFrontier grid.layerViaCut rects m
                    (expandBlindFrontier grid.layerViaCut rects n f0) := by
                intro n; induction n with
                | zero => intros; rw [Nat.zero_add]; rfl
                | succ n' ih =>
                  intro m f0
                  rw [show n' + 1 + m = (n' + m) + 1 by
                    rw [Nat.add_comm n' 1, Nat.add_assoc 1 n' m, Nat.add_comm 1 (n' + m)]]
                  change expandBlindFrontier grid.layerViaCut rects (n' + m) _ =
                    expandBlindFrontier grid.layerViaCut rects m (expandBlindFrontier grid.layerViaCut rects n' _)
                  exact ih m _
              rw [show k2 + 2 = 1 + (k2 + 1) by rw [Nat.add_comm 1 (k2 + 1)], hComp 1 (k2 + 1) fr]
              have hvc_in1 : vc ∈ expandBlindFrontier grid.layerViaCut rects 1 fr :=
                expandBlindFrontier_step_adj grid.layerViaCut rects hvc_in htMf hAdj1
              exact expandBlindFrontier_step_adj grid.layerViaCut rects hs_in hvc_in1 hAdj2
            · let vc := mkViaCutRect grid e1.1.netId p.xCol (trackY grid e1.2)
              have hvc_in : vc ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks vc).mpr
                ⟨e1, he1, Or.inr ⟨p, hp, Or.inr rfl⟩⟩
              have ⟨_, hEncM2⟩ := hEnc e1 he1 p hp
              have hAdj := (rectsAdjViaCutBlind_of_enclosed (rfl : vc.layer = grid.layerViaCut)
                hEncM2 (boundaryVia_wf grid _ _ _)).2
              rw [hV]
              exact expandBlindFrontier_step_adj grid.layerViaCut rects hvc_in htMf hAdj
      have hComp : ∀ (n m : Nat) (f0 : List PlacedRect),
          expandBlindFrontier grid.layerViaCut rects (n + m) f0 =
          expandBlindFrontier grid.layerViaCut rects m
            (expandBlindFrontier grid.layerViaCut rects n f0) := by
        intro n; induction n with
        | zero => intros; rw [Nat.zero_add]; rfl
        | succ n' ih =>
          intro m f0
          rw [show n' + 1 + m = (n' + m) + 1 by
                    rw [Nat.add_comm n' 1, Nat.add_assoc 1 n' m, Nat.add_comm 1 (n' + m)]]
          change expandBlindFrontier grid.layerViaCut rects (n' + m) _ =
            expandBlindFrontier grid.layerViaCut rects m (expandBlindFrontier grid.layerViaCut rects n' _)
          exact ih m _
      unfold geomViaCutReachableBlind
      cases hge4 : Nat.ble 4 rects.length with
      | true =>
        have h4 : 4 ≤ rects.length := Nat.le_of_ble_eq_true hge4
        have hsplit : rects.length = 2 + (rects.length - 2) := by
          rw [Nat.add_comm 2 _]
          exact (vfgNatSubAddCancel (Nat.le_trans (by decide : 2 ≤ 4) h4)).symm
        have h2rem : 2 ≤ rects.length - 2 := by
          have hsub : 4 - 2 ≤ rects.length - 2 := Nat.sub_le_sub_right h4 2
          exact hsub
        rw [hsplit, hComp 2 (rects.length - 2) [a]]
        have htM_mid := hStepToTrunk a hak 2 (Nat.le_refl 2)
        have hb_end := hStepFromTrunk b hbk _ (rects.length - 2) htM_mid h2rem
        exact list_any_true_of_mem _ hb_end (vfg_placedRect_beq_refl b)
      | false =>
        have hlt4 : rects.length < 4 := by
          cases Nat.lt_or_ge rects.length 4 with
          | inl h => exact h
          | inr g => rw [Nat.ble_eq_true_of_le g] at hge4; cases hge4
        cases hps : e1.1.pins with
        | nil => exact False.elim ((hSelf e1 he1).1 hps)
        | cons p0 psRest =>
          cases psRest with
          | nil =>
            -- Single-pin net: at most 3 rects (tM, s0, vc0), so 2 steps suffice!
            let s0 := mkBoundaryStubM1 grid numTracks e1.2 e1.1.netId p0
            let vc0 := mkViaCutRect grid e1.1.netId p0.xCol (trackY grid e1.2)
            have hs0_in : s0 ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks s0).mpr
              ⟨e1, he1, Or.inr ⟨p0, hps ▸ List.Mem.head _, Or.inl rfl⟩⟩
            have hvc0_in : vc0 ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks vc0).mpr
              ⟨e1, he1, Or.inr ⟨p0, hps ▸ List.Mem.head _, Or.inr rfl⟩⟩
            have hLenGe3 : 3 ≤ rects.length :=
              length_ge_three_of_triple_mem htM_in hs0_in hvc0_in
                (fun e => hg.m1_ne_m2 (congrArg PlacedRect.layer e).symm)
                (fun e => hg.m2_ne_via (congrArg PlacedRect.layer e))
                (fun e => hg.m1_ne_via (congrArg PlacedRect.layer e))
            have ⟨hEncM1, hEncM2⟩ := hEnc e1 he1 p0 (hps ▸ List.Mem.head _)
            have hAdj_sv := (rectsAdjViaCutBlind_of_enclosed (rfl : vc0.layer = grid.layerViaCut)
              hEncM1 (boundaryVia_wf grid _ _ _)).2
            have hAdj_vs := (rectsAdjViaCutBlind_of_enclosed (rfl : vc0.layer = grid.layerViaCut)
              hEncM1 (boundaryVia_wf grid _ _ _)).1
            have hAdj_vt := (rectsAdjViaCutBlind_of_enclosed (rfl : vc0.layer = grid.layerViaCut)
              hEncM2 (boundaryVia_wf grid _ _ _)).1
            have hAdj_tv := (rectsAdjViaCutBlind_of_enclosed (rfl : vc0.layer = grid.layerViaCut)
              hEncM2 (boundaryVia_wf grid _ _ _)).2
            have hsplit : rects.length = 1 + (rects.length - 1) := by
              rw [Nat.add_comm 1 _]
              exact (vfgNatSubAddCancel (Nat.le_trans (by decide : 1 ≤ 3) hLenGe3)).symm
            have hge2 : 2 ≤ rects.length - 1 := Nat.sub_le_sub_right hLenGe3 1
            have hSingle : ∀ (x : PlacedRect), x = tM ∨ x = s0 ∨ x = vc0 →
                vc0 ∈ expandBlindFrontier grid.layerViaCut rects 1 [x] := by
              intro x hx
              rcases hx with hT | hS | hV
              · rw [hT]; exact expandBlindFrontier_step_adj grid.layerViaCut rects hvc0_in (List.Mem.head _) hAdj_tv
              · rw [hS]; exact expandBlindFrontier_step_adj grid.layerViaCut rects hvc0_in (List.Mem.head _) hAdj_sv
              · rw [hV]; exact expandBlindFrontier_mono_self grid.layerViaCut rects 1 hvc0_in (List.Mem.head _)
            have hFromVc : ∀ (y : PlacedRect), y = tM ∨ y = s0 ∨ y = vc0 →
                ∀ fr k, vc0 ∈ fr → 1 ≤ k →
                  y ∈ expandBlindFrontier grid.layerViaCut rects k fr := by
              intro y hy fr k hvf hk
              cases k with
              | zero => nomatch hk
              | succ k' =>
                rcases hy with hT | hS | hV
                · rw [hT]; exact expandBlindFrontier_step_adj grid.layerViaCut rects htM_in hvf hAdj_vt
                · rw [hS]; exact expandBlindFrontier_step_adj grid.layerViaCut rects hs0_in hvf hAdj_vs
                · rw [hV]; exact expandBlindFrontier_mono_self grid.layerViaCut rects (k' + 1) hvc0_in hvf
            have ha' : a = tM ∨ a = s0 ∨ a = vc0 := by
              rcases hak with hT | ⟨p, hp, hSV⟩
              · exact Or.inl hT
              · rw [hps] at hp; cases hp with
                | head => cases hSV with | inl h => exact Or.inr (Or.inl h) | inr h => exact Or.inr (Or.inr h)
                | tail _ h0 => nomatch h0
            have hb' : b = tM ∨ b = s0 ∨ b = vc0 := by
              rcases hbk with hT | ⟨p, hp, hSV⟩
              · exact Or.inl hT
              · rw [hps] at hp; cases hp with
                | head => cases hSV with | inl h => exact Or.inr (Or.inl h) | inr h => exact Or.inr (Or.inr h)
                | tail _ h0 => nomatch h0
            rw [hsplit, hComp 1 (rects.length - 1) [a]]
            have hvc_mid := hSingle a ha'
            have hb_end := hFromVc b hb' _ (rects.length - 1) hvc_mid
              (Nat.le_trans (by decide : 1 ≤ 2) hge2)
            exact list_any_true_of_mem _ hb_end (vfg_placedRect_beq_refl b)
          | cons p1 psRest2 =>
            -- ≥2 pins => ≥5 distinct rects, contradicting rects.length < 4!
            let s0 := mkBoundaryStubM1 grid numTracks e1.2 e1.1.netId p0
            let vc0 := mkViaCutRect grid e1.1.netId p0.xCol (trackY grid e1.2)
            let s1 := mkBoundaryStubM1 grid numTracks e1.2 e1.1.netId p1
            let vc1 := mkViaCutRect grid e1.1.netId p1.xCol (trackY grid e1.2)
            have hs0_in : s0 ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks s0).mpr
              ⟨e1, he1, Or.inr ⟨p0, hps ▸ List.Mem.head _, Or.inl rfl⟩⟩
            have hvc0_in : vc0 ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks vc0).mpr
              ⟨e1, he1, Or.inr ⟨p0, hps ▸ List.Mem.head _, Or.inr rfl⟩⟩
            have hs1_in : s1 ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks s1).mpr
              ⟨e1, he1, Or.inr ⟨p1, hps ▸ List.Mem.tail _ (List.Mem.head _), Or.inl rfl⟩⟩
            have hvc1_in : vc1 ∈ rects := (mem_emitBoundaryChannelRects_iff grid numTracks vc1).mpr
              ⟨e1, he1, Or.inr ⟨p1, hps ▸ List.Mem.tail _ (List.Mem.head _), Or.inr rfl⟩⟩
            have hcolNe : p0.xCol ≠ p1.xCol := by
              have hnd := (hSelf e1 he1).2.2
              rw [hps] at hnd
              exact hnd.1 p1.xCol (List.Mem.head _)
            have hposX : 0 < grid.colPitchX := Nat.lt_of_lt_of_le hg.wWire_pos
              (Nat.le_trans (Nat.le_add_right _ _) hg.pitchX_drc)
            have h5 : 5 ≤ rects.length := vfg_length_ge_five_of_distinct tM s0 vc0 s1 vc1 rects
              htM_in hs0_in hvc0_in hs1_in hvc1_in
              (fun e => hg.m1_ne_m2 (congrArg PlacedRect.layer e).symm)
              (fun e => hg.m2_ne_via (congrArg PlacedRect.layer e))
              (fun e => hg.m1_ne_m2 (congrArg PlacedRect.layer e).symm)
              (fun e => hg.m2_ne_via (congrArg PlacedRect.layer e))
              (fun e => hg.m1_ne_via (congrArg PlacedRect.layer e))
              (fun e => hcolNe (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposX (congrArg PlacedRect.xLo e)))
              (fun e => hg.m1_ne_via (congrArg PlacedRect.layer e))
              (fun e => hg.m1_ne_via (congrArg PlacedRect.layer e).symm)
              (fun e => hcolNe (_root_.AxiomaticCircuits.shared_602_fl_nat_mul_right_cancel hposX
                (_root_.AxiomaticCircuits.shared_983_z_add_right_cancel (congrArg PlacedRect.xLo e))))
              (fun e => hg.m1_ne_via (congrArg PlacedRect.layer e))
            exact False.elim (Nat.not_lt_of_ge h5 (Nat.lt_trans hlt4 (Nat.lt_succ_self 4)))
  exact ⟨hDrc, hEnc, hPinCov, hNoPhantom, hBlindIff⟩

/-- **Concrete G2/G3/G4 Witness**: 3-net channel with a **3-pin net** (Net 1) and **3 shared
    columns** (`0`, `2`, `3`) between distinct top/bottom nets satisfying VCG order `tr0 < tr1 < tr2`. -/
def demoSharedColMultiPinChannel : List (BoundaryPinNet × Nat) :=
  [ ({ netId := 1, pins := [{ xCol := 0, side := .bot }, { xCol := 2, side := .bot }, { xCol := 4, side := .bot }] }, 0)
  , ({ netId := 2, pins := [{ xCol := 0, side := .top }, { xCol := 3, side := .bot }] }, 1)
  , ({ netId := 3, pins := [{ xCol := 2, side := .top }, { xCol := 3, side := .top }] }, 2) ]

theorem demoSharedColMultiPinChannel_valid :
    ValidBoundaryAssignment sky130FullDrcChannelGrid 3 demoSharedColMultiPinChannel := by
  have hNoDup1 : VfgNoDup [0, 2, 4] := by
    refine ⟨?_, ?_, ?_, True.intro⟩
    · intro y hy; cases hy with | head => decide | tail _ h => cases h with | head => decide | tail _ h0 => nomatch h0
    · intro y hy; cases hy with | head => decide | tail _ h0 => nomatch h0
    · intro _ h; nomatch h
  have hNoDup2 : VfgNoDup [0, 3] := by
    refine ⟨?_, ?_, True.intro⟩
    · intro y hy; cases hy with | head => decide | tail _ h0 => nomatch h0
    · intro _ h; nomatch h
  have hNoDup3 : VfgNoDup [2, 3] := by
    refine ⟨?_, ?_, True.intro⟩
    · intro y hy; cases hy with | head => decide | tail _ h0 => nomatch h0
    · intro _ h; nomatch h
  have hVcg12 : ∀ p1 ∈ ([{ xCol := 0, side := .bot }, { xCol := 2, side := .bot }, { xCol := 4, side := .bot }] : List BoundaryPin),
      ∀ p2 ∈ ([{ xCol := 0, side := .top }, { xCol := 3, side := .bot }] : List BoundaryPin), p1.xCol = p2.xCol →
      (p1.side = .bot ∧ p2.side = .top ∧ 0 < 1) ∨ (p1.side = .top ∧ p2.side = .bot ∧ 1 < 0) := by
    intro p1 hp1 p2 hp2 hx
    cases hp1 with
    | head => cases hp2 with
      | head => exact Or.inl ⟨rfl, rfl, by decide⟩
      | tail _ h => cases h with | head => exact absurd hx (by decide) | tail _ h0 => nomatch h0
    | tail _ h1 => cases h1 with
      | head => cases hp2 with
        | head => exact absurd hx (by decide)
        | tail _ h => cases h with | head => exact absurd hx (by decide) | tail _ h0 => nomatch h0
      | tail _ h2 => cases h2 with
        | head => cases hp2 with
          | head => exact absurd hx (by decide)
          | tail _ h => cases h with | head => exact absurd hx (by decide) | tail _ h0 => nomatch h0
        | tail _ h0 => nomatch h0
  have hVcg13 : ∀ p1 ∈ ([{ xCol := 0, side := .bot }, { xCol := 2, side := .bot }, { xCol := 4, side := .bot }] : List BoundaryPin),
      ∀ p2 ∈ ([{ xCol := 2, side := .top }, { xCol := 3, side := .top }] : List BoundaryPin), p1.xCol = p2.xCol →
      (p1.side = .bot ∧ p2.side = .top ∧ 0 < 2) ∨ (p1.side = .top ∧ p2.side = .bot ∧ 2 < 0) := by
    intro p1 hp1 p2 hp2 hx
    cases hp1 with
    | head => cases hp2 with
      | head => exact absurd hx (by decide)
      | tail _ h => cases h with | head => exact absurd hx (by decide) | tail _ h0 => nomatch h0
    | tail _ h1 => cases h1 with
      | head => cases hp2 with
        | head => exact Or.inl ⟨rfl, rfl, by decide⟩
        | tail _ h => cases h with | head => exact absurd hx (by decide) | tail _ h0 => nomatch h0
      | tail _ h2 => cases h2 with
        | head => cases hp2 with
          | head => exact absurd hx (by decide)
          | tail _ h => cases h with | head => exact absurd hx (by decide) | tail _ h0 => nomatch h0
        | tail _ h0 => nomatch h0
  have hVcg23 : ∀ p1 ∈ ([{ xCol := 0, side := .top }, { xCol := 3, side := .bot }] : List BoundaryPin),
      ∀ p2 ∈ ([{ xCol := 2, side := .top }, { xCol := 3, side := .top }] : List BoundaryPin), p1.xCol = p2.xCol →
      (p1.side = .bot ∧ p2.side = .top ∧ 1 < 2) ∨ (p1.side = .top ∧ p2.side = .bot ∧ 2 < 1) := by
    intro p1 hp1 p2 hp2 hx
    cases hp1 with
    | head => cases hp2 with
      | head => exact absurd hx (by decide)
      | tail _ h => cases h with | head => exact absurd hx (by decide) | tail _ h0 => nomatch h0
    | tail _ h1 => cases h1 with
      | head => cases hp2 with
        | head => exact absurd hx (by decide)
        | tail _ h => cases h with | head => exact Or.inl ⟨rfl, rfl, by decide⟩ | tail _ h0 => nomatch h0
      | tail _ h0 => nomatch h0
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    cases he with
    | head => exact ⟨by decide, by decide, hNoDup1⟩
    | tail _ he1 => cases he1 with
      | head => exact ⟨by decide, by decide, hNoDup2⟩
      | tail _ he2 => cases he2 with
        | head => exact ⟨by decide, by decide, hNoDup3⟩
        | tail _ h0 => nomatch h0
  · intro e1 he1 e2 he2 hne
    cases he1 with
    | head => cases he2 with
      | head => exact False.elim (hne rfl)
      | tail _ he21 => cases he21 with
        | head => exact ⟨by decide, (fun h => absurd h (by decide)), hVcg12⟩
        | tail _ he22 => cases he22 with
          | head => exact ⟨by decide, (fun h => absurd h (by decide)), hVcg13⟩
          | tail _ h0 => nomatch h0
    | tail _ he11 => cases he11 with
      | head => cases he2 with
        | head =>
          refine ⟨by decide, (fun h => absurd h (by decide)), fun p1 hp1 p2 hp2 hx => ?_⟩
          cases hVcg12 p2 hp2 p1 hp1 hx.symm with
          | inl h => exact Or.inr ⟨h.2.1, h.1, h.2.2⟩
          | inr h => exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
        | tail _ he21 => cases he21 with
          | head => exact False.elim (hne rfl)
          | tail _ he22 => cases he22 with
            | head => exact ⟨by decide, (fun h => absurd h (by decide)), hVcg23⟩
            | tail _ h0 => nomatch h0
      | tail _ he12 => cases he12 with
        | head => cases he2 with
          | head =>
            refine ⟨by decide, (fun h => absurd h (by decide)), fun p1 hp1 p2 hp2 hx => ?_⟩
            cases hVcg13 p2 hp2 p1 hp1 hx.symm with
            | inl h => exact Or.inr ⟨h.2.1, h.1, h.2.2⟩
            | inr h => exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
          | tail _ he21 => cases he21 with
            | head =>
              refine ⟨by decide, (fun h => absurd h (by decide)), fun p1 hp1 p2 hp2 hx => ?_⟩
              cases hVcg23 p2 hp2 p1 hp1 hx.symm with
              | inl h => exact Or.inr ⟨h.2.1, h.1, h.2.2⟩
              | inr h => exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
            | tail _ he22 => cases he22 with
              | head => exact False.elim (hne rfl)
              | tail _ h0 => nomatch h0
        | tail _ h0 => nomatch h0
  · refine ⟨?_, ?_, ?_, True.intro⟩
    · intro y hy; cases hy with | head => decide | tail _ h => cases h with | head => decide | tail _ h0 => nomatch h0
    · intro y hy; cases hy with | head => decide | tail _ h0 => nomatch h0
    · intro _ h; nomatch h

/-- **Concrete G2/G3/G4 Verification Witness**: proves positive `140 nm` SKY130 DRC spacing,
    4-sided `55 nm` via enclosure, terminal pin coverage, zero phantom geometry, and tag-blind
    LVS isomorphism on `demoSharedColMultiPinChannel`. -/
theorem demoSharedColMultiPinChannel_verified :
    let rects := emitBoundaryChannelRects sky130FullDrcChannelGrid 3 demoSharedColMultiPinChannel
    drcPairwiseClear 140 rects ∧
    (∀ a b : PlacedRect, a ∈ rects → b ∈ rects →
      (geomViaCutReachableBlind sky130FullDrcChannelGrid.layerViaCut rects a b = true ↔
        a.netId = b.netId)) := by
  have h := boundary_channel_drc_enclosure_and_blind_lvs
    sky130FullDrcChannelGrid sky130FullDrcChannelGrid_valid 3
    demoSharedColMultiPinChannel demoSharedColMultiPinChannel_valid
  exact ⟨h.1, h.2.2.2.2⟩


/-! ## Part 8: G5 Strict Calma GDSII v6.0 `List UInt8` Binary Codec (`SREF`, `PROPATTR`/`PROPVALUE`, Even-Length NUL-Padded Strings, `< 2^31` Signed `Int32`) -/

/-- Valid Calma GDSII v6.0 ASCII string: NUL-free bytes `< 256` and even-padded record
    length strictly below `65536`. -/
def ValidGdsAsciiString (cs : List Char) : Prop :=
  4 + cs.length + 1 < 65536 ∧ (∀ c ∈ cs, 0 < c.toNat ∧ c.toNat < 256)

/-- Even-length byte count for a GDSII ASCII string payload. -/
def evenPadLen (n : Nat) : Nat :=
  if n % 2 == 0 then n else n + 1

/-- Encode an ASCII string into an **even-length** Calma GDSII v6.0 record, appending a
    single `0x00` pad byte when `cs.length` is odd. -/
def encodeEvenGdsStringRec (recType : List Nat) (cs : List Char) : List Nat :=
  if cs.length % 2 == 0 then
    encodeU16BE (4 + cs.length) ++ recType ++ cs.map Char.toNat
  else
    encodeU16BE (4 + cs.length + 1) ++ recType ++ cs.map Char.toNat ++ [0]

private def stripOneTrailingZero : List Nat → List Nat
  | [] => []
  | [x] => if x == 0 then [] else [x]
  | x :: y :: rest => x :: stripOneTrailingZero (y :: rest)

private theorem stripOneTrailingZero_of_nonzero :
    ∀ {xs : List Nat}, (∀ x ∈ xs, 0 < x) → stripOneTrailingZero xs = xs
  | [], _ => rfl
  | [x], h => by
    change (if x == 0 then [] else [x]) = [x]
    cases x with
    | zero => exact False.elim (Nat.lt_irrefl 0 (h 0 (List.Mem.head _)))
    | succ _ => rfl
  | x :: y :: rest, h => by
    change x :: stripOneTrailingZero (y :: rest) = x :: y :: rest
    rw [stripOneTrailingZero_of_nonzero (fun z hz => h z (List.Mem.tail _ hz))]

private theorem stripOneTrailingZero_append_zero :
    ∀ {xs : List Nat}, (∀ x ∈ xs, 0 < x) → stripOneTrailingZero (xs ++ [0]) = xs
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: rest, h => by
    change x :: stripOneTrailingZero ((y :: rest) ++ [0]) = x :: y :: rest
    rw [stripOneTrailingZero_append_zero (fun z hz => h z (List.Mem.tail _ hz))]

private def vfgTakeN {α : Type} : Nat → List α → Option (List α × List α)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    match vfgTakeN n xs with
    | some (pre, rest) => some (x :: pre, rest)
    | none => none

private theorem vfgTakeN_append {α : Type} :
    ∀ (xs rest : List α), vfgTakeN xs.length (xs ++ rest) = some (xs, rest)
  | [], _ => rfl
  | x :: tl, rest => by
    change (match vfgTakeN tl.length (tl ++ rest) with
      | some (pre, r) => some (x :: pre, r)
      | none => none) = some (x :: tl, rest)
    rw [vfgTakeN_append tl rest]

private def vfgExpectBytes : List Nat → List Nat → Option (List Nat)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, x :: xs => if p == x then vfgExpectBytes ps xs else none

private theorem vfgExpectBytes_append :
    ∀ (pre rest : List Nat), vfgExpectBytes pre (pre ++ rest) = some rest
  | [], _ => rfl
  | p :: ps, rest => by
    change (if p == p then vfgExpectBytes ps (ps ++ rest) else none) = some rest
    rw [vfg_nat_beq_refl p, if_pos rfl, vfgExpectBytes_append ps rest]

private def vfgDecodeU16BE : List Nat → Option (Nat × List Nat)
  | b0 :: b1 :: rest => some (b0 * 256 + b1, rest)
  | _ => none

private theorem vfgDecodeU16BE_encodeU16BE (n : Nat) (rest : List Nat) :
    vfgDecodeU16BE (encodeU16BE n ++ rest) = some (n, rest) := by
  unfold encodeU16BE vfgDecodeU16BE
  change some (ediv n 256 * 256 + emod n 256, rest) = some (n, rest)
  rw [Nat.mul_comm (ediv n 256) 256, ediv_mod_spec n 256 (by decide)]


/-- Decode an **even-length** Calma GDSII v6.0 ASCII string record, rejecting odd record lengths
    and stripping at most one trailing `0x00` pad byte. -/
def decodeEvenGdsStringRec (recType : List Nat) (bs : List Nat) : Option (List Char × List Nat) :=
  match vfgDecodeU16BE bs with
  | some (totalLen, r1) =>
    if (totalLen < 4) || (totalLen % 2 != 0) then none
    else
      match vfgExpectBytes recType r1 with
      | some r2 =>
        match vfgTakeN (totalLen - 4) r2 with
        | some (raw, r3) => some ((stripOneTrailingZero raw).map Char.ofNat, r3)
        | none => none
      | none => none
  | none => none




private theorem vfg_map_charToNat_pos {cs : List Char}
    (h : ∀ c ∈ cs, 0 < c.toNat ∧ c.toNat < 256) :
    ∀ x ∈ cs.map Char.toNat, 0 < x := by
  induction cs with
  | nil => intro _ hx; nomatch hx
  | cons c tl ih =>
    intro x hx
    cases hx with
    | head => exact (h c (List.Mem.head _)).1
    | tail _ htl => exact ih (fun d hd => h d (List.Mem.tail _ hd)) x htl


private theorem vfg_four_add_mod_two (n : Nat) : (4 + n) % 2 = n % 2 := by
  rw [Nat.add_comm 4 n]
  exact vfg_mod_two_add_four n

private theorem vfg_encodeU16BE_lt_256 {n : Nat} (h : n < 65536) :
    ∀ b ∈ encodeU16BE n, b < 256 := by
  intro b hb
  unfold encodeU16BE at hb
  cases hb with
  | head =>
    have hmul : 256 * ediv n 256 ≤ n := by
      have hle : 256 * ediv n 256 ≤ 256 * ediv n 256 + emod n 256 := Nat.le_add_right _ _
      rwa [ediv_mod_spec n 256 (by decide)] at hle
    cases Nat.lt_or_ge (ediv n 256) 256 with
    | inl hlt => exact hlt
    | inr hge =>
      have h65536 : 65536 ≤ 256 * ediv n 256 := Nat.mul_le_mul_left 256 hge
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h65536 hmul) h)
  | tail _ htl =>
    cases htl with
    | head => exact emod_lt n 256 (by decide)
    | tail _ h0 => nomatch h0

private theorem vfg_encodeU32BE_lt_256 {n : Nat} (h : n < 4294967296) :
    ∀ b ∈ encodeU32BE n, b < 256 := by
  intro b hb
  unfold encodeU32BE at hb
  cases vfg_mem_append_iff.mp hb with
  | inl hhi =>
    have hdiv : ediv n 65536 < 65536 := by
      have hmul : 65536 * ediv n 65536 ≤ n := by
        have hle : 65536 * ediv n 65536 ≤ 65536 * ediv n 65536 + emod n 65536 := Nat.le_add_right _ _
        rwa [ediv_mod_spec n 65536 (by decide)] at hle
      cases Nat.lt_or_ge (ediv n 65536) 65536 with
      | inl hlt => exact hlt
      | inr hge =>
        have hbig : 4294967296 ≤ 65536 * ediv n 65536 := Nat.mul_le_mul_left 65536 hge
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hbig hmul) h)
    exact vfg_encodeU16BE_lt_256 hdiv b hhi
  | inr hlo =>
    exact vfg_encodeU16BE_lt_256 (emod_lt n 65536 (by decide)) b hlo

private theorem vfg_all_lt_append {xs ys : List Nat} {bound : Nat}
    (hx : ∀ b ∈ xs, b < bound) (hy : ∀ b ∈ ys, b < bound) :
    ∀ b ∈ xs ++ ys, b < bound := by
  intro b hb
  cases vfg_mem_append_iff.mp hb with
  | inl h1 => exact hx b h1
  | inr h2 => exact hy b h2

private theorem encodeEvenGdsStringRec_len_even (recType : List Nat) (hrec : recType.length = 2)
    (cs : List Char) :
    (encodeEvenGdsStringRec recType cs).length % 2 = 0 := by
  unfold encodeEvenGdsStringRec
  cases hmod : (cs.length % 2 == 0) with
  | true =>
    rw [if_pos rfl]
    have hlen : (encodeU16BE (4 + cs.length) ++ recType ++ cs.map Char.toNat).length =
        2 + 2 + cs.length := by
      rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, _root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, hrec, _root_.AxiomaticCircuits.VerifiedFoundry.shared_457_map_charToNat_len]
      rfl
    rw [hlen]
    have hmod0 : cs.length % 2 = 0 := vfg_nat_eq_of_beq hmod
    rw [vfg_four_add_mod_two, hmod0]
  | false =>
    rw [if_neg Bool.false_ne_true]
    have hlen : (encodeU16BE (4 + cs.length + 1) ++ recType ++ cs.map Char.toNat ++ [0]).length =
        2 + 2 + cs.length + 1 := by
      rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, _root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, _root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, hrec, _root_.AxiomaticCircuits.VerifiedFoundry.shared_457_map_charToNat_len]
      rfl
    rw [hlen]
    have hne0 : cs.length % 2 ≠ 0 := fun e => by
      rw [e, vfg_nat_beq_refl 0] at hmod; cases hmod
    have h1 : cs.length % 2 = 1 := by
      cases hm : cs.length % 2 with
      | zero => exact False.elim (hne0 hm)
      | succ k =>
        cases k with
        | zero => rfl
        | succ m =>
          have hlt := Nat.mod_lt cs.length (by decide : 0 < 2)
          rw [hm] at hlt
          exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hlt)
    rw [Nat.add_assoc (2 + 2) cs.length 1, show 2 + 2 = 4 from rfl, vfg_four_add_mod_two]; exact vfg_mod_two_odd_add_one h1

private theorem encodeEvenGdsStringRec_lt_256 (recType : List Nat)
    (hrec : ∀ b ∈ recType, b < 256) (cs : List Char) (hcs : ValidGdsAsciiString cs) :
    ∀ b ∈ encodeEvenGdsStringRec recType cs, b < 256 := by
  unfold encodeEvenGdsStringRec
  have hChars : ∀ b ∈ cs.map Char.toNat, b < 256 := by
    induction cs with
    | nil => intro _ h; nomatch h
    | cons c tl ih =>
      intro b hb
      cases hb with
      | head => exact (hcs.2 c (List.Mem.head _)).2
      | tail _ htl =>
        exact ih ⟨Nat.lt_trans (Nat.lt_succ_self _) hcs.1,
                  fun d hd => hcs.2 d (List.Mem.tail _ hd)⟩ b htl
  cases (cs.length % 2 == 0) with
  | true =>
    rw [if_pos rfl]
    have hlen : 4 + cs.length < 65536 := Nat.lt_trans (Nat.lt_succ_self _) hcs.1
    exact vfg_all_lt_append
      (vfg_all_lt_append (vfg_encodeU16BE_lt_256 hlen) hrec) hChars
  | false =>
    rw [if_neg Bool.false_ne_true]
    exact vfg_all_lt_append
      (vfg_all_lt_append (vfg_all_lt_append (vfg_encodeU16BE_lt_256 hcs.1) hrec) hChars)
      (fun b hb => by cases hb with | head => decide | tail _ h => nomatch h)

private theorem decodeEvenGdsStringRec_encode (recType : List Nat) (cs : List Char)
    (rest : List Nat) (hcs : ValidGdsAsciiString cs) :
    decodeEvenGdsStringRec recType (encodeEvenGdsStringRec recType cs ++ rest) = some (cs, rest) := by
  unfold encodeEvenGdsStringRec decodeEvenGdsStringRec
  have hPos := vfg_map_charToNat_pos hcs.2
  cases hmod : (cs.length % 2 == 0) with
  | true =>
    rw [if_pos rfl, _root_.AxiomaticCircuits.shared_809_list_append_assoc, _root_.AxiomaticCircuits.shared_809_list_append_assoc, vfgDecodeU16BE_encodeU16BE]
    dsimp only
    have hNotLt : ¬ (4 + cs.length < 4) := Nat.not_lt_of_ge (Nat.le_add_right 4 cs.length)
    have hmod0 : cs.length % 2 = 0 := vfg_nat_eq_of_beq hmod
    have hEven : (4 + cs.length) % 2 = 0 := (vfg_four_add_mod_two cs.length).trans hmod0
    rw [show ((4 + cs.length < 4) || ((4 + cs.length) % 2 != 0)) = false by
          rw [decide_eq_false hNotLt, hEven, vfg_nat_bne_false_refl 0]; rfl]
    rw [if_neg Bool.false_ne_true, vfgExpectBytes_append]
    dsimp only
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_461_z_four_add_sub_four, ← _root_.AxiomaticCircuits.VerifiedFoundry.shared_457_map_charToNat_len cs, vfgTakeN_append]
    dsimp only
    rw [stripOneTrailingZero_of_nonzero hPos, _root_.AxiomaticCircuits.VerifiedFoundry.shared_913_map_charOfNat_toNat]
  | false =>
    rw [if_neg Bool.false_ne_true]
    rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc, _root_.AxiomaticCircuits.shared_809_list_append_assoc, _root_.AxiomaticCircuits.shared_809_list_append_assoc, vfgDecodeU16BE_encodeU16BE]
    dsimp only
    have hNotLt : ¬ (4 + cs.length + 1 < 4) :=
      Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right 4 cs.length) (Nat.le_succ _))
    have hne0 : cs.length % 2 ≠ 0 := fun e => by
      rw [e, vfg_nat_beq_refl 0] at hmod; cases hmod
    have h1 : cs.length % 2 = 1 := by
      cases hm : cs.length % 2 with
      | zero => exact False.elim (hne0 hm)
      | succ k =>
        cases k with
        | zero => rfl
        | succ m =>
          have hlt := Nat.mod_lt cs.length (by decide : 0 < 2)
          rw [hm] at hlt
          exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hlt)
    have hEven : (4 + cs.length + 1) % 2 = 0 := by
      rw [Nat.add_assoc 4 cs.length 1, vfg_four_add_mod_two]; exact vfg_mod_two_odd_add_one h1
    rw [show ((4 + cs.length + 1 < 4) || ((4 + cs.length + 1) % 2 != 0)) = false by
          rw [decide_eq_false hNotLt, hEven, vfg_nat_bne_false_refl 0]; rfl]
    rw [if_neg Bool.false_ne_true, vfgExpectBytes_append]
    dsimp only
    rw [show (4 + cs.length + 1) - 4 = cs.length + 1 by
          rw [Nat.add_assoc 4 cs.length 1, _root_.AxiomaticCircuits.VerifiedFoundry.shared_461_z_four_add_sub_four]]
    rw [show cs.length + 1 = (cs.map Char.toNat ++ [0]).length by
          rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, _root_.AxiomaticCircuits.VerifiedFoundry.shared_457_map_charToNat_len]; rfl]
    rw [← _root_.AxiomaticCircuits.shared_809_list_append_assoc (cs.map Char.toNat) [0] rest, vfgTakeN_append]
    dsimp only
    rw [stripOneTrailingZero_append_zero hPos, _root_.AxiomaticCircuits.VerifiedFoundry.shared_913_map_charOfNat_toNat]

/-- Hierarchical Calma GDSII v6.0 `SREF` structure reference (`SREF` + `SNAME` + `XY` + `ENDEL`). -/
structure StrictGdsSref where
  name : List Char
  x    : Nat
  y    : Nat
deriving Repr, DecidableEq

/-- Strict Calma GDSII v6.0 `BOUNDARY` rectangle using standard `PROPATTR` (`0x2B02`) and
    even-padded ASCII `PROPVALUE` (`0x2C06`). -/
structure StrictGdsRect where
  rect     : PlacedRect
  propAttr : Nat
  propVal  : List Char
deriving Repr, DecidableEq

/-- Hierarchical strict GDSII v6.0 cell specification (`BGNSTR` .. `SREF`s .. `BOUNDARY`s .. `ENDSTR`). -/
structure StrictGdsStructureSpec where
  name  : List Char
  rects : List StrictGdsRect
  srefs : List StrictGdsSref
deriving Repr, DecidableEq

/-- Complete strict Calma GDSII v6.0 library specification (`HEADER` .. `ENDLIB`). -/
structure StrictGdsLibrarySpec where
  libName    : List Char
  structures : List StrictGdsStructureSpec
deriving Repr, DecidableEq

/-- Validity predicate guaranteeing every emitted byte is `< 256`, every coordinate fits
    non-negative signed 32-bit two's-complement (`< 2^31`), every `LAYER`/`DATATYPE`/`PROPATTR`
    fits signed 16-bit (`< 32768`), and every ASCII string is NUL-free and `< 65530` bytes. -/
def ValidStrictGdsRect (r : StrictGdsRect) : Prop :=
  r.rect.layer < 32768 ∧
  r.rect.datatype < 32768 ∧
  r.rect.xLo < 2147483648 ∧
  r.rect.yLo < 2147483648 ∧
  r.rect.xHi < 2147483648 ∧
  r.rect.yHi < 2147483648 ∧
  r.propAttr < 32768 ∧
  ValidGdsAsciiString r.propVal

def ValidStrictGdsSref (sr : StrictGdsSref) : Prop :=
  ValidGdsAsciiString sr.name ∧ sr.x < 2147483648 ∧ sr.y < 2147483648

def ValidStrictGdsStructure (s : StrictGdsStructureSpec) : Prop :=
  ValidGdsAsciiString s.name ∧
  (∀ r ∈ s.rects, ValidStrictGdsRect r) ∧
  (∀ sr ∈ s.srefs, ValidStrictGdsSref sr)

def ValidStrictGdsLibrary (lib : StrictGdsLibrarySpec) : Prop :=
  ValidGdsAsciiString lib.libName ∧
  (∀ s ∈ lib.structures, ValidStrictGdsStructure s)

private def sGdsHeaderRec   : List Nat := [0x00, 0x06, 0x00, 0x02, 0x02, 0x58]
private def sGdsBgnLibRec   : List Nat := [0x00, 0x1C, 0x01, 0x02] ++ List.replicate 24 0
private def sGdsUnitsRec    : List Nat :=
  [0x00, 0x14, 0x03, 0x05,
   0x3E, 0x41, 0x89, 0x37, 0x4B, 0xC6, 0xA7, 0xEF,
   0x39, 0x44, 0xB8, 0x2F, 0xA0, 0x9B, 0x5A, 0x51]
private def sGdsBgnStrRec   : List Nat := [0x00, 0x1C, 0x05, 0x02] ++ List.replicate 24 0
private def sGdsBoundaryRec : List Nat := [0x00, 0x04, 0x08, 0x00]
private def sGdsSrefRec     : List Nat := [0x00, 0x04, 0x0A, 0x00]
private def sGdsEndElRec    : List Nat := [0x00, 0x04, 0x11, 0x00]
private def sGdsEndStrRec   : List Nat := [0x00, 0x04, 0x07, 0x00]
private def sGdsEndLibRec   : List Nat := [0x00, 0x04, 0x04, 0x00]

/-- Encode a strict Calma GDSII v6.0 `BOUNDARY` element with `PROPATTR` (`0x2B02`) and
    even-padded `PROPVALUE` (`0x2C06`). -/
def encodeStrictGdsRect (r : StrictGdsRect) : List Nat :=
  sGdsBoundaryRec ++
  [0x00, 0x06, 0x0D, 0x02] ++ encodeU16BE r.rect.layer ++
  [0x00, 0x06, 0x0E, 0x02] ++ encodeU16BE r.rect.datatype ++
  [0x00, 0x2C, 0x10, 0x03] ++
  encodeU32BE r.rect.xLo ++ encodeU32BE r.rect.yLo ++
  encodeU32BE r.rect.xHi ++ encodeU32BE r.rect.yLo ++
  encodeU32BE r.rect.xHi ++ encodeU32BE r.rect.yHi ++
  encodeU32BE r.rect.xLo ++ encodeU32BE r.rect.yHi ++
  encodeU32BE r.rect.xLo ++ encodeU32BE r.rect.yLo ++
  [0x00, 0x06, 0x2B, 0x02] ++ encodeU16BE r.propAttr ++
  encodeEvenGdsStringRec [0x2C, 0x06] r.propVal ++
  sGdsEndElRec

/-- Encode a strict Calma GDSII v6.0 `SREF` structure reference (`0x0A00` + `SNAME` + `XY`). -/
def encodeStrictGdsSref (sr : StrictGdsSref) : List Nat :=
  sGdsSrefRec ++
  encodeEvenGdsStringRec [0x12, 0x06] sr.name ++
  [0x00, 0x0C, 0x10, 0x03] ++
  encodeU32BE sr.x ++ encodeU32BE sr.y ++
  sGdsEndElRec

private def vfgDecodeU32Pair (bs : List Nat) : Option (Nat × Nat × List Nat) :=
  match decodeU32BE bs with
  | none => none
  | some (x, r1) =>
    match decodeU32BE r1 with
    | none => none
    | some (y, r2) => some (x, y, r2)

private theorem vfgDecodeU32Pair_encode (x y : Nat) (rest : List Nat) :
    vfgDecodeU32Pair (encodeU32BE x ++ (encodeU32BE y ++ rest)) = some (x, y, rest) := by
  unfold vfgDecodeU32Pair
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_996_decodeU32BE_encodeU32BE]; dsimp only
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_996_decodeU32BE_encodeU32BE]

/-- Decode a strict Calma GDSII v6.0 `BOUNDARY` element with `PROPATTR`/`PROPVALUE`. -/
def decodeStrictGdsRect (bs : List Nat) : Option (StrictGdsRect × List Nat) :=
  match vfgExpectBytes sGdsBoundaryRec bs with
  | none => none
  | some r0 =>
    match vfgExpectBytes [0x00, 0x06, 0x0D, 0x02] r0 with
    | none => none
    | some r1 =>
      match vfgDecodeU16BE r1 with
      | none => none
      | some (layer, r2) =>
        match vfgExpectBytes [0x00, 0x06, 0x0E, 0x02] r2 with
        | none => none
        | some r3 =>
          match vfgDecodeU16BE r3 with
          | none => none
          | some (dtype, r4) =>
            match vfgExpectBytes [0x00, 0x2C, 0x10, 0x03] r4 with
            | none => none
            | some r5 =>
              match vfgDecodeU32Pair r5 with
              | none => none
              | some (x0, y0, r6) =>
                match vfgDecodeU32Pair r6 with
                | none => none
                | some (x1, y1, r7) =>
                  match vfgDecodeU32Pair r7 with
                  | none => none
                  | some (x2, y2, r8) =>
                    match vfgDecodeU32Pair r8 with
                    | none => none
                    | some (x3, y3, r9) =>
                      match vfgDecodeU32Pair r9 with
                      | none => none
                      | some (x4, y4, r10) =>
                        match vfgExpectBytes [0x00, 0x06, 0x2B, 0x02] r10 with
                        | none => none
                        | some r11 =>
                          match vfgDecodeU16BE r11 with
                          | none => none
                          | some (pAttr, r12) =>
                            match decodeEvenGdsStringRec [0x2C, 0x06] r12 with
                            | none => none
                            | some (pVal, r13) =>
                              match vfgExpectBytes sGdsEndElRec r13 with
                              | none => none
                              | some rest =>
                                if (x0 == x4) && (y0 == y4) && (y0 == y1) &&
                                   (x1 == x2) && (y2 == y3) && (x3 == x0) then
                                  some ({ rect := { layer := layer, datatype := dtype, netId := 0
                                                    xLo := x0, yLo := y0, xHi := x1, yHi := y2 }
                                          propAttr := pAttr, propVal := pVal }, rest)
                                else none

/-- Decode a strict Calma GDSII v6.0 `SREF` structure reference. -/
def decodeStrictGdsSref (bs : List Nat) : Option (StrictGdsSref × List Nat) :=
  match vfgExpectBytes sGdsSrefRec bs with
  | none => none
  | some r0 =>
    match decodeEvenGdsStringRec [0x12, 0x06] r0 with
    | none => none
    | some (nm, r1) =>
      match vfgExpectBytes [0x00, 0x0C, 0x10, 0x03] r1 with
      | none => none
      | some r2 =>
        match vfgDecodeU32Pair r2 with
        | none => none
        | some (x, y, r3) =>
          match vfgExpectBytes sGdsEndElRec r3 with
          | none => none
          | some rest => some ({ name := nm, x := x, y := y }, rest)

private theorem decodeStrictGdsRect_encode (r : StrictGdsRect) (rest : List Nat)
    (hZeroNet : r.rect.netId = 0) (hpVal : ValidGdsAsciiString r.propVal) :
    decodeStrictGdsRect (encodeStrictGdsRect r ++ rest) = some (r, rest) := by
  unfold encodeStrictGdsRect decodeStrictGdsRect
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfgDecodeU16BE_encodeU16BE]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfgDecodeU16BE_encodeU16BE]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfgDecodeU32Pair_encode]; dsimp only
  rw [vfgDecodeU32Pair_encode]; dsimp only
  rw [vfgDecodeU32Pair_encode]; dsimp only
  rw [vfgDecodeU32Pair_encode]; dsimp only
  rw [vfgDecodeU32Pair_encode]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfgDecodeU16BE_encodeU16BE]; dsimp only
  rw [decodeEvenGdsStringRec_encode [0x2C, 0x06] r.propVal _ hpVal]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfg_nat_beq_refl r.rect.xLo, vfg_nat_beq_refl r.rect.yLo,
      vfg_nat_beq_refl r.rect.xHi, vfg_nat_beq_refl r.rect.yHi]
  cases hr : r with
  | mk rc pa pv =>
    cases hrc : rc with
    | mk l dt nid xl yl xh yh =>
      rw [hr, hrc] at hZeroNet
      dsimp only at hZeroNet
      subst hZeroNet
      rfl

private theorem decodeStrictGdsSref_encode (sr : StrictGdsSref) (rest : List Nat)
    (hnm : ValidGdsAsciiString sr.name) :
    decodeStrictGdsSref (encodeStrictGdsSref sr ++ rest) = some (sr, rest) := by
  unfold encodeStrictGdsSref decodeStrictGdsSref
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [vfgExpectBytes_append]; dsimp only
  rw [decodeEvenGdsStringRec_encode [0x12, 0x06] sr.name _ hnm]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfgDecodeU32Pair_encode]; dsimp only
  rw [vfgExpectBytes_append]

private def encodeStrictGdsRects : List StrictGdsRect → List Nat
  | [] => []
  | r :: rs => encodeStrictGdsRect r ++ encodeStrictGdsRects rs

private def encodeStrictGdsSrefs : List StrictGdsSref → List Nat
  | [] => []
  | sr :: srs => encodeStrictGdsSref sr ++ encodeStrictGdsSrefs srs

private def decodeStrictElementsLoop :
    Nat → List Nat → Option (List StrictGdsRect × List StrictGdsSref × List Nat)
  | 0, _ => none
  | fuel + 1, bs =>
    match vfgExpectBytes sGdsEndStrRec bs with
    | some rest => some ([], [], rest)
    | none =>
      match decodeStrictGdsRect bs with
      | some (r, r1) =>
        match decodeStrictElementsLoop fuel r1 with
        | some (rs, srs, rest) => some (r :: rs, srs, rest)
        | none => none
      | none =>
        match decodeStrictGdsSref bs with
        | some (sr, r1) =>
          match decodeStrictElementsLoop fuel r1 with
          | some (rs, srs, rest) => some (rs, sr :: srs, rest)
          | none => none
        | none => none

/-- Encode a hierarchical strict GDSII v6.0 structure (`BGNSTR` .. `BOUNDARY`s .. `SREF`s .. `ENDSTR`). -/
def encodeStrictGdsStruct (s : StrictGdsStructureSpec) : List Nat :=
  sGdsBgnStrRec ++
  encodeEvenGdsStringRec [0x06, 0x06] s.name ++
  encodeStrictGdsRects s.rects ++
  encodeStrictGdsSrefs s.srefs ++
  sGdsEndStrRec

/-- Decode a hierarchical strict GDSII v6.0 structure. -/
def decodeStrictGdsStruct (bs : List Nat) : Option (StrictGdsStructureSpec × List Nat) :=
  match vfgExpectBytes sGdsBgnStrRec bs with
  | none => none
  | some r0 =>
    match decodeEvenGdsStringRec [0x06, 0x06] r0 with
    | none => none
    | some (nm, r1) =>
      match decodeStrictElementsLoop (r1.length + 1) r1 with
      | none => none
      | some (rs, srs, rest) => some ({ name := nm, rects := rs, srefs := srs }, rest)

private theorem encodeStrictGdsRect_head_not_endStr (r : StrictGdsRect) (tail : List Nat) :
    vfgExpectBytes sGdsEndStrRec (encodeStrictGdsRect r ++ tail) = none := by
  unfold encodeStrictGdsRect sGdsBoundaryRec sGdsEndStrRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rfl

private theorem encodeStrictGdsSref_head_not_endStr (sr : StrictGdsSref) (tail : List Nat) :
    vfgExpectBytes sGdsEndStrRec (encodeStrictGdsSref sr ++ tail) = none := by
  unfold encodeStrictGdsSref sGdsSrefRec sGdsEndStrRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rfl

private theorem decodeStrictGdsRect_encodeSref_none (sr : StrictGdsSref) (tail : List Nat) :
    decodeStrictGdsRect (encodeStrictGdsSref sr ++ tail) = none := by
  unfold encodeStrictGdsSref decodeStrictGdsRect sGdsSrefRec sGdsBoundaryRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rfl

private theorem decodeStrictElementsLoop_encodeSrefs :
    ∀ (srs : List StrictGdsSref) (fuel : Nat) (rest : List Nat),
      (∀ sr ∈ srs, ValidGdsAsciiString sr.name) →
      srs.length < fuel →
      decodeStrictElementsLoop fuel (encodeStrictGdsSrefs srs ++ (sGdsEndStrRec ++ rest)) =
        some ([], srs, rest)
  | [], 0, _, _, hlt => nomatch hlt
  | [], _ + 1, rest, _, _ => by
    dsimp only [encodeStrictGdsSrefs, List.nil_append, decodeStrictElementsLoop]
    rw [vfgExpectBytes_append]
  | _ :: _, 0, _, _, hlt => nomatch hlt
  | sr :: srs, f + 1, rest, hval, hlt => by
    dsimp only [encodeStrictGdsSrefs, decodeStrictElementsLoop]
    rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc, encodeStrictGdsSref_head_not_endStr]; dsimp only
    rw [decodeStrictGdsRect_encodeSref_none]; dsimp only
    rw [decodeStrictGdsSref_encode sr _ (hval sr (List.Mem.head _))]; dsimp only
    rw [decodeStrictElementsLoop_encodeSrefs srs f rest
          (fun x hx => hval x (List.Mem.tail _ hx)) (Nat.lt_of_succ_lt_succ hlt)]

private theorem decodeStrictElementsLoop_encode :
    ∀ (rs : List StrictGdsRect) (srs : List StrictGdsSref) (fuel : Nat) (rest : List Nat),
      (∀ r ∈ rs, r.rect.netId = 0 ∧ ValidGdsAsciiString r.propVal) →
      (∀ sr ∈ srs, ValidGdsAsciiString sr.name) →
      rs.length + srs.length < fuel →
      decodeStrictElementsLoop fuel
        (encodeStrictGdsRects rs ++ (encodeStrictGdsSrefs srs ++ (sGdsEndStrRec ++ rest))) =
        some (rs, srs, rest)
  | [], srs, fuel, rest, _, hS, hlt => by
    change 0 + srs.length < fuel at hlt
    rw [Nat.zero_add] at hlt
    exact decodeStrictElementsLoop_encodeSrefs srs fuel rest hS hlt
  | _ :: _, _, 0, _, _, _, hlt => nomatch hlt
  | r :: rs, srs, f + 1, rest, hR, hS, hlt => by
    dsimp only [encodeStrictGdsRects, decodeStrictElementsLoop]
    rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc, encodeStrictGdsRect_head_not_endStr]; dsimp only
    have hr0 := hR r (List.Mem.head _)
    rw [decodeStrictGdsRect_encode r _ hr0.1 hr0.2]; dsimp only
    have hlt' : rs.length + srs.length < f := by
      dsimp only [List.length] at hlt
      rw [Nat.add_comm rs.length 1, Nat.add_assoc 1 rs.length srs.length,
          Nat.add_comm 1 (rs.length + srs.length)] at hlt
      exact Nat.lt_of_succ_lt_succ hlt
    rw [decodeStrictElementsLoop_encode rs srs f rest
          (fun x hx => hR x (List.Mem.tail _ hx)) hS hlt']

private theorem encodeStrictGdsRect_len_pos (r : StrictGdsRect) :
    1 ≤ (encodeStrictGdsRect r).length := by
  unfold encodeStrictGdsRect sGdsBoundaryRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  exact Nat.succ_le_succ (Nat.zero_le _)

private theorem encodeStrictGdsSref_len_pos (sr : StrictGdsSref) :
    1 ≤ (encodeStrictGdsSref sr).length := by
  unfold encodeStrictGdsSref sGdsSrefRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  exact Nat.succ_le_succ (Nat.zero_le _)

private theorem encodeStrictGdsRects_len_ge :
    ∀ rs : List StrictGdsRect, rs.length ≤ (encodeStrictGdsRects rs).length
  | [] => Nat.le_refl 0
  | r :: rs => by
    change rs.length + 1 ≤ (encodeStrictGdsRect r ++ encodeStrictGdsRects rs).length
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, Nat.add_comm rs.length 1]
    exact Nat.add_le_add (encodeStrictGdsRect_len_pos r) (encodeStrictGdsRects_len_ge rs)

private theorem encodeStrictGdsSrefs_len_ge :
    ∀ srs : List StrictGdsSref, srs.length ≤ (encodeStrictGdsSrefs srs).length
  | [] => Nat.le_refl 0
  | sr :: srs => by
    change srs.length + 1 ≤ (encodeStrictGdsSref sr ++ encodeStrictGdsSrefs srs).length
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, Nat.add_comm srs.length 1]
    exact Nat.add_le_add (encodeStrictGdsSref_len_pos sr) (encodeStrictGdsSrefs_len_ge srs)

private theorem decodeStrictGdsStruct_encode (s : StrictGdsStructureSpec) (rest : List Nat)
    (hnm : ValidGdsAsciiString s.name)
    (hR : ∀ r ∈ s.rects, r.rect.netId = 0 ∧ ValidGdsAsciiString r.propVal)
    (hS : ∀ sr ∈ s.srefs, ValidGdsAsciiString sr.name) :
    decodeStrictGdsStruct (encodeStrictGdsStruct s ++ rest) = some (s, rest) := by
  unfold encodeStrictGdsStruct decodeStrictGdsStruct
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [vfgExpectBytes_append]; dsimp only
  rw [decodeEvenGdsStringRec_encode [0x06, 0x06] s.name _ hnm]; dsimp only
  have hfuel : s.rects.length + s.srefs.length <
      (encodeStrictGdsRects s.rects ++ (encodeStrictGdsSrefs s.srefs ++ (sGdsEndStrRec ++ rest))).length + 1 := by
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, _root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
    exact Nat.lt_succ_of_le (Nat.add_le_add (encodeStrictGdsRects_len_ge s.rects)
      (Nat.le_trans (encodeStrictGdsSrefs_len_ge s.srefs) (Nat.le_add_right _ _)))
  rw [decodeStrictElementsLoop_encode s.rects s.srefs _ rest hR hS hfuel]

private def encodeStrictGdsStructs : List StrictGdsStructureSpec → List Nat
  | [] => []
  | s :: ss => encodeStrictGdsStruct s ++ encodeStrictGdsStructs ss

private def decodeStrictStructsLoop :
    Nat → List Nat → Option (List StrictGdsStructureSpec × List Nat)
  | 0, _ => none
  | fuel + 1, bs =>
    match vfgExpectBytes sGdsEndLibRec bs with
    | some rest => some ([], rest)
    | none =>
      match decodeStrictGdsStruct bs with
      | some (s, r1) =>
        match decodeStrictStructsLoop fuel r1 with
        | some (ss, rest) => some (s :: ss, rest)
        | none => none
      | none => none

private theorem encodeStrictGdsStruct_head_not_endLib (s : StrictGdsStructureSpec) (tail : List Nat) :
    vfgExpectBytes sGdsEndLibRec (encodeStrictGdsStruct s ++ tail) = none := by
  unfold encodeStrictGdsStruct sGdsBgnStrRec sGdsEndLibRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rfl

private theorem encodeStrictGdsStruct_len_pos (s : StrictGdsStructureSpec) :
    1 ≤ (encodeStrictGdsStruct s).length := by
  unfold encodeStrictGdsStruct sGdsBgnStrRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  exact Nat.succ_le_succ (Nat.zero_le _)

private theorem encodeStrictGdsStructs_len_ge :
    ∀ ss : List StrictGdsStructureSpec, ss.length ≤ (encodeStrictGdsStructs ss).length
  | [] => Nat.le_refl 0
  | s :: ss => by
    change ss.length + 1 ≤ (encodeStrictGdsStruct s ++ encodeStrictGdsStructs ss).length
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, Nat.add_comm ss.length 1]
    exact Nat.add_le_add (encodeStrictGdsStruct_len_pos s) (encodeStrictGdsStructs_len_ge ss)

private theorem decodeStrictStructsLoop_encode :
    ∀ (ss : List StrictGdsStructureSpec) (fuel : Nat) (rest : List Nat),
      (∀ s ∈ ss, ValidGdsAsciiString s.name ∧
        (∀ r ∈ s.rects, r.rect.netId = 0 ∧ ValidGdsAsciiString r.propVal) ∧
        (∀ sr ∈ s.srefs, ValidGdsAsciiString sr.name)) →
      ss.length < fuel →
      decodeStrictStructsLoop fuel (encodeStrictGdsStructs ss ++ (sGdsEndLibRec ++ rest)) =
        some (ss, rest)
  | [], 0, _, _, hlt => nomatch hlt
  | [], _ + 1, rest, _, _ => by
    dsimp only [encodeStrictGdsStructs, List.nil_append, decodeStrictStructsLoop]
    rw [vfgExpectBytes_append]
  | _ :: _, 0, _, _, hlt => nomatch hlt
  | s :: ss, f + 1, rest, hval, hlt => by
    dsimp only [encodeStrictGdsStructs, decodeStrictStructsLoop]
    rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc, encodeStrictGdsStruct_head_not_endLib]; dsimp only
    obtain ⟨hnm, hR, hS⟩ := hval s (List.Mem.head _)
    rw [decodeStrictGdsStruct_encode s _ hnm hR hS]; dsimp only
    rw [decodeStrictStructsLoop_encode ss f rest
          (fun x hx => hval x (List.Mem.tail _ hx)) (Nat.lt_of_succ_lt_succ hlt)]

/-- Compile a strict Calma GDSII v6.0 library to a byte-natural stream. -/
def compileStrictGdsiiBytes (lib : StrictGdsLibrarySpec) : List Nat :=
  sGdsHeaderRec ++
  sGdsBgnLibRec ++
  encodeEvenGdsStringRec [0x02, 0x06] lib.libName ++
  sGdsUnitsRec ++
  encodeStrictGdsStructs lib.structures ++
  sGdsEndLibRec

/-- Compile a strict Calma GDSII v6.0 library directly to a `List UInt8` binary stream. -/
def compileStrictGdsiiUInt8Stream (lib : StrictGdsLibrarySpec) : List UInt8 :=
  (compileStrictGdsiiBytes lib).map byteToUInt8

/-- Parse a strict Calma GDSII v6.0 byte-natural stream. -/
def parseStrictGdsiiBytes (bs : List Nat) : Option StrictGdsLibrarySpec :=
  match vfgExpectBytes sGdsHeaderRec bs with
  | none => none
  | some r0 =>
    match vfgExpectBytes sGdsBgnLibRec r0 with
    | none => none
    | some r1 =>
      match decodeEvenGdsStringRec [0x02, 0x06] r1 with
      | none => none
      | some (libNm, r2) =>
        match vfgExpectBytes sGdsUnitsRec r2 with
        | none => none
        | some r3 =>
          match decodeStrictStructsLoop (r3.length + 1) r3 with
          | some (structs, []) => some { libName := libNm, structures := structs }
          | _ => none

/-- Parse a strict Calma GDSII v6.0 `List UInt8` binary stream. -/
def parseStrictGdsiiUInt8Stream (bs : List UInt8) : Option StrictGdsLibrarySpec :=
  parseStrictGdsiiBytes (bytesToNats bs)

private theorem vfg_u16_to_u32_lt {n : Nat} (h : n < 32768) : n < 65536 :=
  Nat.lt_trans h (by decide)

private theorem vfg_i32_to_u32_lt {n : Nat} (h : n < 2147483648) : n < 4294967296 :=
  Nat.lt_trans h (by decide)

private theorem encodeStrictGdsRect_lt_256 (r : StrictGdsRect) (hr : ValidStrictGdsRect r) :
    ∀ b ∈ encodeStrictGdsRect r, b < 256 := by
  unfold encodeStrictGdsRect
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ sGdsEndElRec, b < 256)
  refine vfg_all_lt_append ?_ (encodeEvenGdsStringRec_lt_256 [0x2C, 0x06] (by decide) r.propVal hr.2.2.2.2.2.2.2)
  refine vfg_all_lt_append ?_ (vfg_encodeU16BE_lt_256 (vfg_u16_to_u32_lt hr.2.2.2.2.2.2.1))
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ [0x00, 0x06, 0x2B, 0x02], b < 256)
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.2.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.2.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.2.1))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hr.2.2.1))
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ [0x00, 0x2C, 0x10, 0x03], b < 256)
  refine vfg_all_lt_append ?_ (vfg_encodeU16BE_lt_256 (vfg_u16_to_u32_lt hr.2.1))
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ [0x00, 0x06, 0x0E, 0x02], b < 256)
  refine vfg_all_lt_append ?_ (vfg_encodeU16BE_lt_256 (vfg_u16_to_u32_lt hr.1))
  exact vfg_all_lt_append (by decide : ∀ b ∈ sGdsBoundaryRec, b < 256)
    (by decide : ∀ b ∈ [0x00, 0x06, 0x0D, 0x02], b < 256)

private theorem encodeStrictGdsSref_lt_256 (sr : StrictGdsSref) (hsr : ValidStrictGdsSref sr) :
    ∀ b ∈ encodeStrictGdsSref sr, b < 256 := by
  unfold encodeStrictGdsSref
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ sGdsEndElRec, b < 256)
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hsr.2.2))
  refine vfg_all_lt_append ?_ (vfg_encodeU32BE_lt_256 (vfg_i32_to_u32_lt hsr.2.1))
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ [0x00, 0x0C, 0x10, 0x03], b < 256)
  exact vfg_all_lt_append (by decide : ∀ b ∈ sGdsSrefRec, b < 256)
    (encodeEvenGdsStringRec_lt_256 [0x12, 0x06] (by decide) sr.name hsr.1)

/-- **G5 (`compileStrictGdsiiBytes_all_lt_256`)**: Every emitted raw byte is strictly `< 256`. -/
theorem compileStrictGdsiiBytes_all_lt_256 (lib : StrictGdsLibrarySpec)
    (hlib : ValidStrictGdsLibrary lib) :
    ∀ b ∈ compileStrictGdsiiBytes lib, b < 256 := by
  have hRects : ∀ rs : List StrictGdsRect, (∀ r ∈ rs, ValidStrictGdsRect r) →
      ∀ b ∈ encodeStrictGdsRects rs, b < 256 := by
    intro rs hrs
    induction rs with
    | nil => intro _ h; nomatch h
    | cons r tl ih =>
      exact vfg_all_lt_append (encodeStrictGdsRect_lt_256 r (hrs r (List.Mem.head _)))
        (ih (fun x hx => hrs x (List.Mem.tail _ hx)))
  have hSrefs : ∀ srs : List StrictGdsSref, (∀ sr ∈ srs, ValidStrictGdsSref sr) →
      ∀ b ∈ encodeStrictGdsSrefs srs, b < 256 := by
    intro srs hsrs
    induction srs with
    | nil => intro _ h; nomatch h
    | cons sr tl ih =>
      exact vfg_all_lt_append (encodeStrictGdsSref_lt_256 sr (hsrs sr (List.Mem.head _)))
        (ih (fun x hx => hsrs x (List.Mem.tail _ hx)))
  have hStruct : ∀ s : StrictGdsStructureSpec, ValidStrictGdsStructure s →
      ∀ b ∈ encodeStrictGdsStruct s, b < 256 := by
    intro s hs
    unfold encodeStrictGdsStruct
    refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ sGdsEndStrRec, b < 256)
    refine vfg_all_lt_append ?_ (hSrefs s.srefs hs.2.2)
    refine vfg_all_lt_append ?_ (hRects s.rects hs.2.1)
    exact vfg_all_lt_append (by decide : ∀ b ∈ sGdsBgnStrRec, b < 256)
      (encodeEvenGdsStringRec_lt_256 [0x06, 0x06] (by decide) s.name hs.1)
  have hStructs : ∀ ss : List StrictGdsStructureSpec, (∀ s ∈ ss, ValidStrictGdsStructure s) →
      ∀ b ∈ encodeStrictGdsStructs ss, b < 256 := by
    intro ss hss
    induction ss with
    | nil => intro _ h; nomatch h
    | cons s tl ih =>
      exact vfg_all_lt_append (hStruct s (hss s (List.Mem.head _)))
        (ih (fun x hx => hss x (List.Mem.tail _ hx)))
  unfold compileStrictGdsiiBytes
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ sGdsEndLibRec, b < 256)
  refine vfg_all_lt_append ?_ (hStructs lib.structures hlib.2)
  refine vfg_all_lt_append ?_ (by decide : ∀ b ∈ sGdsUnitsRec, b < 256)
  refine vfg_all_lt_append ?_ (encodeEvenGdsStringRec_lt_256 [0x02, 0x06] (by decide) lib.libName hlib.1)
  exact vfg_all_lt_append (by decide : ∀ b ∈ sGdsHeaderRec, b < 256)
    (by decide : ∀ b ∈ sGdsBgnLibRec, b < 256)

private theorem vfg_even_append {a b : List Nat}
    (ha : a.length % 2 = 0) (hb : b.length % 2 = 0) :
    (a ++ b).length % 2 = 0 := by
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
  exact vfg_mod_two_even_add ha hb

/-- **G5 (`compileStrictGdsiiBytes_even_length`)**: Every emitted strict GDSII v6.0 stream
    has even byte length (all ASCII string records are NUL-padded to even length). -/
theorem compileStrictGdsiiBytes_even_length (lib : StrictGdsLibrarySpec) :
    (compileStrictGdsiiBytes lib).length % 2 = 0 := by
  have hU16 : ∀ n : Nat, (encodeU16BE n).length % 2 = 0 := fun _ => by
    unfold encodeU16BE; change 2 % 2 = 0; rfl
  have hU32 : ∀ n : Nat, (encodeU32BE n).length % 2 = 0 := fun n => by
    unfold encodeU32BE; exact vfg_even_append (hU16 _) (hU16 _)
  have hRect : ∀ r : StrictGdsRect, (encodeStrictGdsRect r).length % 2 = 0 := fun r => by
    unfold encodeStrictGdsRect
    refine vfg_even_append ?_ rfl
    refine vfg_even_append ?_ (encodeEvenGdsStringRec_len_even [0x2C, 0x06] rfl r.propVal)
    refine vfg_even_append ?_ (hU16 r.propAttr)
    refine vfg_even_append ?_ rfl
    refine vfg_even_append ?_ (hU32 r.rect.yLo)
    refine vfg_even_append ?_ (hU32 r.rect.xLo)
    refine vfg_even_append ?_ (hU32 r.rect.yHi)
    refine vfg_even_append ?_ (hU32 r.rect.xLo)
    refine vfg_even_append ?_ (hU32 r.rect.yHi)
    refine vfg_even_append ?_ (hU32 r.rect.xHi)
    refine vfg_even_append ?_ (hU32 r.rect.yLo)
    refine vfg_even_append ?_ (hU32 r.rect.xHi)
    refine vfg_even_append ?_ (hU32 r.rect.yLo)
    refine vfg_even_append ?_ (hU32 r.rect.xLo)
    refine vfg_even_append ?_ rfl
    refine vfg_even_append ?_ (hU16 r.rect.datatype)
    refine vfg_even_append ?_ rfl
    refine vfg_even_append ?_ (hU16 r.rect.layer)
    exact vfg_even_append rfl rfl
  have hRects : ∀ rs : List StrictGdsRect, (encodeStrictGdsRects rs).length % 2 = 0 := by
    intro rs; induction rs with
    | nil => rfl
    | cons r tl ih => exact vfg_even_append (hRect r) ih
  have hSref : ∀ sr : StrictGdsSref, (encodeStrictGdsSref sr).length % 2 = 0 := fun sr => by
    unfold encodeStrictGdsSref
    refine vfg_even_append ?_ rfl
    refine vfg_even_append ?_ (hU32 sr.y)
    refine vfg_even_append ?_ (hU32 sr.x)
    refine vfg_even_append ?_ rfl
    exact vfg_even_append rfl (encodeEvenGdsStringRec_len_even [0x12, 0x06] rfl sr.name)
  have hSrefs : ∀ srs : List StrictGdsSref, (encodeStrictGdsSrefs srs).length % 2 = 0 := by
    intro srs; induction srs with
    | nil => rfl
    | cons sr tl ih => exact vfg_even_append (hSref sr) ih
  have hStruct : ∀ s : StrictGdsStructureSpec, (encodeStrictGdsStruct s).length % 2 = 0 := fun s => by
    unfold encodeStrictGdsStruct
    refine vfg_even_append ?_ rfl
    refine vfg_even_append ?_ (hSrefs s.srefs)
    refine vfg_even_append ?_ (hRects s.rects)
    exact vfg_even_append rfl (encodeEvenGdsStringRec_len_even [0x06, 0x06] rfl s.name)
  have hStructs : ∀ ss : List StrictGdsStructureSpec, (encodeStrictGdsStructs ss).length % 2 = 0 := by
    intro ss; induction ss with
    | nil => rfl
    | cons s tl ih => exact vfg_even_append (hStruct s) ih
  unfold compileStrictGdsiiBytes
  refine vfg_even_append ?_ rfl
  refine vfg_even_append ?_ (hStructs lib.structures)
  refine vfg_even_append ?_ rfl
  refine vfg_even_append ?_ (encodeEvenGdsStringRec_len_even [0x02, 0x06] rfl lib.libName)
  exact vfg_even_append rfl rfl

private theorem vfg_bytesToNats_map_byteToUInt8 :
    ∀ {bs : List Nat}, (∀ b ∈ bs, b < 256) → bytesToNats (bs.map byteToUInt8) = bs
  | [], _ => rfl
  | b :: rest, hb => by
    unfold bytesToNats
    dsimp only [List.map]
    have hlt : b < 256 := hb b (List.Mem.head _)
    have hbyte : (byteToUInt8 b).toNat = b := by
      unfold byteToUInt8 mkU8
      change b % 256 = b
      exact Nat.mod_eq_of_lt hlt
    rw [hbyte]
    have ih := vfg_bytesToNats_map_byteToUInt8 (fun x hx => hb x (List.Mem.tail _ hx))
    unfold bytesToNats at ih
    rw [ih]

/-- **G5 (`strict_gdsii_uint8_stream_roundtrip`)**:
    True **`List UInt8`** binary stream round-trip for strict Calma GDSII v6.0 libraries
    containing `BOUNDARY` + `PROPATTR`/`PROPVALUE` + `SREF` hierarchy + even-length NUL-padded
    ASCII strings + `< 2^31` signed-`Int32` coordinates. -/
theorem strict_gdsii_uint8_stream_roundtrip (lib : StrictGdsLibrarySpec)
    (hlib : ValidStrictGdsLibrary lib)
    (hZeroNet : ∀ s ∈ lib.structures, ∀ r ∈ s.rects, r.rect.netId = 0) :
    parseStrictGdsiiUInt8Stream (compileStrictGdsiiUInt8Stream lib) = some lib := by
  unfold parseStrictGdsiiUInt8Stream compileStrictGdsiiUInt8Stream
  rw [vfg_bytesToNats_map_byteToUInt8 (compileStrictGdsiiBytes_all_lt_256 lib hlib)]
  unfold compileStrictGdsiiBytes parseStrictGdsiiBytes
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [vfgExpectBytes_append]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  rw [decodeEvenGdsStringRec_encode [0x02, 0x06] lib.libName _ hlib.1]; dsimp only
  rw [vfgExpectBytes_append]; dsimp only
  have hnil : encodeStrictGdsStructs lib.structures ++ sGdsEndLibRec =
      encodeStrictGdsStructs lib.structures ++ (sGdsEndLibRec ++ []) := by
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_84_z_list_append_nil]
  rw [hnil]
  have hfuel : lib.structures.length <
      (encodeStrictGdsStructs lib.structures ++ (sGdsEndLibRec ++ [])).length + 1 := by
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
    exact Nat.lt_succ_of_le (Nat.le_trans (encodeStrictGdsStructs_len_ge lib.structures) (Nat.le_add_right _ _))
  have hval : ∀ s ∈ lib.structures, ValidGdsAsciiString s.name ∧
      (∀ r ∈ s.rects, r.rect.netId = 0 ∧ ValidGdsAsciiString r.propVal) ∧
      (∀ sr ∈ s.srefs, ValidGdsAsciiString sr.name) := fun s hs =>
    ⟨(hlib.2 s hs).1,
     fun r hr => ⟨hZeroNet s hs r hr, ((hlib.2 s hs).2.1 r hr).2.2.2.2.2.2.2⟩,
     fun sr hsr => ((hlib.2 s hs).2.2 sr hsr).1⟩
  rw [decodeStrictStructsLoop_encode lib.structures _ [] hval hfuel]

/-- Convert a synthesized `List PlacedRect` into `List StrictGdsRect` storing `netId` in
    standard `PROPATTR 1` / `PROPVALUE "N<id>"` (with `rect.netId := 0` since GDSII has no `netId` field). -/
def placedRectToStrictGdsRect (r : PlacedRect) : StrictGdsRect where
  rect     := { r with netId := 0 }
  propAttr := 1
  propVal  := ("N" ++ toString r.netId).toList

/-- Concrete valid strict GDSII v6.0 witness with odd-length `"CHAN3"` structure name
    (NUL-padded to 6 bytes -> 10-byte even record) and hierarchical `SREF`. -/
def demoStrictGdsLibrary : StrictGdsLibrarySpec where
  libName    := "SKY130_STRICT".toList
  structures := [
    { name  := "CHAN3".toList
      rects := [{ rect := { layer := 68, datatype := 20, netId := 0
                            xLo := 0, yLo := 100, xHi := 260, yHi := 760 }
                  propAttr := 1
                  propVal  := "N1".toList }]
      srefs := [{ name := "VIA1".toList, x := 55, y := 555 }] }
  ]

private theorem vfg_check_ascii_mem :
    ∀ (cs : List Char), cs.all (fun c => Nat.blt 0 c.toNat && Nat.blt c.toNat 256) = true →
      ∀ c ∈ cs, 0 < c.toNat ∧ c.toNat < 256
  | [], _, _, h => nomatch h
  | x :: rest, hall, c, hc => by
    obtain ⟨hx, hr⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hall
    cases hc with
    | head =>
      obtain ⟨h0, h256⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hx
      exact ⟨Nat.le_of_ble_eq_true h0, Nat.le_of_ble_eq_true h256⟩
    | tail _ htl => exact vfg_check_ascii_mem rest hr c htl

theorem demoStrictGdsLibrary_valid : ValidStrictGdsLibrary demoStrictGdsLibrary := by
  refine ⟨⟨by decide, vfg_check_ascii_mem _ (by decide)⟩, ?_⟩
  intro s hs
  cases hs with
  | head =>
    refine ⟨⟨by decide, vfg_check_ascii_mem _ (by decide)⟩, ?_, ?_⟩
    · intro r hr
      cases hr with
      | head =>
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
               ⟨by decide, vfg_check_ascii_mem _ (by decide)⟩⟩
      | tail _ h0 => nomatch h0
    · intro sr hsr
      cases hsr with
      | head => exact ⟨⟨by decide, vfg_check_ascii_mem _ (by decide)⟩, by decide, by decide⟩
      | tail _ h0 => nomatch h0
  | tail _ h0 => nomatch h0

theorem demoStrictGdsLibrary_roundtrip :
    (compileStrictGdsiiBytes demoStrictGdsLibrary).length % 2 = 0 ∧
    parseStrictGdsiiUInt8Stream (compileStrictGdsiiUInt8Stream demoStrictGdsLibrary) =
      some demoStrictGdsLibrary :=
  ⟨compileStrictGdsiiBytes_even_length demoStrictGdsLibrary,
   strict_gdsii_uint8_stream_roundtrip demoStrictGdsLibrary demoStrictGdsLibrary_valid
     (fun s hs r hr => by
       cases hs with
       | head => cases hr with | head => rfl | tail _ h0 => nomatch h0
       | tail _ h0 => nomatch h0)⟩

/-! ## Part 9: End-to-End Official SkyWater SKY130 `(68,20)/(68,44)/(69,20)` Tapeout Compiler
    Unifies unrouted multi-pin netlists, clique-optimal Left-Edge & shared-column VCG track routing,
    official SkyWater SKY130 `(layer, datatype)` mask pairs (`met1.drawing = (68, 20)`,
    `via.drawing = (68, 44)`, `met2.drawing = (69, 20)`), true per-mask positive-spacing DRC
    (`140 nm` on M1/M2 and `170 nm` on Via), 4-sided `55 nm` via enclosure, tag-blind
    `(layer, datatype)` geometric LVS, verified `GdsReal8` `UNITS`, and byte-exact `List UInt8`
    Calma GDSII v6.0 serialization in single end-to-end theorems. -/

/-- IBM Excess-64 `GdsReal8` encoding of `10^-3` user units per micron (`0x3E4189374BC6A7EF`). -/
def gdsReal8UserUnit_1e_minus_3 : GdsReal8 :=
  ⟨false, ⟨0x3E, by decide⟩,
   ⟨0x41, by decide⟩, ⟨0x89, by decide⟩, ⟨0x37, by decide⟩, ⟨0x4B, by decide⟩,
   ⟨0xC6, by decide⟩, ⟨0xA7, by decide⟩, ⟨0xEF, by decide⟩⟩

/-- IBM Excess-64 `GdsReal8` encoding of `10^-9` meters (`1 nm`) per database unit (`0x3944B82FA09B5A51`). -/
def gdsReal8DbUnit_1e_minus_9 : GdsReal8 :=
  ⟨false, ⟨0x39, by decide⟩,
   ⟨0x44, by decide⟩, ⟨0xB8, by decide⟩, ⟨0x2F, by decide⟩, ⟨0xA0, by decide⟩,
   ⟨0x9B, by decide⟩, ⟨0x5A, by decide⟩, ⟨0x51, by decide⟩⟩

/-- Exact kernel-`rfl` certificate proving that `sGdsUnitsRec` is produced directly by the verified
    8-byte IBM Excess-64 `encodeGdsReal8Bytes` encoder on `(10^-3, 10^-9)`. -/
theorem sGdsUnitsRec_from_verified_real8 :
    [0x00, 0x14, 0x03, 0x05] ++
      (encodeGdsReal8Bytes gdsReal8UserUnit_1e_minus_3).map UInt8.toNat ++
      (encodeGdsReal8Bytes gdsReal8DbUnit_1e_minus_9).map UInt8.toNat =
    sGdsUnitsRec := rfl

/-- Official foundry PDK `(layer, datatype)` mask pair mapping for `M1`, `M2`, and `Via`. -/
structure OfficialPdkMaskMap where
  layerM1  : Nat
  dtM1     : Nat
  layerM2  : Nat
  dtM2     : Nat
  layerVia : Nat
  dtVia    : Nat
deriving Repr, DecidableEq

/-- Well-formedness of an official PDK `(layer, datatype)` mask table: pairwise distinct
    `(layer, datatype)` pairs (allowing `layerM1 = layerVia = 68` when `dtM1 ≠ dtVia`) and
    signed 16-bit GDSII bounds (`< 32768`). -/
structure ValidOfficialPdkMaskMap (pdk : OfficialPdkMaskMap) : Prop where
  m1_ne_m2_pair  : pdk.layerM1 ≠ pdk.layerM2 ∨ pdk.dtM1 ≠ pdk.dtM2
  m1_ne_via_pair : pdk.layerM1 ≠ pdk.layerVia ∨ pdk.dtM1 ≠ pdk.dtVia
  m2_ne_via_pair : pdk.layerM2 ≠ pdk.layerVia ∨ pdk.dtM2 ≠ pdk.dtVia
  layerM1_i16    : pdk.layerM1 < 32768
  dtM1_i16       : pdk.dtM1 < 32768
  layerM2_i16    : pdk.layerM2 < 32768
  dtM2_i16       : pdk.dtM2 < 32768
  layerVia_i16   : pdk.layerVia < 32768
  dtVia_i16      : pdk.dtVia < 32768

/-- Official SkyWater SKY130 open-source PDK GDSII drawing mask pairs:
    `met1.drawing = (68, 20)`, `met2.drawing = (69, 20)`, `via.drawing = (68, 44)`. -/
def sky130OfficialPdkMasks : OfficialPdkMaskMap where
  layerM1  := 68
  dtM1     := 20
  layerM2  := 69
  dtM2     := 20
  layerVia := 68
  dtVia    := 44

theorem sky130OfficialPdkMasks_valid : ValidOfficialPdkMaskMap sky130OfficialPdkMasks where
  m1_ne_m2_pair  := Or.inl (by decide)
  m1_ne_via_pair := Or.inr (by decide)
  m2_ne_via_pair := Or.inl (by decide)
  layerM1_i16    := by decide
  dtM1_i16       := by decide
  layerM2_i16    := by decide
  dtM2_i16       := by decide
  layerVia_i16   := by decide
  dtVia_i16      := by decide

/-- Lower an internal channel rectangle onto official PDK `(layer, datatype)` mask pairs,
    preserving `.netId` and all physical nanometer coordinates `(xLo, yLo, xHi, yHi)`. -/
def lowerRectToOfficialMask (grid : DrcChannelGridSpec) (pdk : OfficialPdkMaskMap)
    (r : PlacedRect) : PlacedRect :=
  if r.layer == grid.layerM1 then
    { r with layer := pdk.layerM1, datatype := pdk.dtM1 }
  else if r.layer == grid.layerM2 then
    { r with layer := pdk.layerM2, datatype := pdk.dtM2 }
  else
    { r with layer := pdk.layerVia, datatype := pdk.dtVia }

/-- Filter a polygon list to a single GDSII `(layer, datatype)` mask pair. -/
def filterMaskPair (layer dt : Nat) (rects : List PlacedRect) : List PlacedRect :=
  rects.filter (fun r => (r.layer == layer) && (r.datatype == dt))

/-- True per-mask positive-spacing DRC: enforces `grid.minSpaceM1` (`140 nm`) on `(layerM1, dtM1)`,
    `grid.minSpaceM2` (`140 nm`) on `(layerM2, dtM2)`, `grid.minSpaceVia` (`170 nm`) on
    `(layerVia, dtVia)`, and forbids unmapped `(layer, datatype)` pairs. -/
def OfficialPerMaskDrcClear (grid : DrcChannelGridSpec) (pdk : OfficialPdkMaskMap)
    (rects : List PlacedRect) : Prop :=
  drcPairwiseClear grid.minSpaceM1  (filterMaskPair pdk.layerM1  pdk.dtM1  rects) ∧
  drcPairwiseClear grid.minSpaceM2  (filterMaskPair pdk.layerM2  pdk.dtM2  rects) ∧
  drcPairwiseClear grid.minSpaceVia (filterMaskPair pdk.layerVia pdk.dtVia rects) ∧
  (∀ r ∈ rects,
    (r.layer = pdk.layerM1 ∧ r.datatype = pdk.dtM1) ∨
    (r.layer = pdk.layerM2 ∧ r.datatype = pdk.dtM2) ∨
    (r.layer = pdk.layerVia ∧ r.datatype = pdk.dtVia))

/-- Tag-blind same-mask `(layer, datatype)` geometric overlap/touch (NEVER reads `.netId`). -/
def rectsSameMaskTouchBlind (a b : PlacedRect) : Bool :=
  (a.layer == b.layer) && (a.datatype == b.datatype) &&
  Nat.ble a.xLo b.xHi && Nat.ble b.xLo a.xHi &&
  Nat.ble a.yLo b.yHi && Nat.ble b.yLo a.yHi

/-- Tag-blind `(layer, datatype)` via-cut test (NEVER reads `.netId`). -/
def isOfficialViaMaskBlind (pdk : OfficialPdkMaskMap) (r : PlacedRect) : Bool :=
  (r.layer == pdk.layerVia) && (r.datatype == pdk.dtVia)

/-- Tag-blind physical adjacency across official `(layer, datatype)` masks (NEVER reads `.netId`). -/
def rectsOfficialViaAdjBlind (pdk : OfficialPdkMaskMap) (a b : PlacedRect) : Bool :=
  rectsSameMaskTouchBlind a b ||
  ((isOfficialViaMaskBlind pdk a || isOfficialViaMaskBlind pdk b) &&
   Nat.ble a.xLo b.xHi && Nat.ble b.xLo a.xHi &&
   Nat.ble a.yLo b.yHi && Nat.ble b.yLo a.yHi)

/-- Tag-blind pure geometric polygon equality (reads ONLY `(layer, datatype, xLo, yLo, xHi, yHi)`, NEVER `.netId`). -/
def rectGeomEqBlind (a b : PlacedRect) : Bool :=
  (a.layer == b.layer) && (a.datatype == b.datatype) &&
  (a.xLo == b.xLo) && (a.yLo == b.yLo) &&
  (a.xHi == b.xHi) && (a.yHi == b.yHi)

/-- Tag-blind BFS frontier expansion across official `(layer, datatype)` masks (NEVER reads `.netId`). -/
def expandOfficialBlindFrontier (pdk : OfficialPdkMaskMap) (rects : List PlacedRect) :
    Nat → List PlacedRect → List PlacedRect
  | 0, frontier => frontier
  | fuel + 1, frontier =>
    let next := rects.filter (fun q =>
      frontier.any (fun f => rectsOfficialViaAdjBlind pdk f q) ||
      frontier.any (fun f => rectGeomEqBlind f q))
    expandOfficialBlindFrontier pdk rects fuel next

/-- Tag-blind geometric reachability over official `(layer, datatype)` masks (NEVER reads `.netId`). -/
def geomOfficialMaskReachableBlind (pdk : OfficialPdkMaskMap) (rects : List PlacedRect)
    (a b : PlacedRect) : Bool :=
  (expandOfficialBlindFrontier pdk rects rects.length [a]).any (fun r => rectGeomEqBlind r b)

/-- Structural uppercase hex digit (`'0'..'9'`, `'A'..'F'`) for `n < 16`. -/
def hexNibChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Structural hex nibble decoder inverting `hexNibChar`. -/
def decodeHexNibChar (c : Char) : Nat :=
  if c.toNat < 58 then c.toNat - 48 else c.toNat - 55

/-- Fixed-width `k`-nibble little-endian hex encoder (zero `Nat.repr` opacity). -/
def encodeHexNibbles : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, v => hexNibChar (emod v 16) :: encodeHexNibbles k (ediv v 16)

/-- Fixed-width hex decoder inverting `encodeHexNibbles`. -/
def decodeHexNibbles : List Char → Nat
  | [] => 0
  | c :: cs => decodeHexNibChar c + 16 * decodeHexNibbles cs

/-- Fixed 9-character injective ASCII GDSII `PROPVALUE` label `"N" ++ 8 hex nibbles`. -/
def encodeNetPropHex32 (nid : Nat) : List Char :=
  'N' :: encodeHexNibbles 8 nid

/-- Wrap an official-mask `PlacedRect` into `StrictGdsRect` (`PROPATTR 1`, 9-char `PROPVALUE`, `.netId := 0`). -/
def officialRectToStrictGds (r : PlacedRect) : StrictGdsRect where
  rect     := { r with netId := 0 }
  propAttr := 1
  propVal  := encodeNetPropHex32 r.netId

private theorem encodeHexNibbles_length : ∀ (k v : Nat), (encodeHexNibbles k v).length = k
  | 0, _ => rfl
  | k + 1, v => congrArg Nat.succ (encodeHexNibbles_length k (ediv v 16))

private theorem hexNibChar_ascii_bounds {u : Nat} (hu : u < 16) :
    0 < (hexNibChar u).toNat ∧ (hexNibChar u).toNat < 256 ∧ decodeHexNibChar (hexNibChar u) = u := by
  revert hu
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
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  intro h; exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 16 u) h)

private theorem encodeHexNibbles_chars_valid :
    ∀ (k v : Nat) (c : Char), c ∈ encodeHexNibbles k v → 0 < c.toNat ∧ c.toNat < 256
  | 0, _, _, h => nomatch h
  | k + 1, v, c, hc => by
    cases hc with
    | head =>
      have hb := hexNibChar_ascii_bounds (emod_lt v 16 (by decide))
      exact ⟨hb.1, hb.2.1⟩
    | tail _ htl => exact encodeHexNibbles_chars_valid k (ediv v 16) c htl

theorem encodeNetPropHex32_validAscii (nid : Nat) :
    ValidGdsAsciiString (encodeNetPropHex32 nid) := by
  refine ⟨?_, ?_⟩
  · unfold encodeNetPropHex32
    change 4 + ((encodeHexNibbles 8 nid).length + 1) + 1 < 65536
    rw [encodeHexNibbles_length 8 nid]
    decide
  · intro c hc
    cases hc with
    | head => decide
    | tail _ htl => exact encodeHexNibbles_chars_valid 8 nid c htl

private def pow16 : Nat → Nat
  | 0 => 1
  | k + 1 => 16 * pow16 k

private theorem decodeHexNibbles_encode :
    ∀ (k v : Nat), v < pow16 k → decodeHexNibbles (encodeHexNibbles k v) = v
  | 0, v, hv => by
    dsimp only [pow16] at hv
    cases v with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)) hv)
  | k + 1, v, hv => by
    dsimp only [encodeHexNibbles, decodeHexNibbles]
    have hNib := (hexNibChar_ascii_bounds (emod_lt v 16 (by decide))).2.2
    rw [hNib]
    have hDivLt : ediv v 16 < pow16 k := by
      have hmul : 16 * ediv v 16 ≤ v := by
        have hle : 16 * ediv v 16 ≤ 16 * ediv v 16 + emod v 16 := Nat.le_add_right _ _
        rwa [ediv_mod_spec v 16 (by decide)] at hle
      cases Nat.lt_or_ge (ediv v 16) (pow16 k) with
      | inl hlt => exact hlt
      | inr hge =>
        have hbig : 16 * pow16 k ≤ 16 * ediv v 16 := Nat.mul_le_mul_left 16 hge
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hbig hmul) hv)
    rw [decodeHexNibbles_encode k (ediv v 16) hDivLt,
        Nat.add_comm (emod v 16) (16 * ediv v 16),
        ediv_mod_spec v 16 (by decide)]

theorem encodeNetPropHex32_inj {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    encodeNetPropHex32 a = encodeNetPropHex32 b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => congrArg encodeNetPropHex32 h⟩
  injection h with _ htl
  have h16 : pow16 8 = 4294967296 := rfl
  have da := decodeHexNibbles_encode 8 a (h16.symm ▸ ha)
  have db := decodeHexNibbles_encode 8 b (h16.symm ▸ hb)
  rw [← da, ← db, htl]

/-- Physical Calma GDSII v6.0 signed 32-bit coordinate & `netId` bound for a boundary channel. -/
def ChannelFitsGdsI32 (grid : DrcChannelGridSpec) (numTracks : Nat)
    (nets : List BoundaryPinNet) : Prop :=
  grid.wWire + grid.minSpaceM2 ≤ grid.colPitchX ∧
  grid.yBase + (numTracks + 1) * grid.trkPitchY + grid.wWire < 2147483648 ∧
  (∀ net ∈ nets, net.netId < 4294967296 ∧
    ∀ p ∈ net.pins, p.xCol * grid.colPitchX + grid.wWire < 2147483648)

private theorem pair_eq_false_of_or_ne {l1 d1 l2 d2 : Nat} (h : l1 ≠ l2 ∨ d1 ≠ d2) :
    ((l1 == l2) && (d1 == d2)) = false := by
  cases hl : (l1 == l2) with
  | false => rfl
  | true =>
    cases hd : (d1 == d2) with
    | false => rfl
    | true =>
      cases h with
      | inl hneL => exact False.elim (hneL (vfg_nat_eq_of_beq hl))
      | inr hneD => exact False.elim (hneD (vfg_nat_eq_of_beq hd))

private theorem lowerRect_kind_classify (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (r : PlacedRect)
    (hLayer : r.layer = grid.layerM1 ∨ r.layer = grid.layerM2 ∨ r.layer = grid.layerViaCut) :
    let lr := lowerRectToOfficialMask grid pdk r
    lr.netId = r.netId ∧
    lr.xLo = r.xLo ∧ lr.yLo = r.yLo ∧ lr.xHi = r.xHi ∧ lr.yHi = r.yHi ∧
    ((r.layer = grid.layerM1 ∧ lr.layer = pdk.layerM1 ∧ lr.datatype = pdk.dtM1) ∨
     (r.layer = grid.layerM2 ∧ lr.layer = pdk.layerM2 ∧ lr.datatype = pdk.dtM2) ∨
     (r.layer = grid.layerViaCut ∧ lr.layer = pdk.layerVia ∧ lr.datatype = pdk.dtVia)) := by
  unfold lowerRectToOfficialMask
  cases hLayer with
  | inl h1 =>
    rw [h1, vfg_nat_beq_refl grid.layerM1, if_pos rfl]
    exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | inr h23 =>
    cases h23 with
    | inl h2 =>
      have hne12 : (grid.layerM2 == grid.layerM1) = false :=
        vfg_nat_beq_false_of_ne (fun e => hg.m1_ne_m2 e.symm)
      rw [h2, hne12, if_neg Bool.false_ne_true, vfg_nat_beq_refl grid.layerM2, if_pos rfl]
      exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | inr h3 =>
      have hne13 : (grid.layerViaCut == grid.layerM1) = false :=
        vfg_nat_beq_false_of_ne (fun e => hg.m1_ne_via e.symm)
      have hne23 : (grid.layerViaCut == grid.layerM2) = false :=
        vfg_nat_beq_false_of_ne (fun e => hg.m2_ne_via e.symm)
      rw [h3, hne13, if_neg Bool.false_ne_true, hne23, if_neg Bool.false_ne_true]
      exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

private theorem emitted_rect_layer_dt_wf (grid : DrcChannelGridSpec) (numTracks : Nat)
    {assigned : List (BoundaryPinNet × Nat)}
    (hSelf : ∀ entry ∈ assigned,
      entry.1.pins ≠ [] ∧ entry.2 < numTracks ∧ VfgNoDup (entry.1.pins.map BoundaryPin.xCol))
    {r : PlacedRect}
    (hr : r ∈ emitBoundaryChannelRects grid numTracks assigned) :
    (r.layer = grid.layerM1 ∨ r.layer = grid.layerM2 ∨ r.layer = grid.layerViaCut) ∧
    r.datatype = grid.datatype ∧
    r.xLo ≤ r.xHi ∧ r.yLo ≤ r.yHi := by
  obtain ⟨e, he, hk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks r).mp hr
  obtain ⟨hne, htr, _⟩ := hSelf e he
  cases hk with
  | inl ht =>
    have hwf := boundaryTrunk_wf grid e.2 e.1 hne
    rw [ht]; exact ⟨Or.inr (Or.inl rfl), rfl, hwf.1, hwf.2⟩
  | inr hp =>
    obtain ⟨p, _, hps⟩ := hp
    cases hps with
    | inl hs =>
      have hwf := boundaryStub_wf grid numTracks e.2 e.1.netId htr p
      rw [hs]; exact ⟨Or.inl rfl, rfl, hwf.1, hwf.2⟩
    | inr hv =>
      have hwf := boundaryVia_wf grid e.1.netId p.xCol (trackY grid e.2)
      rw [hv]; exact ⟨Or.inr (Or.inr rfl), rfl, hwf.1, hwf.2⟩

private theorem official_via_adj_commutes (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    {a b : PlacedRect}
    (ha : a.layer = grid.layerM1 ∨ a.layer = grid.layerM2 ∨ a.layer = grid.layerViaCut)
    (hb : b.layer = grid.layerM1 ∨ b.layer = grid.layerM2 ∨ b.layer = grid.layerViaCut) :
    rectsOfficialViaAdjBlind pdk (lowerRectToOfficialMask grid pdk a)
      (lowerRectToOfficialMask grid pdk b) =
    rectsAdjViaCutBlind grid.layerViaCut a b := by
  obtain ⟨_, haX0, haY0, haX1, haY1, haK⟩ := lowerRect_kind_classify grid hg pdk a ha
  obtain ⟨_, hbX0, hbY0, hbX1, hbY1, hbK⟩ := lowerRect_kind_classify grid hg pdk b hb
  unfold rectsOfficialViaAdjBlind rectsSameMaskTouchBlind isOfficialViaMaskBlind
    rectsAdjViaCutBlind rectsTouchOrOverlapBlind
  rw [haX0, haY0, haX1, haY1, hbX0, hbY0, hbX1, hbY1]
  have hSameMask :
      (((lowerRectToOfficialMask grid pdk a).layer == (lowerRectToOfficialMask grid pdk b).layer) &&
       ((lowerRectToOfficialMask grid pdk a).datatype == (lowerRectToOfficialMask grid pdk b).datatype)) =
      (a.layer == b.layer) := by
    cases haK with
    | inl ha1 =>
      rw [ha1.1, ha1.2.1, ha1.2.2]
      cases hbK with
      | inl hb1 =>
        rw [hb1.1, hb1.2.1, hb1.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
      | inr hb23 =>
        cases hb23 with
        | inl hb2 =>
          rw [hb2.1, hb2.2.1, hb2.2.2, pair_eq_false_of_or_ne hpdk.m1_ne_m2_pair,
              vfg_nat_beq_false_of_ne hg.m1_ne_m2]
        | inr hb3 =>
          rw [hb3.1, hb3.2.1, hb3.2.2, pair_eq_false_of_or_ne hpdk.m1_ne_via_pair,
              vfg_nat_beq_false_of_ne hg.m1_ne_via]
    | inr ha23 =>
      cases ha23 with
      | inl ha2 =>
        rw [ha2.1, ha2.2.1, ha2.2.2]
        cases hbK with
        | inl hb1 =>
          have hsym : pdk.layerM2 ≠ pdk.layerM1 ∨ pdk.dtM2 ≠ pdk.dtM1 :=
            match hpdk.m1_ne_m2_pair with
            | Or.inl h => Or.inl (fun e => h e.symm)
            | Or.inr h => Or.inr (fun e => h e.symm)
          rw [hb1.1, hb1.2.1, hb1.2.2, pair_eq_false_of_or_ne hsym,
              vfg_nat_beq_false_of_ne (fun e => hg.m1_ne_m2 e.symm)]
        | inr hb23 =>
          cases hb23 with
          | inl hb2 =>
            rw [hb2.1, hb2.2.1, hb2.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
          | inr hb3 =>
            rw [hb3.1, hb3.2.1, hb3.2.2, pair_eq_false_of_or_ne hpdk.m2_ne_via_pair,
                vfg_nat_beq_false_of_ne hg.m2_ne_via]
      | inr ha3 =>
        rw [ha3.1, ha3.2.1, ha3.2.2]
        cases hbK with
        | inl hb1 =>
          have hsym : pdk.layerVia ≠ pdk.layerM1 ∨ pdk.dtVia ≠ pdk.dtM1 :=
            match hpdk.m1_ne_via_pair with
            | Or.inl h => Or.inl (fun e => h e.symm)
            | Or.inr h => Or.inr (fun e => h e.symm)
          rw [hb1.1, hb1.2.1, hb1.2.2, pair_eq_false_of_or_ne hsym,
              vfg_nat_beq_false_of_ne (fun e => hg.m1_ne_via e.symm)]
        | inr hb23 =>
          cases hb23 with
          | inl hb2 =>
            have hsym : pdk.layerVia ≠ pdk.layerM2 ∨ pdk.dtVia ≠ pdk.dtM2 :=
              match hpdk.m2_ne_via_pair with
              | Or.inl h => Or.inl (fun e => h e.symm)
              | Or.inr h => Or.inr (fun e => h e.symm)
            rw [hb2.1, hb2.2.1, hb2.2.2, pair_eq_false_of_or_ne hsym,
                vfg_nat_beq_false_of_ne (fun e => hg.m2_ne_via e.symm)]
          | inr hb3 =>
            rw [hb3.1, hb3.2.1, hb3.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
  have hViaA :
      (((lowerRectToOfficialMask grid pdk a).layer == pdk.layerVia) &&
       ((lowerRectToOfficialMask grid pdk a).datatype == pdk.dtVia)) =
      (a.layer == grid.layerViaCut) := by
    cases haK with
    | inl ha1 =>
      rw [ha1.1, ha1.2.1, ha1.2.2, pair_eq_false_of_or_ne hpdk.m1_ne_via_pair,
          vfg_nat_beq_false_of_ne hg.m1_ne_via]
    | inr ha23 =>
      cases ha23 with
      | inl ha2 =>
        rw [ha2.1, ha2.2.1, ha2.2.2, pair_eq_false_of_or_ne hpdk.m2_ne_via_pair,
            vfg_nat_beq_false_of_ne hg.m2_ne_via]
      | inr ha3 =>
        rw [ha3.1, ha3.2.1, ha3.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
  have hViaB :
      (((lowerRectToOfficialMask grid pdk b).layer == pdk.layerVia) &&
       ((lowerRectToOfficialMask grid pdk b).datatype == pdk.dtVia)) =
      (b.layer == grid.layerViaCut) := by
    cases hbK with
    | inl hb1 =>
      rw [hb1.1, hb1.2.1, hb1.2.2, pair_eq_false_of_or_ne hpdk.m1_ne_via_pair,
          vfg_nat_beq_false_of_ne hg.m1_ne_via]
    | inr hb23 =>
      cases hb23 with
      | inl hb2 =>
        rw [hb2.1, hb2.2.1, hb2.2.2, pair_eq_false_of_or_ne hpdk.m2_ne_via_pair,
            vfg_nat_beq_false_of_ne hg.m2_ne_via]
      | inr hb3 =>
        rw [hb3.1, hb3.2.1, hb3.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
  rw [hSameMask, hViaA, hViaB]

private theorem official_mask_eq_layer_of_grid (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    {a b : PlacedRect}
    (ha : a.layer = grid.layerM1 ∨ a.layer = grid.layerM2 ∨ a.layer = grid.layerViaCut)
    (hb : b.layer = grid.layerM1 ∨ b.layer = grid.layerM2 ∨ b.layer = grid.layerViaCut)
    (hL : (lowerRectToOfficialMask grid pdk a).layer = (lowerRectToOfficialMask grid pdk b).layer)
    (hD : (lowerRectToOfficialMask grid pdk a).datatype = (lowerRectToOfficialMask grid pdk b).datatype) :
    a.layer = b.layer := by
  obtain ⟨_, _, _, _, _, haK⟩ := lowerRect_kind_classify grid hg pdk a ha
  obtain ⟨_, _, _, _, _, hbK⟩ := lowerRect_kind_classify grid hg pdk b hb
  cases haK with
  | inl ha1 =>
    cases hbK with
    | inl hb1 => exact ha1.1.trans hb1.1.symm
    | inr hb23 =>
      cases hb23 with
      | inl hb2 =>
        cases hpdk.m1_ne_m2_pair with
        | inl h => exact False.elim (h (ha1.2.1.symm.trans (hL.trans hb2.2.1)))
        | inr h => exact False.elim (h (ha1.2.2.symm.trans (hD.trans hb2.2.2)))
      | inr hb3 =>
        cases hpdk.m1_ne_via_pair with
        | inl h => exact False.elim (h (ha1.2.1.symm.trans (hL.trans hb3.2.1)))
        | inr h => exact False.elim (h (ha1.2.2.symm.trans (hD.trans hb3.2.2)))
  | inr ha23 =>
    cases ha23 with
    | inl ha2 =>
      cases hbK with
      | inl hb1 =>
        cases hpdk.m1_ne_m2_pair with
        | inl h => exact False.elim (h (hb1.2.1.symm.trans (hL.symm.trans ha2.2.1)))
        | inr h => exact False.elim (h (hb1.2.2.symm.trans (hD.symm.trans ha2.2.2)))
      | inr hb23 =>
        cases hb23 with
        | inl hb2 => exact ha2.1.trans hb2.1.symm
        | inr hb3 =>
          cases hpdk.m2_ne_via_pair with
          | inl h => exact False.elim (h (ha2.2.1.symm.trans (hL.trans hb3.2.1)))
          | inr h => exact False.elim (h (ha2.2.2.symm.trans (hD.trans hb3.2.2)))
    | inr ha3 =>
      cases hbK with
      | inl hb1 =>
        cases hpdk.m1_ne_via_pair with
        | inl h => exact False.elim (h (hb1.2.1.symm.trans (hL.symm.trans ha3.2.1)))
        | inr h => exact False.elim (h (hb1.2.2.symm.trans (hD.symm.trans ha3.2.2)))
      | inr hb23 =>
        cases hb23 with
        | inl hb2 =>
          cases hpdk.m2_ne_via_pair with
          | inl h => exact False.elim (h (hb2.2.1.symm.trans (hL.symm.trans ha3.2.1)))
          | inr h => exact False.elim (h (hb2.2.2.symm.trans (hD.symm.trans ha3.2.2)))
        | inr hb3 => exact ha3.1.trans hb3.1.symm

private theorem list_any_map_p9 {α β : Type} (f : α → β) (P : β → Bool) :
    ∀ (xs : List α), (xs.map f).any P = xs.any (fun x => P (f x))
  | [] => rfl
  | x :: tl => by
    dsimp only [List.map, List.any]
    cases P (f x) with
    | true => rfl
    | false => exact list_any_map_p9 f P tl

private theorem list_filter_map_p9 {α β : Type} (f : α → β) (P : β → Bool) :
    ∀ (xs : List α), (xs.map f).filter P = (xs.filter (fun x => P (f x))).map f
  | [] => rfl
  | x :: tl => by
    dsimp only [List.map, List.filter]
    cases P (f x) with
    | true => exact congrArg (List.cons (f x)) (list_filter_map_p9 f P tl)
    | false => exact list_filter_map_p9 f P tl

private theorem mem_map_iff_p9 {α β : Type} (f : α → β) {y : β} :
    ∀ {xs : List α}, y ∈ xs.map f ↔ ∃ x ∈ xs, f x = y
  | [] => Iff.intro (fun h => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | x :: tl => by
    dsimp only [List.map]
    refine ⟨?_, ?_⟩
    · intro h
      cases h with
      | head => exact ⟨x, List.Mem.head _, rfl⟩
      | tail _ htl =>
        obtain ⟨z, hz, heq⟩ := (mem_map_iff_p9 f).mp htl
        exact ⟨z, List.Mem.tail _ hz, heq⟩
    · intro ⟨z, hz, heq⟩
      cases hz with
      | head => rw [← heq]; exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ ((mem_map_iff_p9 f).mpr ⟨z, htl, heq⟩)

private theorem expandOfficialBlindFrontier_eraseNetId (pdk : OfficialPdkMaskMap)
    (rects : List PlacedRect) :
    ∀ (fuel : Nat) (frontier : List PlacedRect),
      expandOfficialBlindFrontier pdk (rects.map (fun r => { r with netId := 0 })) fuel
        (frontier.map (fun r => { r with netId := 0 })) =
      (expandOfficialBlindFrontier pdk rects fuel frontier).map (fun r => { r with netId := 0 })
  | 0, _ => rfl
  | fuel + 1, frontier => by
    unfold expandOfficialBlindFrontier
    have hFilter :
        (rects.map (fun r => { r with netId := 0 })).filter (fun q =>
          (frontier.map (fun r => { r with netId := 0 })).any (fun f => rectsOfficialViaAdjBlind pdk f q) ||
          (frontier.map (fun r => { r with netId := 0 })).any (fun f => rectGeomEqBlind f q)) =
        (rects.filter (fun q =>
          frontier.any (fun f => rectsOfficialViaAdjBlind pdk f q) ||
          frontier.any (fun f => rectGeomEqBlind f q))).map (fun r => { r with netId := 0 }) := by
      rw [list_filter_map_p9]
      have hcongr : ∀ (xs : List PlacedRect),
          xs.filter (fun q =>
            (frontier.map (fun r => { r with netId := 0 })).any
              (fun f => rectsOfficialViaAdjBlind pdk f { q with netId := 0 }) ||
            (frontier.map (fun r => { r with netId := 0 })).any
              (fun f => rectGeomEqBlind f { q with netId := 0 })) =
          xs.filter (fun q =>
            frontier.any (fun f => rectsOfficialViaAdjBlind pdk f q) ||
            frontier.any (fun f => rectGeomEqBlind f q)) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x tl ih =>
          dsimp only [List.filter]
          rw [list_any_map_p9, list_any_map_p9]
          have hPredEq :
              ((frontier.any fun x_1 =>
                  rectsOfficialViaAdjBlind pdk { x_1 with netId := 0 } { x with netId := 0 }) ||
               (frontier.any fun x_1 =>
                  rectGeomEqBlind { x_1 with netId := 0 } { x with netId := 0 })) =
              ((frontier.any fun f => rectsOfficialViaAdjBlind pdk f x) ||
               (frontier.any fun f => rectGeomEqBlind f x)) := rfl
          rw [hPredEq]
          cases (frontier.any (fun f => rectsOfficialViaAdjBlind pdk f x) ||
                 frontier.any (fun f => rectGeomEqBlind f x)) with
          | true => exact congrArg (List.cons x) ih
          | false => exact ih
      rw [hcongr]
    rw [hFilter]
    exact expandOfficialBlindFrontier_eraseNetId pdk rects fuel _

/-- Unconditional net-ID erasure invariance: `geomOfficialMaskReachableBlind` returns the exact
    same `Bool` after zeroing `.netId := 0` on every polygon (as in GDSII binary streams). -/
theorem geomOfficialMaskReachableBlind_eraseNetId (pdk : OfficialPdkMaskMap)
    (rects : List PlacedRect) (a b : PlacedRect) :
    geomOfficialMaskReachableBlind pdk (rects.map (fun r => { r with netId := 0 }))
      { a with netId := 0 } { b with netId := 0 } =
    geomOfficialMaskReachableBlind pdk rects a b := by
  unfold geomOfficialMaskReachableBlind
  rw [vfgListLengthMap _ rects]
  have hexp := expandOfficialBlindFrontier_eraseNetId pdk rects rects.length [a]
  dsimp only [List.map] at hexp
  rw [hexp, list_any_map_p9]
  rfl

private theorem rectGeomEqBlind_refl (r : PlacedRect) : rectGeomEqBlind r r = true := by
  unfold rectGeomEqBlind
  rw [vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl,
      vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]
  rfl

private theorem rectGeomEqBlind_lower_eq_beq (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat))
    (hvalid : ValidBoundaryAssignment grid numTracks assigned)
    {a b : PlacedRect}
    (ha : a ∈ emitBoundaryChannelRects grid numTracks assigned)
    (hb : b ∈ emitBoundaryChannelRects grid numTracks assigned) :
    rectGeomEqBlind (lowerRectToOfficialMask grid pdk a)
      (lowerRectToOfficialMask grid pdk b) = (a == b) := by
  cases decEq a b with
  | isTrue heq =>
    subst heq
    rw [rectGeomEqBlind_refl, vfg_placedRect_beq_refl]
  | isFalse hne =>
    have hRhs : (a == b) = false := decide_eq_false hne
    rw [hRhs]
    cases hG : rectGeomEqBlind (lowerRectToOfficialMask grid pdk a)
        (lowerRectToOfficialMask grid pdk b) with
    | false => rfl
    | true =>
      unfold rectGeomEqBlind at hG
      obtain ⟨h5, hyHiB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG
      obtain ⟨h4, hxHiB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h5
      obtain ⟨h3, hyLoB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h4
      obtain ⟨h2, hxLoB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
      obtain ⟨hLB, hDB⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
      obtain ⟨hSelf, hPair, _⟩ := hvalid
      obtain ⟨haL, haDt, haXwf, haYwf⟩ := emitted_rect_layer_dt_wf grid numTracks hSelf ha
      obtain ⟨hbL, hbDt, _, _⟩ := emitted_rect_layer_dt_wf grid numTracks hSelf hb
      obtain ⟨_, haX0, haY0, haX1, haY1, _⟩ := lowerRect_kind_classify grid hg pdk a haL
      obtain ⟨_, hbX0, hbY0, hbX1, hbY1, _⟩ := lowerRect_kind_classify grid hg pdk b hbL
      have hLayerEq : a.layer = b.layer :=
        official_mask_eq_layer_of_grid grid hg pdk hpdk haL hbL
          (vfg_nat_eq_of_beq hLB) (vfg_nat_eq_of_beq hDB)
      have hDtEq : a.datatype = b.datatype := haDt.trans hbDt.symm
      have hX0Eq : a.xLo = b.xLo := haX0.symm.trans ((vfg_nat_eq_of_beq hxLoB).trans hbX0)
      have hY0Eq : a.yLo = b.yLo := haY0.symm.trans ((vfg_nat_eq_of_beq hyLoB).trans hbY0)
      have hX1Eq : a.xHi = b.xHi := haX1.symm.trans ((vfg_nat_eq_of_beq hxHiB).trans hbX1)
      have hY1Eq : a.yHi = b.yHi := haY1.symm.trans ((vfg_nat_eq_of_beq hyHiB).trans hbY1)
      have hNetEq : a.netId = b.netId := by
        cases decEq a.netId b.netId with
        | isTrue h => exact h
        | isFalse hNetNe =>
          obtain ⟨e1, he1, hak⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks a).mp ha
          obtain ⟨e2, he2, hbk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks b).mp hb
          have haId := boundary_rect_netId_of_kind grid numTracks e1 hak
          have hbId := boundary_rect_netId_of_kind grid numTracks e2 hbk
          have heNe : e1 ≠ e2 := fun e =>
            hNetNe (haId.trans ((congrArg (fun z => z.1.netId) e).trans hbId.symm))
          have hP := hPair e1 he1 e2 he2 heNe
          have hsep := boundary_rects_sep_pair grid hg numTracks
            (hSelf e1 he1).2.1 (hSelf e2 he2).2.1 (hSelf e1 he1).1 (hSelf e2 he2).1
            hP.2.1 hP.2.2 hak hbk
          exact False.elim (lvs_no_overlap_of_manhattan_spacing (minDrcSpace grid) a b
            (validDrcGrid_minSpace_pos grid hg) hsep
            ⟨hLayerEq, hX1Eq ▸ haXwf, hX0Eq ▸ haXwf, hY1Eq ▸ haYwf, hY0Eq ▸ haYwf⟩)
      have hEq : a = b := by
        cases a; cases b
        dsimp only at hLayerEq hDtEq hNetEq hX0Eq hY0Eq hX1Eq hY1Eq
        subst hLayerEq hDtEq hNetEq hX0Eq hY0Eq hX1Eq hY1Eq
        rfl
      exact False.elim (hne hEq)

private theorem expandOfficialBlindFrontier_lower_commutes
    (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat))
    (hvalid : ValidBoundaryAssignment grid numTracks assigned) :
    let rects := emitBoundaryChannelRects grid numTracks assigned
    ∀ (fuel : Nat) (frontier : List PlacedRect),
      (∀ f ∈ frontier, f ∈ rects) →
      expandOfficialBlindFrontier pdk (rects.map (lowerRectToOfficialMask grid pdk)) fuel
        (frontier.map (lowerRectToOfficialMask grid pdk)) =
      (expandBlindFrontier grid.layerViaCut rects fuel frontier).map
        (lowerRectToOfficialMask grid pdk)
  | 0, _, _ => rfl
  | fuel + 1, frontier, hfr => by
    let rects := emitBoundaryChannelRects grid numTracks assigned
    let lower := lowerRectToOfficialMask grid pdk
    unfold expandOfficialBlindFrontier expandBlindFrontier
    have hAnyAdj : ∀ (q : PlacedRect), q ∈ rects →
        ∀ (fr : List PlacedRect), (∀ f ∈ fr, f ∈ rects) →
          (fr.map lower).any (fun lf => rectsOfficialViaAdjBlind pdk lf (lower q)) =
          fr.any (fun f => rectsAdjViaCutBlind grid.layerViaCut f q) := by
      intro q hq fr
      induction fr with
      | nil => intro _; rfl
      | cons f tl ih =>
        intro hsub
        dsimp only [List.map, List.any]
        have hfL := (emitted_rect_layer_dt_wf grid numTracks hvalid.1 (hsub f (List.Mem.head _))).1
        have hqL := (emitted_rect_layer_dt_wf grid numTracks hvalid.1 hq).1
        rw [official_via_adj_commutes grid hg pdk hpdk hfL hqL]
        cases rectsAdjViaCutBlind grid.layerViaCut f q with
        | true => rfl
        | false => exact ih (fun x hx => hsub x (List.Mem.tail _ hx))
    have hAnyEq : ∀ (q : PlacedRect), q ∈ rects →
        ∀ (fr : List PlacedRect), (∀ f ∈ fr, f ∈ rects) →
          (fr.map lower).any (fun lf => rectGeomEqBlind lf (lower q)) =
          fr.any (fun f => f == q) := by
      intro q hq fr
      induction fr with
      | nil => intro _; rfl
      | cons f tl ih =>
        intro hsub
        dsimp only [List.map, List.any]
        rw [rectGeomEqBlind_lower_eq_beq grid hg pdk hpdk numTracks assigned hvalid
              (hsub f (List.Mem.head _)) hq]
        cases (f == q) with
        | true => rfl
        | false => exact ih (fun x hx => hsub x (List.Mem.tail _ hx))
    have hFilter :
        ∀ (xs : List PlacedRect), (∀ q ∈ xs, q ∈ rects) →
          (xs.map lower).filter (fun lq =>
            (frontier.map lower).any (fun lf => rectsOfficialViaAdjBlind pdk lf lq) ||
            (frontier.map lower).any (fun lf => rectGeomEqBlind lf lq)) =
          (xs.filter (fun q =>
            frontier.any (fun f => rectsAdjViaCutBlind grid.layerViaCut f q) ||
            frontier.any (fun f => f == q))).map lower := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons q tl ih =>
        intro hxs
        have hqIn := hxs q (List.Mem.head _)
        dsimp only [List.map, List.filter]
        rw [hAnyAdj q hqIn frontier hfr, hAnyEq q hqIn frontier hfr]
        cases (frontier.any (fun f => rectsAdjViaCutBlind grid.layerViaCut f q) ||
               frontier.any (fun f => f == q)) with
        | true =>
          exact congrArg (List.cons (lower q)) (ih (fun x hx => hxs x (List.Mem.tail _ hx)))
        | false => exact ih (fun x hx => hxs x (List.Mem.tail _ hx))
    rw [hFilter rects (fun q hq => hq)]
    exact expandOfficialBlindFrontier_lower_commutes grid hg pdk hpdk numTracks assigned hvalid
      fuel _ (fun q hq => (_root_.AxiomaticCircuits.shared_598_mem_of_mem_filter hq).1)

private theorem expandBlindFrontier_subset_p9 (layerViaCut : Nat) (rects : List PlacedRect) :
    ∀ (fuel : Nat) (frontier : List PlacedRect),
      (∀ f ∈ frontier, f ∈ rects) →
      ∀ r ∈ expandBlindFrontier layerViaCut rects fuel frontier, r ∈ rects
  | 0, _, hfr, r, hr => hfr r hr
  | fuel + 1, _, _, r, hr =>
    expandBlindFrontier_subset_p9 layerViaCut rects fuel _
      (fun _ hq => (_root_.AxiomaticCircuits.shared_598_mem_of_mem_filter hq).1) r hr

private theorem geomOfficialMaskReachableBlind_lower_commutes
    (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat))
    (hvalid : ValidBoundaryAssignment grid numTracks assigned)
    {a b : PlacedRect}
    (ha : a ∈ emitBoundaryChannelRects grid numTracks assigned)
    (hb : b ∈ emitBoundaryChannelRects grid numTracks assigned) :
    geomOfficialMaskReachableBlind pdk
      ((emitBoundaryChannelRects grid numTracks assigned).map (lowerRectToOfficialMask grid pdk))
      (lowerRectToOfficialMask grid pdk a) (lowerRectToOfficialMask grid pdk b) =
    geomViaCutReachableBlind grid.layerViaCut
      (emitBoundaryChannelRects grid numTracks assigned) a b := by
  let rects := emitBoundaryChannelRects grid numTracks assigned
  let lower := lowerRectToOfficialMask grid pdk
  unfold geomOfficialMaskReachableBlind geomViaCutReachableBlind
  rw [vfgListLengthMap lower rects]
  have hfr : ∀ f ∈ ([a] : List PlacedRect), f ∈ rects := fun f hf => by
    cases hf with | head => exact ha | tail _ h0 => nomatch h0
  have hexp := expandOfficialBlindFrontier_lower_commutes grid hg pdk hpdk numTracks assigned
    hvalid rects.length [a] hfr
  dsimp only [List.map] at hexp
  rw [hexp]
  have hSub := expandBlindFrontier_subset_p9 grid.layerViaCut rects rects.length [a] hfr
  have hAny : ∀ (fr : List PlacedRect), (∀ r ∈ fr, r ∈ rects) →
      (fr.map lower).any (fun lr => rectGeomEqBlind lr (lower b)) =
      fr.any (fun r => r == b) := by
    intro fr
    induction fr with
    | nil => intro _; rfl
    | cons r tl ih =>
      intro hs
      dsimp only [List.map, List.any]
      rw [rectGeomEqBlind_lower_eq_beq grid hg pdk hpdk numTracks assigned hvalid
            (hs r (List.Mem.head _)) hb]
      cases (r == b) with
      | true => rfl
      | false => exact ih (fun x hx => hs x (List.Mem.tail _ hx))
  exact hAny _ hSub

private def coordSeparatedP9 (sp : Nat) (a b : PlacedRect) : Prop :=
  sp ≤ intervalGap1D a.xLo a.xHi b.xLo b.xHi ∨
  sp ≤ intervalGap1D a.yLo a.yHi b.yLo b.yHi

private theorem coordSep_x_left_p9 {d : Nat} {a b : PlacedRect} (h : a.xHi + d ≤ b.xLo) :
    coordSeparatedP9 d a b := by
  refine Or.inl ?_
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : a.xHi < b.xLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    rw [if_pos hlt]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le
      (by rw [Nat.add_comm (k + 1) a.xHi]; exact h)

private theorem coordSep_x_right_p9 {d : Nat} {a b : PlacedRect}
    (ha : a.xLo ≤ a.xHi) (hb : b.xLo ≤ b.xHi) (h : b.xHi + d ≤ a.xLo) :
    coordSeparatedP9 d a b := by
  refine Or.inl ?_
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt2 : b.xHi < a.xLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    have hnot1 : ¬ (a.xHi < b.xLo) :=
      Nat.not_lt_of_ge (Nat.le_trans hb (Nat.le_trans (Nat.le_of_lt hlt2) ha))
    rw [if_neg hnot1, if_pos hlt2]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le
      (by rw [Nat.add_comm (k + 1) b.xHi]; exact h)

private theorem coordSep_y_left_p9 {d : Nat} {a b : PlacedRect} (h : a.yHi + d ≤ b.yLo) :
    coordSeparatedP9 d a b := by
  refine Or.inr ?_
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : a.yHi < b.yLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    rw [if_pos hlt]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le
      (by rw [Nat.add_comm (k + 1) a.yHi]; exact h)

private theorem coordSep_y_right_p9 {d : Nat} {a b : PlacedRect}
    (ha : a.yLo ≤ a.yHi) (hb : b.yLo ≤ b.yHi) (h : b.yHi + d ≤ a.yLo) :
    coordSeparatedP9 d a b := by
  refine Or.inr ?_
  unfold intervalGap1D
  cases d with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt2 : b.yHi < a.yLo :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h
    have hnot1 : ¬ (a.yHi < b.yLo) :=
      Nat.not_lt_of_ge (Nat.le_trans hb (Nat.le_trans (Nat.le_of_lt hlt2) ha))
    rw [if_neg hnot1, if_pos hlt2]
    exact _root_.AxiomaticCircuits.shared_512_w1a5_zn_le_sub_of_add_le
      (by rw [Nat.add_comm (k + 1) b.yHi]; exact h)

private def orderedLayerCoordClear (gridL sp : Nat) : List PlacedRect → Prop
  | [] => True
  | r :: rs =>
    (∀ q ∈ rs, r.layer = gridL → q.layer = gridL → coordSeparatedP9 sp r q) ∧
    orderedLayerCoordClear gridL sp rs

private theorem orderedLayerCoordClear_append {gridL sp : Nat} :
    ∀ {xs ys : List PlacedRect},
      orderedLayerCoordClear gridL sp xs →
      orderedLayerCoordClear gridL sp ys →
      (∀ x ∈ xs, ∀ y ∈ ys, x.layer = gridL → y.layer = gridL → coordSeparatedP9 sp x y) →
      orderedLayerCoordClear gridL sp (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, ⟨hx, hxs⟩, hys, hcross => by
    refine ⟨?_, orderedLayerCoordClear_append hxs hys
      (fun a ha b hb => hcross a (List.Mem.tail _ ha) b hb)⟩
    intro q hq hxL hqL
    cases vfg_mem_append_iff.mp hq with
    | inl h1 => exact hx q h1 hxL hqL
    | inr h2 => exact hcross x (List.Mem.head _) q h2 hxL hqL

private theorem drcPairwiseClear_filterMask_of_ordered
    (grid : DrcChannelGridSpec) (pdk : OfficialPdkMaskMap)
    (maskL maskDt gridL sp : Nat) :
    ∀ (xs : List PlacedRect),
      (∀ r ∈ xs,
        let lr := lowerRectToOfficialMask grid pdk r
        lr.xLo = r.xLo ∧ lr.yLo = r.yLo ∧ lr.xHi = r.xHi ∧ lr.yHi = r.yHi ∧
        (((lr.layer == maskL) && (lr.datatype == maskDt)) = (r.layer == gridL))) →
      orderedLayerCoordClear gridL sp xs →
      drcPairwiseClear sp (filterMaskPair maskL maskDt (xs.map (lowerRectToOfficialMask grid pdk)))
  | [], _, _ => True.intro
  | r :: rs, hMask, ⟨hHead, hTail⟩ => by
    unfold filterMaskPair at *
    dsimp only [List.map, List.filter]
    have hrM := hMask r (List.Mem.head _)
    have hTailDrc := drcPairwiseClear_filterMask_of_ordered grid pdk maskL maskDt gridL sp rs
      (fun x hx => hMask x (List.Mem.tail _ hx)) hTail
    cases hKeep : (((lowerRectToOfficialMask grid pdk r).layer == maskL) &&
                   ((lowerRectToOfficialMask grid pdk r).datatype == maskDt)) with
    | false => exact hTailDrc
    | true =>
      refine ⟨?_, hTailDrc⟩
      intro lq hlq
      obtain ⟨hlqMap, hqKeep⟩ := _root_.AxiomaticCircuits.shared_598_mem_of_mem_filter hlq
      obtain ⟨q, hqIn, hqEq⟩ := (mem_map_iff_p9 (lowerRectToOfficialMask grid pdk)).mp hlqMap
      have hqM := hMask q (List.Mem.tail _ hqIn)
      have hrL : r.layer = gridL := vfg_nat_eq_of_beq (hrM.2.2.2.2.symm.trans hKeep)
      have hqL : q.layer = gridL :=
        vfg_nat_eq_of_beq (hqM.2.2.2.2.symm.trans (hqEq.symm ▸ hqKeep))
      have hSep := hHead q hqIn hrL hqL
      unfold coordSeparatedP9 at hSep
      rw [← hqEq]
      refine Or.inr ?_
      rw [hrM.1, hrM.2.1, hrM.2.2.1, hrM.2.2.2.1,
          hqM.1, hqM.2.1, hqM.2.2.1, hqM.2.2.2.1]
      exact hSep

private theorem boundary_per_layer_sep_pair (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid)
    (hPitchXM2 : grid.wWire + grid.minSpaceM2 ≤ grid.colPitchX)
    (numTracks : Nat)
    {t1 t2 : Nat} {net1 net2 : BoundaryPinNet}
    (ht1 : t1 < numTracks) (ht2 : t2 < numTracks)
    (hne1 : net1.pins ≠ []) (hne2 : net2.pins ≠ [])
    (hSameTr : t1 = t2 →
      rtl_intervalDisjoint grid.dMinCols
        (pinsMinCol net1.pins, pinsMaxCol net1.pins)
        (pinsMinCol net2.pins, pinsMaxCol net2.pins))
    (hVcg : ∀ p1 ∈ net1.pins, ∀ p2 ∈ net2.pins, p1.xCol = p2.xCol →
      (p1.side = .bot ∧ p2.side = .top ∧ t1 < t2) ∨
      (p1.side = .top ∧ p2.side = .bot ∧ t2 < t1))
    {r q : PlacedRect}
    (hr : r = mkBoundaryTrunkM2 grid t1 net1 ∨
      ∃ p1 ∈ net1.pins, r = mkBoundaryStubM1 grid numTracks t1 net1.netId p1 ∨
        r = mkViaCutRect grid net1.netId p1.xCol (trackY grid t1))
    (hq : q = mkBoundaryTrunkM2 grid t2 net2 ∨
      ∃ p2 ∈ net2.pins, q = mkBoundaryStubM1 grid numTracks t2 net2.netId p2 ∨
        q = mkViaCutRect grid net2.netId p2.xCol (trackY grid t2)) :
    (r.layer = grid.layerM1 → q.layer = grid.layerM1 → coordSeparatedP9 grid.minSpaceM1 r q) ∧
    (r.layer = grid.layerM2 → q.layer = grid.layerM2 → coordSeparatedP9 grid.minSpaceM2 r q) ∧
    (r.layer = grid.layerViaCut → q.layer = grid.layerViaCut → coordSeparatedP9 grid.minSpaceVia r q) := by
  have hM1SepX : ∀ {c1 c2 : Nat}, c1 < c2 →
      c1 * grid.colPitchX + grid.wWire + grid.minSpaceM1 ≤ c2 * grid.colPitchX := fun hc =>
    vfg_gap_of_pitch_drc hc hg.pitchX_drc
  have hM2SepX : ∀ {c1 c2 : Nat}, c1 < c2 →
      c1 * grid.colPitchX + grid.wWire + grid.minSpaceM2 ≤ c2 * grid.colPitchX := fun hc =>
    vfg_gap_of_pitch_drc hc hPitchXM2
  have hM2SepY : ∀ {a b : Nat}, a < b →
      trackY grid a + grid.wWire + grid.minSpaceM2 ≤ trackY grid b := fun hab =>
    vfg_track_gap_of_pitch_drc hab hg.pitchY_drc
  have hM1SepY : ∀ {a b : Nat}, a < b →
      trackY grid a + grid.wWire + grid.minSpaceM1 ≤ trackY grid b := fun hab =>
    vfg_track_gap_of_pitch_drc hab hg.pitchY_m1_drc
  have hViaSepX : ∀ {c1 c2 : Nat}, c1 < c2 →
      c1 * grid.colPitchX + viaCutOffset grid + grid.viaCutSize + grid.minSpaceVia ≤
        c2 * grid.colPitchX + viaCutOffset grid := fun hc =>
    vfg_via_gap_of_pitch_drc hc hg.viaSpace_x_drc
  have hViaSepY : ∀ {a b : Nat}, a < b →
      trackY grid a + viaCutOffset grid + grid.viaCutSize + grid.minSpaceVia ≤
        trackY grid b + viaCutOffset grid := fun {a b} hab => by
    have h1 := vfg_via_gap_of_pitch_drc (off := viaCutOffset grid)
      (Nat.succ_lt_succ hab) hg.viaSpace_y_drc
    have h2 : grid.yBase + ((a + 1) * grid.trkPitchY + viaCutOffset grid + grid.viaCutSize + grid.minSpaceVia) ≤
        grid.yBase + ((b + 1) * grid.trkPitchY + viaCutOffset grid) :=
      Nat.add_le_add_left h1 grid.yBase
    dsimp only [trackY]
    rw [Nat.add_assoc grid.yBase ((a + 1) * grid.trkPitchY) (viaCutOffset grid),
        Nat.add_assoc grid.yBase ((a + 1) * grid.trkPitchY + viaCutOffset grid) grid.viaCutSize,
        Nat.add_assoc grid.yBase ((a + 1) * grid.trkPitchY + viaCutOffset grid + grid.viaCutSize) grid.minSpaceVia,
        Nat.add_assoc grid.yBase ((b + 1) * grid.trkPitchY) (viaCutOffset grid)]
    exact h2
  rcases hr with hrT | ⟨p1, hp1, hrS | hrV⟩
  · rcases hq with hqT | ⟨p2, _, hqS | hqV⟩
    · rw [hrT, hqT]
      refine ⟨fun h1 _ => False.elim (hg.m1_ne_m2 h1.symm), fun _ _ => ?_,
              fun h3 _ => False.elim (hg.m2_ne_via h3)⟩
      cases Nat.lt_or_ge t1 t2 with
      | inl hlt => exact coordSep_y_left_p9 (hM2SepY hlt)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt =>
          exact coordSep_y_right_p9 (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hM2SepY hgt)
        | inl heq =>
          cases hSameTr heq.symm with
          | inl hs1 =>
            have hlt : pinsMaxCol net1.pins < pinsMinCol net2.pins :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs1
            exact coordSep_x_left_p9 (hM2SepX hlt)
          | inr hs2 =>
            have hlt : pinsMaxCol net2.pins < pinsMinCol net1.pins :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg.dMin_pos) hs2
            exact coordSep_x_right_p9 (boundaryTrunk_wf grid t1 net1 hne1).1
              (boundaryTrunk_wf grid t2 net2 hne2).1 (hM2SepX hlt)
    · rw [hrT, hqS]
      exact ⟨fun h1 _ => False.elim (hg.m1_ne_m2 h1.symm),
             fun _ h2 => False.elim (hg.m1_ne_m2 h2),
             fun h3 _ => False.elim (hg.m2_ne_via h3)⟩
    · rw [hrT, hqV]
      exact ⟨fun h1 _ => False.elim (hg.m1_ne_m2 h1.symm),
             fun _ h2 => False.elim (hg.m2_ne_via h2.symm),
             fun h3 _ => False.elim (hg.m2_ne_via h3)⟩
  · rcases hq with hqT | ⟨p2, hp2, hqS | hqV⟩
    · rw [hrS, hqT]
      exact ⟨fun _ h1 => False.elim (hg.m1_ne_m2 h1.symm),
             fun h2 _ => False.elim (hg.m1_ne_m2 h2),
             fun h3 _ => False.elim (hg.m1_ne_via h3)⟩
    · rw [hrS, hqS]
      refine ⟨fun _ _ => ?_, fun h2 _ => False.elim (hg.m1_ne_m2 h2),
              fun h3 _ => False.elim (hg.m1_ne_via h3)⟩
      cases Nat.lt_or_ge p1.xCol p2.xCol with
      | inl hlt => exact coordSep_x_left_p9 (hM1SepX hlt)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt =>
          exact coordSep_x_right_p9 (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hM1SepX hgt)
        | inl heq =>
          rcases hVcg p1 hp1 p2 hp2 heq.symm with ⟨hs1, hs2, htlt⟩ | ⟨hs1, hs2, htgt⟩
          · dsimp only [mkBoundaryStubM1]; rw [hs1, hs2]
            exact coordSep_y_left_p9 (hM1SepY htlt)
          · have hwf1 := (boundaryStub_wf grid numTracks t1 net1.netId ht1 p1).2
            have hwf2 := (boundaryStub_wf grid numTracks t2 net2.netId ht2 p2).2
            dsimp only [mkBoundaryStubM1] at hwf1 hwf2 ⊢
            rw [hs1] at hwf1 ⊢; rw [hs2] at hwf2 ⊢
            exact coordSep_y_right_p9 hwf1 hwf2 (hM1SepY htgt)
    · rw [hrS, hqV]
      exact ⟨fun _ h1 => False.elim (hg.m1_ne_via h1.symm),
             fun h2 _ => False.elim (hg.m1_ne_m2 h2),
             fun h3 _ => False.elim (hg.m1_ne_via h3)⟩
  · rcases hq with hqT | ⟨p2, hp2, hqS | hqV⟩
    · rw [hrV, hqT]
      exact ⟨fun h1 _ => False.elim (hg.m1_ne_via h1.symm),
             fun h2 _ => False.elim (hg.m2_ne_via h2.symm),
             fun _ h3 => False.elim (hg.m2_ne_via h3)⟩
    · rw [hrV, hqS]
      exact ⟨fun h1 _ => False.elim (hg.m1_ne_via h1.symm),
             fun h2 _ => False.elim (hg.m2_ne_via h2.symm),
             fun _ h3 => False.elim (hg.m1_ne_via h3)⟩
    · rw [hrV, hqV]
      refine ⟨fun h1 _ => False.elim (hg.m1_ne_via h1.symm),
              fun h2 _ => False.elim (hg.m2_ne_via h2.symm), fun _ _ => ?_⟩
      cases Nat.lt_or_ge p1.xCol p2.xCol with
      | inl hlt => exact coordSep_x_left_p9 (hViaSepX hlt)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inr hgt =>
          exact coordSep_x_right_p9 (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hViaSepX hgt)
        | inl heq =>
          rcases hVcg p1 hp1 p2 hp2 heq.symm with ⟨_, _, htlt⟩ | ⟨_, _, htgt⟩
          · exact coordSep_y_left_p9 (hViaSepY htlt)
          · exact coordSep_y_right_p9 (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hViaSepY htgt)

private theorem emitBoundaryNetPinRects_perLayerClear (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid) (numTracks trIdx netId : Nat) :
    ∀ (ps : List BoundaryPin),
      VfgNoDup (ps.map BoundaryPin.xCol) →
      orderedLayerCoordClear grid.layerM1 grid.minSpaceM1
        (emitBoundaryNetPinRects grid numTracks trIdx netId ps) ∧
      orderedLayerCoordClear grid.layerM2 grid.minSpaceM2
        (emitBoundaryNetPinRects grid numTracks trIdx netId ps) ∧
      orderedLayerCoordClear grid.layerViaCut grid.minSpaceVia
        (emitBoundaryNetPinRects grid numTracks trIdx netId ps)
  | [], _ => ⟨True.intro, True.intro, True.intro⟩
  | p :: ps, ⟨hHead, hRest⟩ => by
    dsimp only [emitBoundaryNetPinRects]
    obtain ⟨hR1, hR2, hR3⟩ :=
      emitBoundaryNetPinRects_perLayerClear grid hg numTracks trIdx netId ps hRest
    have hM1SepX : ∀ {c1 c2 : Nat}, c1 < c2 →
        c1 * grid.colPitchX + grid.wWire + grid.minSpaceM1 ≤ c2 * grid.colPitchX := fun hc =>
      vfg_gap_of_pitch_drc hc hg.pitchX_drc
    have hViaSepX : ∀ {c1 c2 : Nat}, c1 < c2 →
        c1 * grid.colPitchX + viaCutOffset grid + grid.viaCutSize + grid.minSpaceVia ≤
          c2 * grid.colPitchX + viaCutOffset grid := fun hc =>
      vfg_via_gap_of_pitch_drc hc hg.viaSpace_x_drc
    refine ⟨⟨?_, ?_, hR1⟩, ⟨?_, ?_, hR2⟩, ⟨?_, ?_, hR3⟩⟩
    · intro r hr _ hrL
      cases hr with
      | head => exact False.elim (hg.m1_ne_via hrL.symm)
      | tail _ htl =>
        obtain ⟨p2, hp2, hk⟩ := (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx netId r).mp htl
        have hne : p.xCol ≠ p2.xCol := hHead p2.xCol (list_mem_map_of_mem BoundaryPin.xCol hp2)
        cases hk with
        | inl hS =>
          rw [hS]
          cases Nat.lt_or_ge p.xCol p2.xCol with
          | inl hlt => exact coordSep_x_left_p9 (hM1SepX hlt)
          | inr hge =>
            cases Nat.eq_or_lt_of_le hge with
            | inl heq => exact False.elim (hne heq.symm)
            | inr hgt =>
              exact coordSep_x_right_p9 (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hM1SepX hgt)
        | inr hV => rw [hV] at hrL; exact False.elim (hg.m1_ne_via hrL.symm)
    · intro _ _ hvcL _; exact False.elim (hg.m1_ne_via hvcL.symm)
    · intro _ _ hsL _; exact False.elim (hg.m1_ne_m2 hsL)
    · intro _ _ hvL _; exact False.elim (hg.m2_ne_via hvL.symm)
    · intro _ _ hsL _; exact False.elim (hg.m1_ne_via hsL)
    · intro r hr _ hrL
      obtain ⟨p2, hp2, hk⟩ := (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx netId r).mp hr
      have hne : p.xCol ≠ p2.xCol := hHead p2.xCol (list_mem_map_of_mem BoundaryPin.xCol hp2)
      cases hk with
      | inl hS => rw [hS] at hrL; exact False.elim (hg.m1_ne_via hrL)
      | inr hV =>
        rw [hV]
        cases Nat.lt_or_ge p.xCol p2.xCol with
        | inl hlt => exact coordSep_x_left_p9 (hViaSepX hlt)
        | inr hge =>
          cases Nat.eq_or_lt_of_le hge with
          | inl heq => exact False.elim (hne heq.symm)
          | inr hgt =>
            exact coordSep_x_right_p9 (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hViaSepX hgt)

private theorem emitBoundaryChannelRects_perLayerClear (grid : DrcChannelGridSpec)
    (hg : ValidDrcChannelGrid grid)
    (hPitchXM2 : grid.wWire + grid.minSpaceM2 ≤ grid.colPitchX)
    (numTracks : Nat) :
    ∀ (assigned : List (BoundaryPinNet × Nat)),
      ValidBoundaryAssignment grid numTracks assigned →
      orderedLayerCoordClear grid.layerM1 grid.minSpaceM1
        (emitBoundaryChannelRects grid numTracks assigned) ∧
      orderedLayerCoordClear grid.layerM2 grid.minSpaceM2
        (emitBoundaryChannelRects grid numTracks assigned) ∧
      orderedLayerCoordClear grid.layerViaCut grid.minSpaceVia
        (emitBoundaryChannelRects grid numTracks assigned)
  | [], _ => ⟨True.intro, True.intro, True.intro⟩
  | (net, trIdx) :: rest, ⟨hSelf, hPair, hNoDup⟩ => by
    have hRestValid : ValidBoundaryAssignment grid numTracks rest :=
      ⟨fun e he => hSelf e (List.Mem.tail _ he),
       fun e1 he1 e2 he2 => hPair e1 (List.Mem.tail _ he1) e2 (List.Mem.tail _ he2),
       hNoDup.2⟩
    obtain ⟨hRest1, hRest2, hRest3⟩ :=
      emitBoundaryChannelRects_perLayerClear grid hg hPitchXM2 numTracks rest hRestValid
    obtain ⟨hNe1, hTr1, hNodup1⟩ := hSelf (net, trIdx) (List.Mem.head _)
    obtain ⟨hPin1, hPin2, hPin3⟩ :=
      emitBoundaryNetPinRects_perLayerClear grid hg numTracks trIdx net.netId net.pins hNodup1
    have hNet1 : orderedLayerCoordClear grid.layerM1 grid.minSpaceM1
        (mkBoundaryTrunkM2 grid trIdx net ::
          emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins) :=
      ⟨fun _ _ htL _ => False.elim (hg.m1_ne_m2 htL.symm), hPin1⟩
    have hNet2 : orderedLayerCoordClear grid.layerM2 grid.minSpaceM2
        (mkBoundaryTrunkM2 grid trIdx net ::
          emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins) := by
      refine ⟨?_, hPin2⟩
      intro r hr _ hrL
      obtain ⟨_, _, hk⟩ := (mem_emitBoundaryNetPinRects_iff grid numTracks trIdx net.netId r).mp hr
      cases hk with
      | inl hS => rw [hS] at hrL; exact False.elim (hg.m1_ne_m2 hrL)
      | inr hV => rw [hV] at hrL; exact False.elim (hg.m2_ne_via hrL.symm)
    have hNet3 : orderedLayerCoordClear grid.layerViaCut grid.minSpaceVia
        (mkBoundaryTrunkM2 grid trIdx net ::
          emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins) :=
      ⟨fun _ _ htL _ => False.elim (hg.m2_ne_via htL), hPin3⟩
    have hCrossAll : ∀ x ∈ (mkBoundaryTrunkM2 grid trIdx net ::
        emitBoundaryNetPinRects grid numTracks trIdx net.netId net.pins),
        ∀ y ∈ emitBoundaryChannelRects grid numTracks rest,
          (x.layer = grid.layerM1 → y.layer = grid.layerM1 → coordSeparatedP9 grid.minSpaceM1 x y) ∧
          (x.layer = grid.layerM2 → y.layer = grid.layerM2 → coordSeparatedP9 grid.minSpaceM2 x y) ∧
          (x.layer = grid.layerViaCut → y.layer = grid.layerViaCut → coordSeparatedP9 grid.minSpaceVia x y) := by
      intro x hx y hy
      obtain ⟨e2, he2, hyk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks y).mp hy
      obtain ⟨hNe2, hTr2, _⟩ := hSelf e2 (List.Mem.tail _ he2)
      have hP := hPair (net, trIdx) (List.Mem.head _) e2 (List.Mem.tail _ he2) (hNoDup.1 e2 he2)
      have hxk : x = mkBoundaryTrunkM2 grid trIdx net ∨
          ∃ p1 ∈ net.pins, x = mkBoundaryStubM1 grid numTracks trIdx net.netId p1 ∨
            x = mkViaCutRect grid net.netId p1.xCol (trackY grid trIdx) := by
        cases hx with
        | head => exact Or.inl rfl
        | tail _ htl =>
          exact Or.inr ((mem_emitBoundaryNetPinRects_iff grid numTracks trIdx net.netId x).mp htl)
      exact boundary_per_layer_sep_pair grid hg hPitchXM2 numTracks hTr1 hTr2 hNe1 hNe2
        hP.2.1 hP.2.2 hxk hyk
    exact ⟨orderedLayerCoordClear_append hNet1 hRest1 (fun x hx y hy => (hCrossAll x hx y hy).1),
           orderedLayerCoordClear_append hNet2 hRest2 (fun x hx y hy => (hCrossAll x hx y hy).2.1),
           orderedLayerCoordClear_append hNet3 hRest3 (fun x hx y hy => (hCrossAll x hx y hy).2.2)⟩

/-- True per-mask DRC (`140 nm` `(68, 20)` M1, `140 nm` `(69, 20)` M2, `170 nm` `(68, 44)` Via)
    on lowered official PDK polygons. -/
theorem officialPerMaskDrcClear_of_validBoundary
    (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    (hPitchXM2 : grid.wWire + grid.minSpaceM2 ≤ grid.colPitchX)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat))
    (hvalid : ValidBoundaryAssignment grid numTracks assigned) :
    OfficialPerMaskDrcClear grid pdk
      ((emitBoundaryChannelRects grid numTracks assigned).map
        (lowerRectToOfficialMask grid pdk)) := by
  let rects := emitBoundaryChannelRects grid numTracks assigned
  obtain ⟨hClr1, hClr2, hClr3⟩ :=
    emitBoundaryChannelRects_perLayerClear grid hg hPitchXM2 numTracks assigned hvalid
  have hSym21 : pdk.layerM2 ≠ pdk.layerM1 ∨ pdk.dtM2 ≠ pdk.dtM1 :=
    match hpdk.m1_ne_m2_pair with
    | Or.inl h => Or.inl (fun e => h e.symm)
    | Or.inr h => Or.inr (fun e => h e.symm)
  have hSym31 : pdk.layerVia ≠ pdk.layerM1 ∨ pdk.dtVia ≠ pdk.dtM1 :=
    match hpdk.m1_ne_via_pair with
    | Or.inl h => Or.inl (fun e => h e.symm)
    | Or.inr h => Or.inr (fun e => h e.symm)
  have hSym32 : pdk.layerVia ≠ pdk.layerM2 ∨ pdk.dtVia ≠ pdk.dtM2 :=
    match hpdk.m2_ne_via_pair with
    | Or.inl h => Or.inl (fun e => h e.symm)
    | Or.inr h => Or.inr (fun e => h e.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine drcPairwiseClear_filterMask_of_ordered grid pdk pdk.layerM1 pdk.dtM1
      grid.layerM1 grid.minSpaceM1 rects ?_ hClr1
    intro r hr
    obtain ⟨hL, _, _, _⟩ := emitted_rect_layer_dt_wf grid numTracks hvalid.1 hr
    obtain ⟨_, hx0, hy0, hx1, hy1, hK⟩ := lowerRect_kind_classify grid hg pdk r hL
    refine ⟨hx0, hy0, hx1, hy1, ?_⟩
    cases hK with
    | inl h1 => rw [h1.1, h1.2.1, h1.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
    | inr h23 =>
      cases h23 with
      | inl h2 =>
        rw [h2.1, h2.2.1, h2.2.2, pair_eq_false_of_or_ne hSym21,
            vfg_nat_beq_false_of_ne (fun e => hg.m1_ne_m2 e.symm)]
      | inr h3 =>
        rw [h3.1, h3.2.1, h3.2.2, pair_eq_false_of_or_ne hSym31,
            vfg_nat_beq_false_of_ne (fun e => hg.m1_ne_via e.symm)]
  · refine drcPairwiseClear_filterMask_of_ordered grid pdk pdk.layerM2 pdk.dtM2
      grid.layerM2 grid.minSpaceM2 rects ?_ hClr2
    intro r hr
    obtain ⟨hL, _, _, _⟩ := emitted_rect_layer_dt_wf grid numTracks hvalid.1 hr
    obtain ⟨_, hx0, hy0, hx1, hy1, hK⟩ := lowerRect_kind_classify grid hg pdk r hL
    refine ⟨hx0, hy0, hx1, hy1, ?_⟩
    cases hK with
    | inl h1 =>
      rw [h1.1, h1.2.1, h1.2.2, pair_eq_false_of_or_ne hpdk.m1_ne_m2_pair,
          vfg_nat_beq_false_of_ne hg.m1_ne_m2]
    | inr h23 =>
      cases h23 with
      | inl h2 => rw [h2.1, h2.2.1, h2.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
      | inr h3 =>
        rw [h3.1, h3.2.1, h3.2.2, pair_eq_false_of_or_ne hSym32,
            vfg_nat_beq_false_of_ne (fun e => hg.m2_ne_via e.symm)]
  · refine drcPairwiseClear_filterMask_of_ordered grid pdk pdk.layerVia pdk.dtVia
      grid.layerViaCut grid.minSpaceVia rects ?_ hClr3
    intro r hr
    obtain ⟨hL, _, _, _⟩ := emitted_rect_layer_dt_wf grid numTracks hvalid.1 hr
    obtain ⟨_, hx0, hy0, hx1, hy1, hK⟩ := lowerRect_kind_classify grid hg pdk r hL
    refine ⟨hx0, hy0, hx1, hy1, ?_⟩
    cases hK with
    | inl h1 =>
      rw [h1.1, h1.2.1, h1.2.2, pair_eq_false_of_or_ne hpdk.m1_ne_via_pair,
          vfg_nat_beq_false_of_ne hg.m1_ne_via]
    | inr h23 =>
      cases h23 with
      | inl h2 =>
        rw [h2.1, h2.2.1, h2.2.2, pair_eq_false_of_or_ne hpdk.m2_ne_via_pair,
            vfg_nat_beq_false_of_ne hg.m2_ne_via]
      | inr h3 => rw [h3.1, h3.2.1, h3.2.2, vfg_nat_beq_refl, vfg_nat_beq_refl, vfg_nat_beq_refl]; rfl
  · intro lr hlr
    obtain ⟨r, hr, heq⟩ := (mem_map_iff_p9 (lowerRectToOfficialMask grid pdk)).mp hlr
    obtain ⟨hL, _, _, _⟩ := emitted_rect_layer_dt_wf grid numTracks hvalid.1 hr
    obtain ⟨_, _, _, _, _, hK⟩ := lowerRect_kind_classify grid hg pdk r hL
    rw [← heq]
    cases hK with
    | inl h1 => exact Or.inl h1.2
    | inr h23 =>
      cases h23 with
      | inl h2 => exact Or.inr (Or.inl h2.2)
      | inr h3 => exact Or.inr (Or.inr h3.2)

private theorem pinsMinCol_mem_p9 :
    ∀ {ps : List BoundaryPin}, ps ≠ [] → ∃ p ∈ ps, pinsMinCol ps = p.xCol
  | [], h => False.elim (h rfl)
  | [p], _ => ⟨p, List.Mem.head _, rfl⟩
  | a :: b :: rest, _ => by
    dsimp only [pinsMinCol]
    cases Nat.ble a.xCol (pinsMinCol (b :: rest)) with
    | true => exact ⟨a, List.Mem.head _, rfl⟩
    | false =>
      obtain ⟨p, hp, heq⟩ := pinsMinCol_mem_p9 (ps := b :: rest) (fun h => nomatch h)
      exact ⟨p, List.Mem.tail _ hp, heq⟩

private theorem pinsMaxCol_mem_p9 :
    ∀ {ps : List BoundaryPin}, ps ≠ [] → ∃ p ∈ ps, pinsMaxCol ps = p.xCol
  | [], h => False.elim (h rfl)
  | [p], _ => ⟨p, List.Mem.head _, rfl⟩
  | a :: b :: rest, _ => by
    dsimp only [pinsMaxCol]
    cases Nat.ble (pinsMaxCol (b :: rest)) a.xCol with
    | true => exact ⟨a, List.Mem.head _, rfl⟩
    | false =>
      obtain ⟨p, hp, heq⟩ := pinsMaxCol_mem_p9 (ps := b :: rest) (fun h => nomatch h)
      exact ⟨p, List.Mem.tail _ hp, heq⟩

/-- Complete synthesized official-PDK GDSII v6.0 layout & binary byte stream output. -/
structure SynthesizedOfficialSky130Gds where
  numTracks     : Nat
  assigned      : List (BoundaryPinNet × Nat)
  officialRects : List PlacedRect
  gdsStruct     : StrictGdsStructureSpec
  gdsLib        : StrictGdsLibrarySpec
  gdsBytes      : List UInt8
deriving Repr, DecidableEq

/-- Compile a track-assigned two-sided multi-pin VCG channel into official PDK `(layer, datatype)`
    polygons, a strict Calma GDSII v6.0 library (`PROPATTR 1`, 9-char hex `PROPVALUE`), and a
    raw `List UInt8` binary GDSII stream. -/
def compileVcgChannelToOfficialSky130Gdsii
    (grid : DrcChannelGridSpec) (pdk : OfficialPdkMaskMap)
    (libName cellName : List Char)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat)) : SynthesizedOfficialSky130Gds :=
  let rawRects := emitBoundaryChannelRects grid numTracks assigned
  let officialRects := rawRects.map (lowerRectToOfficialMask grid pdk)
  let gdsStruct : StrictGdsStructureSpec :=
    { name  := cellName
      rects := officialRects.map officialRectToStrictGds
      srefs := [] }
  let gdsLib : StrictGdsLibrarySpec :=
    { libName    := libName
      structures := [gdsStruct] }
  { numTracks     := numTracks
    assigned      := assigned
    officialRects := officialRects
    gdsStruct     := gdsStruct
    gdsLib        := gdsLib
    gdsBytes      := compileStrictGdsiiUInt8Stream gdsLib }

private theorem map_rect_officialRectToStrictGds :
    ∀ (rs : List PlacedRect),
      (rs.map officialRectToStrictGds).map StrictGdsRect.rect =
      rs.map (fun r => { r with netId := 0 })
  | [] => rfl
  | r :: tl => by
    dsimp only [List.map, officialRectToStrictGds]
    exact congrArg (List.cons { r with netId := 0 }) (map_rect_officialRectToStrictGds tl)

private theorem officialGdsLib_valid_of_fits
    (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    (libName cellName : List Char)
    (hLib : ValidGdsAsciiString libName) (hCell : ValidGdsAsciiString cellName)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat))
    (hvalid : ValidBoundaryAssignment grid numTracks assigned)
    (hFits : ChannelFitsGdsI32 grid numTracks (assigned.map Prod.fst)) :
    ValidStrictGdsLibrary
      (compileVcgChannelToOfficialSky130Gdsii grid pdk libName cellName numTracks assigned).gdsLib := by
  refine ⟨hLib, ?_⟩
  intro s hs
  cases hs with
  | tail _ h0 => nomatch h0
  | head =>
    refine ⟨hCell, ?_, fun _ h0 => nomatch h0⟩
    intro sr hsr
    obtain ⟨lr, hlr, hsrEq⟩ := (mem_map_iff_p9 officialRectToStrictGds).mp hsr
    obtain ⟨r, hr, hlrEq⟩ := (mem_map_iff_p9 (lowerRectToOfficialMask grid pdk)).mp hlr
    obtain ⟨hL, _, hxWf, hyWf⟩ := emitted_rect_layer_dt_wf grid numTracks hvalid.1 hr
    obtain ⟨_, hx0, hy0, hx1, hy1, hK⟩ := lowerRect_kind_classify grid hg pdk r hL
    have hMaskBounds : lr.layer < 32768 ∧ lr.datatype < 32768 := by
      rw [← hlrEq]
      cases hK with
      | inl h1 => rw [h1.2.1, h1.2.2]; exact ⟨hpdk.layerM1_i16, hpdk.dtM1_i16⟩
      | inr h23 =>
        cases h23 with
        | inl h2 => rw [h2.2.1, h2.2.2]; exact ⟨hpdk.layerM2_i16, hpdk.dtM2_i16⟩
        | inr h3 => rw [h3.2.1, h3.2.2]; exact ⟨hpdk.layerVia_i16, hpdk.dtVia_i16⟩
    obtain ⟨e, he, hk⟩ := (mem_emitBoundaryChannelRects_iff grid numTracks r).mp hr
    obtain ⟨hneE, htrE, _⟩ := hvalid.1 e he
    have heNet : e.1 ∈ assigned.map Prod.fst := list_mem_map_of_mem Prod.fst he
    have hNetFits := hFits.2.2 e.1 heNet
    have hTrkYHi : trackY grid e.2 + grid.wWire < 2147483648 := by
      have hmul : (e.2 + 1) * grid.trkPitchY ≤ (numTracks + 1) * grid.trkPitchY :=
        Nat.mul_le_mul_right grid.trkPitchY (Nat.succ_le_succ (Nat.le_of_lt htrE))
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.add_le_add_left hmul grid.yBase) grid.wWire) hFits.2.1
    have hViaXHi_le : ∀ (c : Nat),
        c * grid.colPitchX + viaCutOffset grid + grid.viaCutSize ≤ c * grid.colPitchX + grid.wWire :=
      fun c => by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left
          (Nat.le_trans (Nat.le_add_right _ grid.viaEncM1) hg.viaOff_encM1_hi) _
    have hViaYHi_le : trackY grid e.2 + viaCutOffset grid + grid.viaCutSize ≤
        trackY grid e.2 + grid.wWire := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left
        (Nat.le_trans (Nat.le_add_right _ grid.viaEncM2) hg.viaOff_encM2_hi) _
    have hCoordHi : r.xHi < 2147483648 ∧ r.yHi < 2147483648 := by
      rcases hk with ht | ⟨p, hp, hs | hv⟩
      · rw [ht]
        obtain ⟨pm, hpm, hmaxEq⟩ := pinsMaxCol_mem_p9 hneE
        dsimp only [mkBoundaryTrunkM2]
        rw [hmaxEq]
        exact ⟨hNetFits.2 pm hpm, hTrkYHi⟩
      · rw [hs]
        dsimp only [mkBoundaryStubM1]
        refine ⟨hNetFits.2 p hp, ?_⟩
        cases p.side with
        | bot => exact hTrkYHi
        | top => exact hFits.2.1
      · rw [hv]
        dsimp only [mkViaCutRect]
        exact ⟨Nat.lt_of_le_of_lt (hViaXHi_le p.xCol) (hNetFits.2 p hp),
               Nat.lt_of_le_of_lt hViaYHi_le hTrkYHi⟩
    have hxLoLt : lr.xLo < 2147483648 := by
      rw [← hlrEq, hx0]; exact Nat.lt_of_le_of_lt hxWf hCoordHi.1
    have hyLoLt : lr.yLo < 2147483648 := by
      rw [← hlrEq, hy0]; exact Nat.lt_of_le_of_lt hyWf hCoordHi.2
    have hxHiLt : lr.xHi < 2147483648 := by rw [← hlrEq, hx1]; exact hCoordHi.1
    have hyHiLt : lr.yHi < 2147483648 := by rw [← hlrEq, hy1]; exact hCoordHi.2
    rw [← hsrEq]
    exact ⟨hMaskBounds.1, hMaskBounds.2, hxLoLt, hyLoLt, hxHiLt, hyHiLt,
           (by decide : 1 < 32768), encodeNetPropHex32_validAscii lr.netId⟩

/-- **Theorem 9A (`compileVcgChannelToOfficialSky130Gdsii_end_to_end_verified`)**:
    End-to-end verified compilation from a two-sided shared-column multi-pin VCG channel assignment
    to official SkyWater SKY130 `(layer, datatype)` masks (`(68, 20)`, `(68, 44)`, `(69, 20)`)
    and a raw `List UInt8` Calma GDSII v6.0 binary stream:
    1. True per-mask DRC (`140 nm` M1, `140 nm` M2, `170 nm` Via),
    2. 4-sided `55 nm` via enclosure on official masks,
    3. 100% boundary terminal pin coverage on official `(layerM1, dtM1)`,
    4. Tag-blind `(layer, datatype)` geometric LVS isomorphism on emitted polygons AND on
       decoded `.netId = 0` GDSII polygons matching injective 9-char ASCII `PROPVALUE` records,
    5. Even byte length and unconditional `parseStrictGdsiiUInt8Stream` binary round-trip. -/
theorem compileVcgChannelToOfficialSky130Gdsii_end_to_end_verified
    (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    (libName cellName : List Char)
    (hLib : ValidGdsAsciiString libName) (hCell : ValidGdsAsciiString cellName)
    (numTracks : Nat) (assigned : List (BoundaryPinNet × Nat))
    (hvalid : ValidBoundaryAssignment grid numTracks assigned)
    (hFits : ChannelFitsGdsI32 grid numTracks (assigned.map Prod.fst)) :
    let out := compileVcgChannelToOfficialSky130Gdsii grid pdk libName cellName numTracks assigned
    OfficialPerMaskDrcClear grid pdk out.officialRects ∧
    (∀ e ∈ out.assigned, ∀ p ∈ e.1.pins,
      ∃ vc m1 m2 : PlacedRect,
        vc ∈ out.officialRects ∧ m1 ∈ out.officialRects ∧ m2 ∈ out.officialRects ∧
        vc.layer = pdk.layerVia ∧ vc.datatype = pdk.dtVia ∧
        m1.layer = pdk.layerM1 ∧ m1.datatype = pdk.dtM1 ∧
        m2.layer = pdk.layerM2 ∧ m2.datatype = pdk.dtM2 ∧
        rectEnclosedBy vc m1 grid.viaEncM1 ∧ rectEnclosedBy vc m2 grid.viaEncM2) ∧
    (∀ e ∈ out.assigned, ∀ p ∈ e.1.pins,
      ∃ r ∈ out.officialRects,
        r.layer = pdk.layerM1 ∧ r.datatype = pdk.dtM1 ∧ r.netId = e.1.netId ∧
        pointInRect r (p.xCol * grid.colPitchX) (boundaryY grid out.numTracks p.side) = true) ∧
    (∀ a b : PlacedRect, a ∈ out.officialRects → b ∈ out.officialRects →
      (geomOfficialMaskReachableBlind pdk out.officialRects a b = true ↔ a.netId = b.netId)) ∧
    (∀ sr1 ∈ out.gdsStruct.rects, ∀ sr2 ∈ out.gdsStruct.rects,
      sr1.rect.netId = 0 ∧ sr2.rect.netId = 0 ∧
      (geomOfficialMaskReachableBlind pdk (out.gdsStruct.rects.map StrictGdsRect.rect)
        sr1.rect sr2.rect = true ↔ sr1.propVal = sr2.propVal)) ∧
    out.gdsBytes.length % 2 = 0 ∧
    parseStrictGdsiiUInt8Stream out.gdsBytes = some out.gdsLib := by
  let out := compileVcgChannelToOfficialSky130Gdsii grid pdk libName cellName numTracks assigned
  let rawRects := emitBoundaryChannelRects grid numTracks assigned
  let lower := lowerRectToOfficialMask grid pdk
  obtain ⟨_, hEncRaw, hPinRaw, hNoPhantom, hLvsRaw⟩ :=
    boundary_channel_drc_enclosure_and_blind_lvs grid hg numTracks assigned hvalid
  have hDrcOfficial : OfficialPerMaskDrcClear grid pdk out.officialRects :=
    officialPerMaskDrcClear_of_validBoundary grid hg pdk hpdk hFits.1 numTracks assigned hvalid
  have hEncOfficial : ∀ e ∈ out.assigned, ∀ p ∈ e.1.pins,
      ∃ vc m1 m2 : PlacedRect,
        vc ∈ out.officialRects ∧ m1 ∈ out.officialRects ∧ m2 ∈ out.officialRects ∧
        vc.layer = pdk.layerVia ∧ vc.datatype = pdk.dtVia ∧
        m1.layer = pdk.layerM1 ∧ m1.datatype = pdk.dtM1 ∧
        m2.layer = pdk.layerM2 ∧ m2.datatype = pdk.dtM2 ∧
        rectEnclosedBy vc m1 grid.viaEncM1 ∧ rectEnclosedBy vc m2 grid.viaEncM2 := by
    intro e he p hp
    let rVc := mkViaCutRect grid e.1.netId p.xCol (trackY grid e.2)
    let rM1 := mkBoundaryStubM1 grid numTracks e.2 e.1.netId p
    let rM2 := mkBoundaryTrunkM2 grid e.2 e.1
    have hrVc : rVc ∈ rawRects :=
      (mem_emitBoundaryChannelRects_iff grid numTracks rVc).mpr ⟨e, he, Or.inr ⟨p, hp, Or.inr rfl⟩⟩
    have hrM1 : rM1 ∈ rawRects :=
      (mem_emitBoundaryChannelRects_iff grid numTracks rM1).mpr ⟨e, he, Or.inr ⟨p, hp, Or.inl rfl⟩⟩
    have hrM2 : rM2 ∈ rawRects :=
      (mem_emitBoundaryChannelRects_iff grid numTracks rM2).mpr ⟨e, he, Or.inl rfl⟩
    obtain ⟨hE1, hE2⟩ := hEncRaw e he p hp
    obtain ⟨_, vcX0, vcY0, vcX1, vcY1, vcK⟩ :=
      lowerRect_kind_classify grid hg pdk rVc (Or.inr (Or.inr rfl))
    obtain ⟨_, m1X0, m1Y0, m1X1, m1Y1, m1K⟩ :=
      lowerRect_kind_classify grid hg pdk rM1 (Or.inl rfl)
    obtain ⟨_, m2X0, m2Y0, m2X1, m2Y1, m2K⟩ :=
      lowerRect_kind_classify grid hg pdk rM2 (Or.inr (Or.inl rfl))
    have hVcMask : (lower rVc).layer = pdk.layerVia ∧ (lower rVc).datatype = pdk.dtVia := by
      rcases vcK with h1 | h2 | h3
      · exact False.elim (hg.m1_ne_via h1.1.symm)
      · exact False.elim (hg.m2_ne_via h2.1.symm)
      · exact h3.2
    have hM1Mask : (lower rM1).layer = pdk.layerM1 ∧ (lower rM1).datatype = pdk.dtM1 := by
      rcases m1K with h1 | h2 | h3
      · exact h1.2
      · exact False.elim (hg.m1_ne_m2 h2.1)
      · exact False.elim (hg.m1_ne_via h3.1)
    have hM2Mask : (lower rM2).layer = pdk.layerM2 ∧ (lower rM2).datatype = pdk.dtM2 := by
      rcases m2K with h1 | h2 | h3
      · exact False.elim (hg.m1_ne_m2 h1.1.symm)
      · exact h2.2
      · exact False.elim (hg.m2_ne_via h3.1)
    refine ⟨lower rVc, lower rM1, lower rM2,
            list_mem_map_of_mem lower hrVc,
            list_mem_map_of_mem lower hrM1,
            list_mem_map_of_mem lower hrM2,
            hVcMask.1, hVcMask.2, hM1Mask.1, hM1Mask.2, hM2Mask.1, hM2Mask.2, ?_, ?_⟩
    · unfold rectEnclosedBy at hE1 ⊢
      rw [vcX0, vcY0, vcX1, vcY1, m1X0, m1Y0, m1X1, m1Y1]; exact hE1
    · unfold rectEnclosedBy at hE2 ⊢
      rw [vcX0, vcY0, vcX1, vcY1, m2X0, m2Y0, m2X1, m2Y1]; exact hE2
  have hPinOfficial : ∀ e ∈ out.assigned, ∀ p ∈ e.1.pins,
      ∃ r ∈ out.officialRects,
        r.layer = pdk.layerM1 ∧ r.datatype = pdk.dtM1 ∧ r.netId = e.1.netId ∧
        pointInRect r (p.xCol * grid.colPitchX) (boundaryY grid out.numTracks p.side) = true := by
    intro e he p hp
    obtain ⟨r, hr, hrL, hrId, hPt⟩ := hPinRaw e he p hp
    obtain ⟨hN, hx0, hy0, hx1, hy1, hK⟩ :=
      lowerRect_kind_classify grid hg pdk r (Or.inl hrL)
    have hM1 : (lower r).layer = pdk.layerM1 ∧ (lower r).datatype = pdk.dtM1 := by
      rcases hK with h1 | h2 | h3
      · exact h1.2
      · exact False.elim (hg.m1_ne_m2 (hrL.symm.trans h2.1))
      · exact False.elim (hg.m1_ne_via (hrL.symm.trans h3.1))
    refine ⟨lower r, list_mem_map_of_mem lower hr, hM1.1, hM1.2, hN.trans hrId, ?_⟩
    unfold pointInRect at hPt ⊢
    rw [hx0, hy0, hx1, hy1]; exact hPt
  have hLvsOfficial : ∀ a b : PlacedRect, a ∈ out.officialRects → b ∈ out.officialRects →
      (geomOfficialMaskReachableBlind pdk out.officialRects a b = true ↔ a.netId = b.netId) := by
    intro la lb hla hlb
    obtain ⟨a, ha, haEq⟩ := (mem_map_iff_p9 lower).mp hla
    obtain ⟨b, hb, hbEq⟩ := (mem_map_iff_p9 lower).mp hlb
    obtain ⟨haN, _, _, _, _, _⟩ :=
      lowerRect_kind_classify grid hg pdk a (emitted_rect_layer_dt_wf grid numTracks hvalid.1 ha).1
    obtain ⟨hbN, _, _, _, _, _⟩ :=
      lowerRect_kind_classify grid hg pdk b (emitted_rect_layer_dt_wf grid numTracks hvalid.1 hb).1
    rw [← haEq, ← hbEq, haN, hbN]
    change (geomOfficialMaskReachableBlind pdk (rawRects.map lower) (lower a) (lower b) = true ↔
      a.netId = b.netId)
    rw [geomOfficialMaskReachableBlind_lower_commutes grid hg pdk hpdk numTracks assigned hvalid ha hb]
    exact hLvsRaw a b ha hb
  have hNetBound : ∀ lr ∈ out.officialRects, lr.netId < 4294967296 := by
    intro lr hlr
    obtain ⟨r, hr, hlrEq⟩ := (mem_map_iff_p9 lower).mp hlr
    obtain ⟨haN, _, _, _, _, _⟩ :=
      lowerRect_kind_classify grid hg pdk r (emitted_rect_layer_dt_wf grid numTracks hvalid.1 hr).1
    obtain ⟨e, he, hrId⟩ := hNoPhantom r hr
    rw [← hlrEq, haN, hrId]
    exact (hFits.2.2 e.1 (list_mem_map_of_mem Prod.fst he)).1
  have hLvsDecoded : ∀ sr1 ∈ out.gdsStruct.rects, ∀ sr2 ∈ out.gdsStruct.rects,
      sr1.rect.netId = 0 ∧ sr2.rect.netId = 0 ∧
      (geomOfficialMaskReachableBlind pdk (out.gdsStruct.rects.map StrictGdsRect.rect)
        sr1.rect sr2.rect = true ↔ sr1.propVal = sr2.propVal) := by
    intro sr1 hsr1 sr2 hsr2
    obtain ⟨lr1, hlr1, hEq1⟩ := (mem_map_iff_p9 officialRectToStrictGds).mp hsr1
    obtain ⟨lr2, hlr2, hEq2⟩ := (mem_map_iff_p9 officialRectToStrictGds).mp hsr2
    rw [← hEq1, ← hEq2]
    refine ⟨rfl, rfl, ?_⟩
    change (geomOfficialMaskReachableBlind pdk
      ((out.officialRects.map officialRectToStrictGds).map StrictGdsRect.rect)
      { lr1 with netId := 0 } { lr2 with netId := 0 } = true ↔
      encodeNetPropHex32 lr1.netId = encodeNetPropHex32 lr2.netId)
    rw [map_rect_officialRectToStrictGds, geomOfficialMaskReachableBlind_eraseNetId]
    exact Iff.trans (hLvsOfficial lr1 lr2 hlr1 hlr2)
      (encodeNetPropHex32_inj (hNetBound lr1 hlr1) (hNetBound lr2 hlr2)).symm
  have hEvenBytes : out.gdsBytes.length % 2 = 0 := by
    change ((compileStrictGdsiiBytes out.gdsLib).map byteToUInt8).length % 2 = 0
    rw [vfgListLengthMap byteToUInt8]
    exact compileStrictGdsiiBytes_even_length out.gdsLib
  have hLibValid : ValidStrictGdsLibrary out.gdsLib :=
    officialGdsLib_valid_of_fits grid hg pdk hpdk libName cellName hLib hCell
      numTracks assigned hvalid hFits
  have hZeroNet : ∀ s ∈ out.gdsLib.structures, ∀ r ∈ s.rects, r.rect.netId = 0 := by
    intro s hs sr hsr
    cases hs with
    | tail _ h0 => nomatch h0
    | head =>
      obtain ⟨_, _, hEq⟩ := (mem_map_iff_p9 officialRectToStrictGds).mp hsr
      rw [← hEq]; rfl
  exact ⟨hDrcOfficial, hEncOfficial, hPinOfficial, hLvsOfficial, hLvsDecoded, hEvenBytes,
         strict_gdsii_uint8_stream_roundtrip out.gdsLib hLibValid hZeroNet⟩

/-! ### Part 9B: End-to-End Unrouted Multi-Pin Netlist → Clique-Optimal Left-Edge Router → Official SKY130 GDSII -/

/-- Project an unrouted multi-pin `BoundaryPinNet` onto its horizontal `[pinsMinCol, pinsMaxCol]` span. -/
def boundaryNetToInterval (net : BoundaryPinNet) : TaggedInterval where
  netId := net.netId
  xLo   := pinsMinCol net.pins
  xHi   := pinsMaxCol net.pins

/-- Locate the 0-indexed track where `assignTaggedLeftEdgeTracks` placed interval `iv`. -/
def findTrackIndexOfInterval (iv : TaggedInterval) :
    Nat → List (List TaggedInterval) → Nat
  | _, [] => 0
  | idx, tr :: rest =>
    if tr.any (fun x => decide (x = iv)) then idx
    else findTrackIndexOfInterval iv (idx + 1) rest

/-- Well-formedness of an unrouted multi-pin boundary netlist: non-empty pins per net, distinct
    pin columns across nets, and distinct `netId`s. -/
def ValidUnroutedMultiPinNetlist (nets : List BoundaryPinNet) : Prop :=
  (∀ net ∈ nets, net.pins ≠ [] ∧ VfgNoDup (net.pins.map BoundaryPin.xCol)) ∧
  (∀ n1 ∈ nets, ∀ n2 ∈ nets, n1 ≠ n2 →
    n1.netId ≠ n2.netId ∧
    (∀ p1 ∈ n1.pins, ∀ p2 ∈ n2.pins, p1.xCol ≠ p2.xCol)) ∧
  VfgNoDup nets

/-- Compile an **unrouted** multi-pin boundary netlist end-to-end via clique-optimal
    `assignTaggedLeftEdgeTracks` track allocation, official SkyWater SKY130 `(layer, datatype)`
    mask lowering, and strict Calma GDSII v6.0 `List UInt8` binary serialization. -/
def compileUnroutedMultiPinToOfficialSky130Gdsii
    (grid : DrcChannelGridSpec) (pdk : OfficialPdkMaskMap)
    (libName cellName : List Char)
    (nets : List BoundaryPinNet) : SynthesizedOfficialSky130Gds :=
  let ivs := nets.map boundaryNetToInterval
  let tracks := assignTaggedLeftEdgeTracks grid.dMinCols ivs
  let assigned := nets.map (fun net =>
    (net, findTrackIndexOfInterval (boundaryNetToInterval net) 0 tracks))
  compileVcgChannelToOfficialSky130Gdsii grid pdk libName cellName tracks.length assigned

private def nthTrackOpt : Nat → List (List TaggedInterval) → Option (List TaggedInterval)
  | _, [] => none
  | 0, tr :: _ => some tr
  | k + 1, _ :: rest => nthTrackOpt k rest

private theorem findTrackIndex_spec (iv : TaggedInterval) :
    ∀ (tracks : List (List TaggedInterval)) (base : Nat),
      (∃ tr ∈ tracks, iv ∈ tr) →
      base ≤ findTrackIndexOfInterval iv base tracks ∧
      findTrackIndexOfInterval iv base tracks < base + tracks.length ∧
      ∃ tr ∈ tracks,
        nthTrackOpt (findTrackIndexOfInterval iv base tracks - base) tracks = some tr ∧ iv ∈ tr
  | [], _, ⟨_, h, _⟩ => nomatch h
  | tr :: rest, base, hex => by
    dsimp only [findTrackIndexOfInterval, List.length]
    cases hAny : tr.any (fun x => decide (x = iv)) with
    | true =>
      rw [if_pos rfl]
      obtain ⟨x, hxIn, hxEqB⟩ := vfg_mem_of_list_any hAny
      have hxEq : x = iv := of_decide_eq_true hxEqB
      have hpos : base < base + (rest.length + 1) :=
        Nat.lt_add_of_pos_right (Nat.succ_pos rest.length)
      have hsub0 : base - base = 0 := _root_.AxiomaticCircuits.shared_942_nat_sub_self_zero base
      refine ⟨Nat.le_refl base, hpos, tr, List.Mem.head _, ?_, hxEq ▸ hxIn⟩
      rw [hsub0]; rfl
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hInRest : ∃ tr' ∈ rest, iv ∈ tr' := by
        obtain ⟨tr', htr', hiv'⟩ := hex
        cases htr' with
        | head =>
          have hTrue : tr.any (fun x => decide (x = iv)) = true :=
            list_any_true_of_mem _ hiv' (decide_eq_true rfl)
          rw [hTrue] at hAny; cases hAny
        | tail _ htl => exact ⟨tr', htl, hiv'⟩
      obtain ⟨hLe, hLt, tr', htr', hNth, hiv'⟩ := findTrackIndex_spec iv rest (base + 1) hInRest
      let idx := findTrackIndexOfInterval iv (base + 1) rest
      have hBaseLe : base ≤ idx := Nat.le_trans (Nat.le_succ base) hLe
      have hBaseLt : idx < base + (rest.length + 1) := by
        rw [Nat.add_assoc base 1 rest.length, Nat.add_comm 1 rest.length] at hLt
        exact hLt
      have hSubSucc : idx - base = (idx - (base + 1)) + 1 := by
        have hEq : (idx - (base + 1)) + (base + 1) = idx := vfgNatSubAddCancel hLe
        have hEq2 : ((idx - (base + 1)) + 1) + base = idx := by
          rw [Nat.add_assoc, Nat.add_comm 1 base]; exact hEq
        have hSub : (((idx - (base + 1)) + 1) + base) - base = idx - base :=
          congrArg (fun z => z - base) hEq2
        rw [_root_.AxiomaticCircuits.nat_add_sub_cancel ((idx - (base + 1)) + 1) base] at hSub
        exact hSub.symm
      refine ⟨hBaseLe, hBaseLt, tr', List.Mem.tail _ htr', ?_, hiv'⟩
      change nthTrackOpt (idx - base) (tr :: rest) = some tr'
      rw [hSubSucc]; exact hNth

private theorem rtl_trackPairwiseDisjoint_of_mem_ne (dMin : Nat) :
    ∀ {ps : List (Nat × Nat)} {a b : Nat × Nat},
      rtl_trackPairwiseDisjoint dMin ps → a ∈ ps → b ∈ ps → a ≠ b →
      rtl_intervalDisjoint dMin a b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: tl, _, _, ⟨hHd, hTl⟩, ha, hb, hne => by
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne rfl)
      | tail _ hbtl => exact hHd _ hbtl
    | tail _ hatl =>
      cases hb with
      | head =>
        cases hHd _ hatl with
        | inl h1 => exact Or.inr h1
        | inr h2 => exact Or.inl h2
      | tail _ hbtl => exact rtl_trackPairwiseDisjoint_of_mem_ne dMin hTl hatl hbtl hne

private theorem insertTaggedIntoTracks_len_le (dMin : Nat) (iv : TaggedInterval) :
    ∀ (tracks : List (List TaggedInterval)),
      (insertTaggedIntoTracks dMin iv tracks).length ≤ tracks.length + 1
  | [] => Nat.le_refl 1
  | tr :: rest => by
    dsimp only [insertTaggedIntoTracks]
    cases taggedFitsTrack dMin iv tr with
    | true =>
      rw [if_pos rfl]
      exact Nat.le_succ _
    | false =>
      rw [if_neg Bool.false_ne_true]
      dsimp only [List.length]
      exact Nat.succ_le_succ (insertTaggedIntoTracks_len_le dMin iv rest)

private theorem assignTaggedSortedTracksAcc_len_le (dMin : Nat) :
    ∀ (xs : List TaggedInterval) (acc : List (List TaggedInterval)),
      (assignTaggedSortedTracksAcc dMin acc xs).length ≤ acc.length + xs.length
  | [], acc => by dsimp only [assignTaggedSortedTracksAcc, List.length]; rw [Nat.add_zero]; exact Nat.le_refl _
  | iv :: rest, acc => by
    dsimp only [assignTaggedSortedTracksAcc, List.length]
    have ih := assignTaggedSortedTracksAcc_len_le dMin rest (insertTaggedIntoTracks dMin iv acc)
    have hins := insertTaggedIntoTracks_len_le dMin iv acc
    have hstep : (insertTaggedIntoTracks dMin iv acc).length + rest.length ≤
        acc.length + (rest.length + 1) := by
      rw [Nat.add_comm rest.length 1, ← Nat.add_assoc acc.length 1 rest.length]
      exact Nat.add_le_add_right hins rest.length
    exact Nat.le_trans ih hstep

private theorem insertTaggedSortedByLeft_len (iv : TaggedInterval) :
    ∀ (xs : List TaggedInterval), (insertTaggedSortedByLeft iv xs).length = xs.length + 1
  | [] => rfl
  | x :: xs => by
    dsimp only [insertTaggedSortedByLeft]
    by_cases h : iv.xLo ≤ x.xLo
    · rw [if_pos h]; rfl
    · rw [if_neg h]; dsimp only [List.length]; exact congrArg Nat.succ (insertTaggedSortedByLeft_len iv xs)

private theorem sortTaggedByLeft_len :
    ∀ (ivs : List TaggedInterval), (sortTaggedByLeft ivs).length = ivs.length
  | [] => rfl
  | iv :: rest => by
    dsimp only [sortTaggedByLeft, List.length]
    rw [insertTaggedSortedByLeft_len, sortTaggedByLeft_len rest]

private theorem assignTaggedLeftEdgeTracks_len_le (dMin : Nat) (ivs : List TaggedInterval) :
    (assignTaggedLeftEdgeTracks dMin ivs).length ≤ ivs.length := by
  unfold assignTaggedLeftEdgeTracks
  have h := assignTaggedSortedTracksAcc_len_le dMin (sortTaggedByLeft ivs) []
  dsimp only [List.length] at h
  rw [Nat.zero_add, sortTaggedByLeft_len] at h
  exact h

private theorem map_fst_pair_self {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map (fun x => (x, f x))).map Prod.fst = xs
  | [] => rfl
  | x :: tl => congrArg (List.cons x) (map_fst_pair_self f tl)

private theorem nodup_map_pair_self {α β : Type} (f : α → β) :
    ∀ {xs : List α}, VfgNoDup xs → VfgNoDup (xs.map (fun x => (x, f x)))
  | [], _ => True.intro
  | x :: tl, ⟨hHd, hTl⟩ => by
    refine ⟨?_, nodup_map_pair_self f hTl⟩
    intro e he hEq
    obtain ⟨y, hy, hyEq⟩ := (mem_map_iff_p9 (fun z => (z, f z))).mp he
    exact hHd y hy (congrArg Prod.fst (hEq.trans hyEq.symm))

/-- **Theorem 9B (`compileUnroutedMultiPinToOfficialSky130Gdsii_end_to_end_verified`)**:
    Single unified end-to-end verified silicon compiler theorem from an **unrouted** multi-pin
    netlist (`List BoundaryPinNet`) through clique-optimal Left-Edge track routing, official
    SkyWater SKY130 `(68, 20)` / `(68, 44)` / `(69, 20)` polygon synthesis, and byte-exact
    Calma GDSII v6.0 `List UInt8` binary serialization:
    1. Complete netlist preservation (`out.assigned.map Prod.fst = nets`, `out.numTracks ≤ nets.length`),
    2. Hashimoto–Stevens critical-column clique-density optimality (`out.numTracks = density(xStar)`),
    3. True per-mask positive-spacing SKY130 DRC (`140 nm` M1, `140 nm` M2, `170 nm` Via),
    4. 4-sided `55 nm` via enclosure on official masks,
    5. 100% boundary terminal pin coverage on official `(layerM1, dtM1)`,
    6. Tag-blind `(layer, datatype)` geometric LVS isomorphism on emitted polygons AND on
       decoded `.netId = 0` GDSII polygons matching injective 9-char ASCII `PROPVALUE` records,
    7. Even byte length and unconditional `parseStrictGdsiiUInt8Stream` binary round-trip. -/
theorem compileUnroutedMultiPinToOfficialSky130Gdsii_end_to_end_verified
    (grid : DrcChannelGridSpec) (hg : ValidDrcChannelGrid grid)
    (pdk : OfficialPdkMaskMap) (hpdk : ValidOfficialPdkMaskMap pdk)
    (libName cellName : List Char)
    (hLib : ValidGdsAsciiString libName) (hCell : ValidGdsAsciiString cellName)
    (nets : List BoundaryPinNet)
    (hNets : ValidUnroutedMultiPinNetlist nets)
    (hFits : ChannelFitsGdsI32 grid nets.length nets) :
    let out := compileUnroutedMultiPinToOfficialSky130Gdsii grid pdk libName cellName nets
    let pairs := (nets.map boundaryNetToInterval).map TaggedInterval.toPair
    (out.assigned.map Prod.fst = nets ∧ out.numTracks ≤ nets.length) ∧
    ((∀ x : Nat, rtl_columnDensityAt grid.dMinCols x pairs ≤ out.numTracks) ∧
     (∃ xStar : Nat, out.numTracks = rtl_columnDensityAt grid.dMinCols xStar pairs)) ∧
    OfficialPerMaskDrcClear grid pdk out.officialRects ∧
    (∀ e ∈ out.assigned, ∀ p ∈ e.1.pins,
      ∃ vc m1 m2 : PlacedRect,
        vc ∈ out.officialRects ∧ m1 ∈ out.officialRects ∧ m2 ∈ out.officialRects ∧
        vc.layer = pdk.layerVia ∧ vc.datatype = pdk.dtVia ∧
        m1.layer = pdk.layerM1 ∧ m1.datatype = pdk.dtM1 ∧
        m2.layer = pdk.layerM2 ∧ m2.datatype = pdk.dtM2 ∧
        rectEnclosedBy vc m1 grid.viaEncM1 ∧ rectEnclosedBy vc m2 grid.viaEncM2) ∧
    (∀ e ∈ out.assigned, ∀ p ∈ e.1.pins,
      ∃ r ∈ out.officialRects,
        r.layer = pdk.layerM1 ∧ r.datatype = pdk.dtM1 ∧ r.netId = e.1.netId ∧
        pointInRect r (p.xCol * grid.colPitchX) (boundaryY grid out.numTracks p.side) = true) ∧
    (∀ a b : PlacedRect, a ∈ out.officialRects → b ∈ out.officialRects →
      (geomOfficialMaskReachableBlind pdk out.officialRects a b = true ↔ a.netId = b.netId)) ∧
    (∀ sr1 ∈ out.gdsStruct.rects, ∀ sr2 ∈ out.gdsStruct.rects,
      sr1.rect.netId = 0 ∧ sr2.rect.netId = 0 ∧
      (geomOfficialMaskReachableBlind pdk (out.gdsStruct.rects.map StrictGdsRect.rect)
        sr1.rect sr2.rect = true ↔ sr1.propVal = sr2.propVal)) ∧
    out.gdsBytes.length % 2 = 0 ∧
    parseStrictGdsiiUInt8Stream out.gdsBytes = some out.gdsLib := by
  let ivs := nets.map boundaryNetToInterval
  let tracks := assignTaggedLeftEdgeTracks grid.dMinCols ivs
  let fIdx : BoundaryPinNet → Nat := fun net =>
    findTrackIndexOfInterval (boundaryNetToInterval net) 0 tracks
  let assigned := nets.map (fun net => (net, fIdx net))
  have hwfIvs : ∀ iv ∈ ivs, iv.xLo ≤ iv.xHi := by
    intro iv hiv
    obtain ⟨net, hnet, hEq⟩ := (mem_map_iff_p9 boundaryNetToInterval).mp hiv
    rw [← hEq]
    dsimp only [boundaryNetToInterval]
    obtain ⟨p, hp, _⟩ := pinsMinCol_mem_p9 (hNets.1 net hnet).1
    exact Nat.le_trans (pinsMinCol_le_mem hp) (mem_le_pinsMaxCol hp)
  obtain ⟨hTrDisj, hTrMem, hDensLb, hDensOpt⟩ :=
    assignTaggedLeftEdgeTracks_sound_and_optimal grid.dMinCols hg.dMin_pos ivs hwfIvs
  have hLenLe : tracks.length ≤ nets.length := by
    have h1 := assignTaggedLeftEdgeTracks_len_le grid.dMinCols ivs
    rw [vfgListLengthMap boundaryNetToInterval nets] at h1
    exact h1
  have hMapFst : assigned.map Prod.fst = nets := map_fst_pair_self fIdx nets
  have hValidAssign : ValidBoundaryAssignment grid tracks.length assigned := by
    refine ⟨?_, ?_, nodup_map_pair_self fIdx hNets.2.2⟩
    · intro e he
      obtain ⟨net, hnet, heEq⟩ := (mem_map_iff_p9 (fun n => (n, fIdx n))).mp he
      rw [← heEq]
      have hIvMem : boundaryNetToInterval net ∈ ivs :=
        list_mem_map_of_mem boundaryNetToInterval hnet
      obtain ⟨_, hLt, _⟩ := findTrackIndex_spec (boundaryNetToInterval net) tracks 0
        ((hTrMem _).mpr hIvMem)
      rw [Nat.zero_add] at hLt
      exact ⟨(hNets.1 net hnet).1, hLt, (hNets.1 net hnet).2⟩
    · intro e1 he1 e2 he2 hne
      obtain ⟨n1, hn1, he1Eq⟩ := (mem_map_iff_p9 (fun n => (n, fIdx n))).mp he1
      obtain ⟨n2, hn2, he2Eq⟩ := (mem_map_iff_p9 (fun n => (n, fIdx n))).mp he2
      have hnNe : n1 ≠ n2 := fun hEq => hne (he1Eq.symm.trans ((congrArg (fun n => (n, fIdx n)) hEq).trans he2Eq))
      obtain ⟨hIdNe, hColNe⟩ := hNets.2.1 n1 hn1 n2 hn2 hnNe
      rw [← he1Eq, ← he2Eq]
      refine ⟨hIdNe, ?_, fun p1 hp1 p2 hp2 hx => False.elim (hColNe p1 hp1 p2 hp2 hx)⟩
      intro hSameIdx
      obtain ⟨_, _, tr1, htr1, hNth1, hiv1⟩ :=
        findTrackIndex_spec (boundaryNetToInterval n1) tracks 0
          ((hTrMem _).mpr (list_mem_map_of_mem boundaryNetToInterval hn1))
      obtain ⟨_, _, tr2, _, hNth2, hiv2⟩ :=
        findTrackIndex_spec (boundaryNetToInterval n2) tracks 0
          ((hTrMem _).mpr (list_mem_map_of_mem boundaryNetToInterval hn2))
      change nthTrackOpt (fIdx n1 - 0) tracks = some tr1 at hNth1
      change nthTrackOpt (fIdx n2 - 0) tracks = some tr2 at hNth2
      have hSameF : fIdx n1 = fIdx n2 := hSameIdx
      rw [Nat.sub_zero] at hNth1 hNth2
      rw [hSameF, hNth2] at hNth1
      injection hNth1 with hTrEq
      subst hTrEq
      obtain ⟨p1, hp1, hmin1⟩ := pinsMinCol_mem_p9 (hNets.1 n1 hn1).1
      obtain ⟨p2, hp2, hmin2⟩ := pinsMinCol_mem_p9 (hNets.1 n2 hn2).1
      have hPairNe : (boundaryNetToInterval n1).toPair ≠ (boundaryNetToInterval n2).toPair := by
        intro hPEq
        have hFst : pinsMinCol n1.pins = pinsMinCol n2.pins := congrArg Prod.fst hPEq
        exact hColNe p1 hp1 p2 hp2 (hmin1.symm.trans (hFst.trans hmin2))
      exact rtl_trackPairwiseDisjoint_of_mem_ne grid.dMinCols (hTrDisj _ htr1)
        (list_mem_map_of_mem TaggedInterval.toPair hiv1)
        (list_mem_map_of_mem TaggedInterval.toPair hiv2) hPairNe
  have hFitsOut : ChannelFitsGdsI32 grid tracks.length (assigned.map Prod.fst) := by
    rw [hMapFst]
    refine ⟨hFits.1, ?_, hFits.2.2⟩
    have hmul : (tracks.length + 1) * grid.trkPitchY ≤ (nets.length + 1) * grid.trkPitchY :=
      Nat.mul_le_mul_right grid.trkPitchY (Nat.succ_le_succ hLenLe)
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_left hmul grid.yBase) grid.wWire) hFits.2.1
  have hMain := compileVcgChannelToOfficialSky130Gdsii_end_to_end_verified
    grid hg pdk hpdk libName cellName hLib hCell tracks.length assigned hValidAssign hFitsOut
  exact ⟨⟨hMapFst, hLenLe⟩, ⟨hDensLb, hDensOpt⟩, hMain⟩

/-! ### Part 9C: Computable Netlist Reflection & Concrete End-to-End SKY130 Tapeout Witnesses -/

private def vfgNotElemNatB (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => !(x == y) && vfgNotElemNatB x ys

private def vfgNoDupNatB : List Nat → Bool
  | [] => true
  | x :: xs => vfgNotElemNatB x xs && vfgNoDupNatB xs

private def allPinCols : List BoundaryPinNet → List Nat
  | [] => []
  | net :: rest => net.pins.map BoundaryPin.xCol ++ allPinCols rest

/-- Computable boolean validator for `ValidUnroutedMultiPinNetlist`. -/
def checkUnroutedMultiPinNetlistB (nets : List BoundaryPinNet) : Bool :=
  nets.all (fun n => match n.pins with | [] => false | _ :: _ => true) &&
  vfgNoDupNatB (nets.map BoundaryPinNet.netId) &&
  vfgNoDupNatB (allPinCols nets)

/-- Computable boolean validator for `ChannelFitsGdsI32`. -/
def checkChannelFitsGdsI32B (grid : DrcChannelGridSpec) (numTracks : Nat)
    (nets : List BoundaryPinNet) : Bool :=
  Nat.ble (grid.wWire + grid.minSpaceM2) grid.colPitchX &&
  Nat.blt (grid.yBase + (numTracks + 1) * grid.trkPitchY + grid.wWire) 2147483648 &&
  nets.all (fun net =>
    Nat.blt net.netId 4294967296 &&
    net.pins.all (fun p => Nat.blt (p.xCol * grid.colPitchX + grid.wWire) 2147483648))

private theorem vfgNotElemNat_of_b (x : Nat) :
    ∀ {ys : List Nat}, vfgNotElemNatB x ys = true → ∀ y ∈ ys, x ≠ y
  | [], _, _, h => nomatch h
  | y :: ys, hb, z, hz => by
    obtain ⟨hxy, hrest⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hb
    cases hz with
    | head =>
      intro hEq; subst hEq
      rw [vfg_nat_beq_refl x] at hxy; cases hxy
    | tail _ htl => exact vfgNotElemNat_of_b x hrest z htl

private theorem vfgNoDupNat_of_b :
    ∀ {xs : List Nat}, vfgNoDupNatB xs = true → VfgNoDup xs
  | [], _ => True.intro
  | x :: xs, hb => by
    obtain ⟨h1, h2⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hb
    exact ⟨vfgNotElemNat_of_b x h1, vfgNoDupNat_of_b h2⟩

private theorem vfg_nodup_append_split {α : Type} :
    ∀ {xs ys : List α}, VfgNoDup (xs ++ ys) →
      VfgNoDup xs ∧ VfgNoDup ys ∧ (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y)
  | [], _, h => ⟨True.intro, h, fun _ hx => nomatch hx⟩
  | x :: xs, ys, ⟨hHd, hTl⟩ => by
    obtain ⟨hxs, hys, hcross⟩ := vfg_nodup_append_split (xs := xs) hTl
    refine ⟨⟨fun z hz => hHd z (vfg_mem_append_iff.mpr (Or.inl hz)), hxs⟩, hys, ?_⟩
    intro a ha b hb
    cases ha with
    | head => exact hHd b (vfg_mem_append_iff.mpr (Or.inr hb))
    | tail _ htl => exact hcross a htl b hb

private theorem mem_allPinCols_of_pin {net : BoundaryPinNet} {p : BoundaryPin} :
    ∀ {nets : List BoundaryPinNet}, net ∈ nets → p ∈ net.pins → p.xCol ∈ allPinCols nets
  | [], h, _ => nomatch h
  | _ :: rest, hnet, hp => by
    dsimp only [allPinCols]
    cases hnet with
    | head => exact vfg_mem_append_iff.mpr (Or.inl (list_mem_map_of_mem BoundaryPin.xCol hp))
    | tail _ htl => exact vfg_mem_append_iff.mpr (Or.inr (mem_allPinCols_of_pin htl hp))

private theorem validUnrouted_of_parts :
    ∀ (nets : List BoundaryPinNet),
      nets.all (fun n => match n.pins with | [] => false | _ :: _ => true) = true →
      VfgNoDup (nets.map BoundaryPinNet.netId) →
      VfgNoDup (allPinCols nets) →
      ValidUnroutedMultiPinNetlist nets
  | [], _, _, _ =>
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), True.intro⟩
  | n :: rest, hAll, hIds, hCols => by
    obtain ⟨hIdHd, hIdTl⟩ := hIds
    obtain ⟨hNneB, hAllTl⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hAll
    have hNne : n.pins ≠ [] := fun h0 => by dsimp only at hNneB; rw [h0] at hNneB; cases hNneB
    obtain ⟨hNCols, hRestCols, hCrossCols⟩ :=
      vfg_nodup_append_split (xs := n.pins.map BoundaryPin.xCol) hCols
    obtain ⟨ihSelf, ihPair, ihNodup⟩ := validUnrouted_of_parts rest hAllTl hIdTl hRestCols
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      cases hm with
      | head => exact ⟨hNne, hNCols⟩
      | tail _ htl => exact ihSelf m htl
    · intro m1 hm1 m2 hm2 hne
      cases hm1 with
      | head =>
        cases hm2 with
        | head => exact False.elim (hne rfl)
        | tail _ hm2tl =>
          refine ⟨hIdHd m2.netId (list_mem_map_of_mem BoundaryPinNet.netId hm2tl), ?_⟩
          intro p1 hp1 p2 hp2
          exact hCrossCols p1.xCol (list_mem_map_of_mem BoundaryPin.xCol hp1)
            p2.xCol (mem_allPinCols_of_pin hm2tl hp2)
      | tail _ hm1tl =>
        cases hm2 with
        | head =>
          refine ⟨fun e => hIdHd m1.netId (list_mem_map_of_mem BoundaryPinNet.netId hm1tl) e.symm, ?_⟩
          intro p1 hp1 p2 hp2 e
          exact hCrossCols p2.xCol (list_mem_map_of_mem BoundaryPin.xCol hp2)
            p1.xCol (mem_allPinCols_of_pin hm1tl hp1) e.symm
        | tail _ hm2tl => exact ihPair m1 hm1tl m2 hm2tl hne
    · refine ⟨?_, ihNodup⟩
      intro m hm hEq
      exact hIdHd m.netId (list_mem_map_of_mem BoundaryPinNet.netId hm)
        (congrArg BoundaryPinNet.netId hEq)

theorem validUnroutedMultiPinNetlist_of_bool (nets : List BoundaryPinNet)
    (h : checkUnroutedMultiPinNetlistB nets = true) :
    ValidUnroutedMultiPinNetlist nets := by
  obtain ⟨h12, h3⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  obtain ⟨h1, h2⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  exact validUnrouted_of_parts nets h1 (vfgNoDupNat_of_b h2) (vfgNoDupNat_of_b h3)

theorem channelFitsGdsI32_of_bool (grid : DrcChannelGridSpec) (numTracks : Nat)
    (nets : List BoundaryPinNet) (h : checkChannelFitsGdsI32B grid numTracks nets = true) :
    ChannelFitsGdsI32 grid numTracks nets := by
  obtain ⟨h12, h3⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
  obtain ⟨h1, h2⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, ?_⟩
  have hNets : ∀ (ns : List BoundaryPinNet),
      ns.all (fun net =>
        Nat.blt net.netId 4294967296 &&
        net.pins.all (fun p => Nat.blt (p.xCol * grid.colPitchX + grid.wWire) 2147483648)) = true →
      ∀ net ∈ ns, net.netId < 4294967296 ∧
        ∀ p ∈ net.pins, p.xCol * grid.colPitchX + grid.wWire < 2147483648 := by
    intro ns
    induction ns with
    | nil => intro _ _ hm; nomatch hm
    | cons n tl ih =>
      intro hall net hnet
      obtain ⟨hn, htl⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hall
      cases hnet with
      | head =>
        obtain ⟨hId, hPinsB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hn
        refine ⟨Nat.le_of_ble_eq_true hId, ?_⟩
        have hP : ∀ (ps : List BoundaryPin),
            ps.all (fun p => Nat.blt (p.xCol * grid.colPitchX + grid.wWire) 2147483648) = true →
            ∀ p ∈ ps, p.xCol * grid.colPitchX + grid.wWire < 2147483648 := by
          intro ps
          induction ps with
          | nil => intro _ _ hp; nomatch hp
          | cons q qtl ihp =>
            intro hpall p hp
            obtain ⟨hq, hqtl⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hpall
            cases hp with
            | head => exact Nat.le_of_ble_eq_true hq
            | tail _ hptl => exact ihp hqtl p hptl
        exact hP n.pins hPinsB
      | tail _ hntl => exact ih htl net hntl
  exact hNets nets h3

/-- **Concrete Unrouted Multi-Pin SKY130 Netlist**: 4 two-sided multi-pin nets (`9` pins total across
    `.bot` and `.top` boundaries) whose horizontal spans `[0, 4]`, `[1, 5]`, `[6, 8]`, `[7, 9]`
    have critical-column clique density `2` and pack optimally into `2` SKY130 tracks. -/
def demoFourNetUnroutedNetlist : List BoundaryPinNet :=
  [ { netId := 10, pins := [{ xCol := 0, side := .bot }, { xCol := 2, side := .top }, { xCol := 4, side := .bot }] }
  , { netId := 20, pins := [{ xCol := 1, side := .top }, { xCol := 5, side := .bot }] }
  , { netId := 30, pins := [{ xCol := 6, side := .bot }, { xCol := 8, side := .top }] }
  , { netId := 40, pins := [{ xCol := 7, side := .top }, { xCol := 9, side := .bot }] } ]

/-- Synthesized official SkyWater SKY130 `(68, 20)` / `(68, 44)` / `(69, 20)` GDSII v6.0 output
    for `demoFourNetUnroutedNetlist`. -/
def demoFourNetUnroutedMultiPinSky130 : SynthesizedOfficialSky130Gds :=
  compileUnroutedMultiPinToOfficialSky130Gdsii
    sky130FullDrcChannelGrid sky130OfficialPdkMasks
    "SKY130_CHAN".toList "CHAN4".toList demoFourNetUnroutedNetlist

/-- Synthesized official SkyWater SKY130 `(68, 20)` / `(68, 44)` / `(69, 20)` GDSII v6.0 output
    for the 3-net shared-column braided VCG channel `demoSharedColMultiPinChannel`. -/
def demoSharedColOfficialSky130 : SynthesizedOfficialSky130Gds :=
  compileVcgChannelToOfficialSky130Gdsii
    sky130FullDrcChannelGrid sky130OfficialPdkMasks
    "SKY130_VCG".toList "VCG3".toList 3 demoSharedColMultiPinChannel

/-- Kernel-`rfl` evaluation certificate: clique-optimal Left-Edge packs the 4 multi-pin nets into `2` tracks. -/
theorem demoFourNetSky130_numTracks_rfl :
    demoFourNetUnroutedMultiPinSky130.numTracks = 2 := rfl

/-- Kernel-`rfl` evaluation certificate: `22` SKY130 polygons (`4` M2 trunks + `9` M1 stubs + `9` Via cuts). -/
theorem demoFourNetSky130_rectCount_rfl :
    demoFourNetUnroutedMultiPinSky130.officialRects.length = 22 := rfl

/-- Kernel-`rfl` evaluation certificate: emitted `List UInt8` begins with Calma GDSII v6.0 `HEADER` (`00 06 00 02 02 58`). -/
theorem demoFourNetSky130_gdsHeader_rfl :
    (demoFourNetUnroutedMultiPinSky130.gdsBytes.take 6).map UInt8.toNat =
      [0x00, 0x06, 0x00, 0x02, 0x02, 0x58] := rfl

/-- End-to-end zero-axiom tapeout certificate for `demoFourNetUnroutedMultiPinSky130`. -/
theorem demoFourNetUnroutedMultiPinSky130_verified :
    OfficialPerMaskDrcClear sky130FullDrcChannelGrid sky130OfficialPdkMasks
      demoFourNetUnroutedMultiPinSky130.officialRects ∧
    (∀ sr1 ∈ demoFourNetUnroutedMultiPinSky130.gdsStruct.rects,
     ∀ sr2 ∈ demoFourNetUnroutedMultiPinSky130.gdsStruct.rects,
      sr1.rect.netId = 0 ∧ sr2.rect.netId = 0 ∧
      (geomOfficialMaskReachableBlind sky130OfficialPdkMasks
        (demoFourNetUnroutedMultiPinSky130.gdsStruct.rects.map StrictGdsRect.rect)
        sr1.rect sr2.rect = true ↔ sr1.propVal = sr2.propVal)) ∧
    demoFourNetUnroutedMultiPinSky130.gdsBytes.length % 2 = 0 ∧
    parseStrictGdsiiUInt8Stream demoFourNetUnroutedMultiPinSky130.gdsBytes =
      some demoFourNetUnroutedMultiPinSky130.gdsLib := by
  have h := compileUnroutedMultiPinToOfficialSky130Gdsii_end_to_end_verified
    sky130FullDrcChannelGrid sky130FullDrcChannelGrid_valid
    sky130OfficialPdkMasks sky130OfficialPdkMasks_valid
    "SKY130_CHAN".toList "CHAN4".toList
    ⟨by decide, vfg_check_ascii_mem _ (by decide)⟩
    ⟨by decide, vfg_check_ascii_mem _ (by decide)⟩
    demoFourNetUnroutedNetlist
    (validUnroutedMultiPinNetlist_of_bool _ (by decide))
    (channelFitsGdsI32_of_bool _ _ _ (by decide))
  unfold demoFourNetUnroutedMultiPinSky130
  exact ⟨h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- End-to-end zero-axiom tapeout certificate for `demoSharedColOfficialSky130` (braided shared-column VCG). -/
theorem demoSharedColOfficialSky130_verified :
    OfficialPerMaskDrcClear sky130FullDrcChannelGrid sky130OfficialPdkMasks
      demoSharedColOfficialSky130.officialRects ∧
    (∀ sr1 ∈ demoSharedColOfficialSky130.gdsStruct.rects,
     ∀ sr2 ∈ demoSharedColOfficialSky130.gdsStruct.rects,
      sr1.rect.netId = 0 ∧ sr2.rect.netId = 0 ∧
      (geomOfficialMaskReachableBlind sky130OfficialPdkMasks
        (demoSharedColOfficialSky130.gdsStruct.rects.map StrictGdsRect.rect)
        sr1.rect sr2.rect = true ↔ sr1.propVal = sr2.propVal)) ∧
    demoSharedColOfficialSky130.gdsBytes.length % 2 = 0 ∧
    parseStrictGdsiiUInt8Stream demoSharedColOfficialSky130.gdsBytes =
      some demoSharedColOfficialSky130.gdsLib := by
  have h := compileVcgChannelToOfficialSky130Gdsii_end_to_end_verified
    sky130FullDrcChannelGrid sky130FullDrcChannelGrid_valid
    sky130OfficialPdkMasks sky130OfficialPdkMasks_valid
    "SKY130_VCG".toList "VCG3".toList
    ⟨by decide, vfg_check_ascii_mem _ (by decide)⟩
    ⟨by decide, vfg_check_ascii_mem _ (by decide)⟩
    3 demoSharedColMultiPinChannel demoSharedColMultiPinChannel_valid
    (channelFitsGdsI32_of_bool _ _ _ (by decide))
  unfold demoSharedColOfficialSky130
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end VerifiedFoundry
end AxiomaticCircuits
