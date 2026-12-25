import FieldLean.Frontier.M188
import FieldLean.HardwareSerialization

set_option autoImplicit false

/-!
# FieldLean.VerifiedFoundryGdsCompiler — End-to-End Net-Tagged Left-Edge Channel Router & 2-Layer M1/M2/Via GDSII v6.0 Layout Compiler

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`)
end-to-end verified silicon layout compiler bridging net-tagged channel netlists to multi-layer
LVS-verified `M1`/`M2`/`Via` physical geometry and binary GDSII v6.0 byte streams:

1. **Net-Tagged Left-Edge Channel Router & Clique-Density Optimality**:
   - `TaggedInterval`, `assignTaggedLeftEdgeTracks`: net-preserving Left-Edge track allocator
     commuting functorially with `M188.m188_assignLeftEdgeTracks` (`assignTaggedLeftEdgeTracks_map_toPair`).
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

private theorem vfg_nat_ble_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h

private theorem vfg_bool_and_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem vfg_bool_and_elim {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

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
  | hd :: tl => m188_intervalDisjointB dMin iv.toPair hd.toPair && taggedFitsTrack dMin iv tl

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
      taggedFitsTrack dMin iv tr = m188_fitsTrack dMin iv.toPair (tr.map TaggedInterval.toPair)
  | [] => rfl
  | _ :: tl => by
    dsimp only [List.map, taggedFitsTrack, m188_fitsTrack]
    rw [taggedFitsTrack_toPair dMin iv tl]

private theorem insertTaggedIntoTracks_toPair (dMin : Nat) (iv : TaggedInterval) :
    ∀ (tracks : List (List TaggedInterval)),
      (insertTaggedIntoTracks dMin iv tracks).map (List.map TaggedInterval.toPair) =
        m188_insertIntoTracks dMin iv.toPair (tracks.map (List.map TaggedInterval.toPair))
  | [] => rfl
  | tr :: rest => by
    dsimp only [List.map, insertTaggedIntoTracks, m188_insertIntoTracks]
    rw [taggedFitsTrack_toPair dMin iv tr]
    cases m188_fitsTrack dMin iv.toPair (tr.map TaggedInterval.toPair) with
    | true => rfl
    | false =>
      dsimp only [List.map]
      rw [insertTaggedIntoTracks_toPair dMin iv rest]; rfl

private theorem insertTaggedSortedByLeft_toPair (iv : TaggedInterval) :
    ∀ (xs : List TaggedInterval),
      (insertTaggedSortedByLeft iv xs).map TaggedInterval.toPair =
        m188_insertSortedByLeft iv.toPair (xs.map TaggedInterval.toPair)
  | [] => rfl
  | x :: xs => by
    dsimp only [List.map, insertTaggedSortedByLeft, m188_insertSortedByLeft]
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
        m188_sortIntervalsByLeft (ivs.map TaggedInterval.toPair)
  | [] => rfl
  | iv :: rest => by
    dsimp only [List.map, sortTaggedByLeft, m188_sortIntervalsByLeft]
    rw [insertTaggedSortedByLeft_toPair, sortTaggedByLeft_toPair rest]

private theorem assignTaggedSortedTracksAcc_toPair (dMin : Nat) :
    ∀ (ivs : List TaggedInterval) (acc : List (List TaggedInterval)),
      (assignTaggedSortedTracksAcc dMin acc ivs).map (List.map TaggedInterval.toPair) =
        m188_assignSortedTracksAcc dMin (acc.map (List.map TaggedInterval.toPair))
          (ivs.map TaggedInterval.toPair)
  | [], _ => rfl
  | iv :: rest, acc => by
    dsimp only [List.map, assignTaggedSortedTracksAcc, m188_assignSortedTracksAcc]
    rw [← insertTaggedIntoTracks_toPair dMin iv acc]
    exact assignTaggedSortedTracksAcc_toPair dMin rest (insertTaggedIntoTracks dMin iv acc)

/-- Exact functorial projection from `assignTaggedLeftEdgeTracks` to `m188_assignLeftEdgeTracks`. -/
theorem assignTaggedLeftEdgeTracks_map_toPair (dMin : Nat) (ivs : List TaggedInterval) :
    (assignTaggedLeftEdgeTracks dMin ivs).map (List.map TaggedInterval.toPair) =
      m188_assignLeftEdgeTracks dMin (ivs.map TaggedInterval.toPair) := by
  unfold assignTaggedLeftEdgeTracks m188_assignLeftEdgeTracks m188_assignSortedTracks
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
    1. Every emitted track is pairwise `dMin`-disjoint (`m188_trackPairwiseDisjoint`),
    2. Tagged net membership and exact multiplicity are preserved,
    3. Emitted track count is bounded below by column clique density at every column `x` and
       attains exact equality `(assignTaggedLeftEdgeTracks dMin ivs).length = m188_columnDensityAt dMin xStar ...`
       at a critical column `xStar`. -/
theorem assignTaggedLeftEdgeTracks_sound_and_optimal
    (dMin : Nat) (hdMin : 0 < dMin) (ivs : List TaggedInterval)
    (hwf : ∀ iv ∈ ivs, iv.xLo ≤ iv.xHi) :
    let tracks := assignTaggedLeftEdgeTracks dMin ivs
    let pairs := ivs.map TaggedInterval.toPair
    (∀ tr ∈ tracks, m188_trackPairwiseDisjoint dMin (tr.map TaggedInterval.toPair)) ∧
    (∀ iv : TaggedInterval, (∃ tr ∈ tracks, iv ∈ tr) ↔ iv ∈ ivs) ∧
    (∀ x : Nat, m188_columnDensityAt dMin x pairs ≤ tracks.length) ∧
    (∃ xStar : Nat, tracks.length = m188_columnDensityAt dMin xStar pairs) := by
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
      (m188_assignLeftEdgeTracks dMin (ivs.map TaggedInterval.toPair)).length := by
    rw [← vfgListLengthMap (List.map TaggedInterval.toPair) (assignTaggedLeftEdgeTracks dMin ivs), hMapEq]
  obtain ⟨hUb, xStar, hxStar⟩ :=
    m188_assignLeftEdgeTracks_achieves_clique_density dMin hdMin (ivs.map TaggedInterval.toPair) hwfPairs
  refine ⟨?_, assignTaggedLeftEdgeTracks_mem_iff dMin ivs, ?_, ⟨xStar, ?_⟩⟩
  · intro tr htr
    have hmemMap : tr.map TaggedInterval.toPair ∈
        (assignTaggedLeftEdgeTracks dMin ivs).map (List.map TaggedInterval.toPair) :=
      list_mem_map_of_mem (List.map TaggedInterval.toPair) htr
    rw [hMapEq] at hmemMap
    exact m188_assignLeftEdgeTracks_pairwise_disjoint dMin (ivs.map TaggedInterval.toPair)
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

private theorem validTaggedNetlist_wf :
    ∀ {ivs : List TaggedInterval}, ValidTaggedChannelNetlist ivs →
      ∀ iv ∈ ivs, iv.xLo ≤ iv.xHi
  | [], _, _, h => nomatch h
  | _ :: _, ⟨hwf, _, hrest⟩, iv, hmem => by
    cases hmem with
    | head => exact hwf
    | tail _ htl => exact validTaggedNetlist_wf hrest iv htl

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
      m188_trackPairwiseDisjoint dMin (tr.map TaggedInterval.toPair) →
      a ∈ tr → b ∈ tr → a.netId ≠ b.netId →
      m188_intervalDisjoint dMin a.toPair b.toPair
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
        have hwfAll := validTaggedNetlist_wf hnet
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
    have hwfAll := validTaggedNetlist_wf hnet
    have hiv1_wf := hwfAll iv1 hiv1_in
    unfold viaConnectsRect pointInRect at hconn
    obtain ⟨_, hpt⟩ := vfg_bool_and_elim hconn
    obtain ⟨hxy1, hyHi⟩ := vfg_bool_and_elim hpt
    obtain ⟨hxPair, hyLo'⟩ := vfg_bool_and_elim hxy1
    obtain ⟨hxLo, hxHi⟩ := vfg_bool_and_elim hxPair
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
    5. GDSII 1-byte datatype compliance (`∀ r ∈ out.rects, r.datatype < 256`), and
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
      have hiv1_wf : iv1.xLo ≤ iv1.xHi := validTaggedNetlist_wf hnet iv1 hiv1_in
      let yTr := grid.yBase + (tr1 + 1) * grid.trkPitchY
      have hyBase_le_yTr : grid.yBase ≤ yTr := Nat.le_add_right grid.yBase _
      have hyTr_le_hi : yTr ≤ yTr + grid.wWire := Nat.le_add_right yTr grid.wWire
      have hxL_le_xR : iv1.xLo * grid.colPitchX ≤ iv1.xHi * grid.colPitchX :=
        Nat.mul_le_mul_right grid.colPitchX hiv1_wf
      have hConn_vL_sL : viaConnectsRect vL sL = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vL, sL, mkViaL, mkStubL]
        rw [vfg_nat_beq_refl grid.layerM1,
            vfg_nat_ble_of_le (Nat.le_refl _),
            vfg_nat_ble_of_le (Nat.le_add_right _ _),
            vfg_nat_ble_of_le hyBase_le_yTr,
            vfg_nat_ble_of_le hyTr_le_hi]
        rfl
      have hConn_vL_tM : viaConnectsRect vL tM = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vL, tM, mkViaL, mkTrunkM2]
        rw [vfg_nat_beq_refl grid.layerM2,
            vfg_nat_ble_of_le (Nat.le_refl _),
            vfg_nat_ble_of_le (Nat.le_trans hxL_le_xR (Nat.le_add_right _ _)),
            vfg_nat_ble_of_le (Nat.le_refl _),
            vfg_nat_ble_of_le hyTr_le_hi]
        cases (grid.layerM2 == grid.layerM1) <;> rfl
      have hConn_vR_tM : viaConnectsRect vR tM = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vR, tM, mkViaR, mkTrunkM2]
        rw [vfg_nat_beq_refl grid.layerM2,
            vfg_nat_ble_of_le hxL_le_xR,
            vfg_nat_ble_of_le (Nat.le_add_right _ _),
            vfg_nat_ble_of_le (Nat.le_refl _),
            vfg_nat_ble_of_le hyTr_le_hi]
        cases (grid.layerM2 == grid.layerM1) <;> rfl
      have hConn_vR_sR : viaConnectsRect vR sR = true := by
        unfold viaConnectsRect pointInRect
        dsimp only [vR, sR, mkViaR, mkStubR]
        rw [vfg_nat_beq_refl grid.layerM1,
            vfg_nat_ble_of_le (Nat.le_refl _),
            vfg_nat_ble_of_le (Nat.le_add_right _ _),
            vfg_nat_ble_of_le hyBase_le_yTr,
            vfg_nat_ble_of_le hyTr_le_hi]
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

end VerifiedFoundry
end AxiomaticCircuits
