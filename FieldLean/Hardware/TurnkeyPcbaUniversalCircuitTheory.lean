import FieldLean.Hardware.TurnkeyPcbaNonThinCategoricalTheory
import FieldLean.Hardware.TurnkeyPcbaFrontierBridges

set_option autoImplicit false

/-!
# Universal EDA Categorical & Mathematical Circuit Theory (`TKP-GEN26`–`TKP-GEN29`)

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`,
`0 warnings`, `0 maxHeartbeats` overrides, `0` degenerate thin `equiv`) genuinely **non-thin**
Setoid-enriched categorical and mathematical foundations for universal PCBA / EDA design:

1. **TKP-GEN26 — Steiner / Half-Perimeter Wirelength (HPWL) Lower-Bound Functor (`PlacementMetricUCat`)**:
   Constructive Manhattan chain lower bound (`connected_orthogonal_chain_len_ge_span`), exact
   horizontal/vertical orthogonal decomposition & zero-double-counting Steiner/spanning-tree HPWL
   lower bound (`spanning_tree_wirelength_ge_hpwl`), genuinely non-thin `PlacementMetricUCat`
   (`placementMetricUCat_non_thin`), and wirelength/HPWL functors into `AdditiveNatMonoidUCat`.
2. **TKP-GEN27 — 2D Excised-Plane Rayleigh Parallel-Conductance Functor (`SeriesParallelCopperNet`,
   `ConductanceMonoidUCat F`, `ParallelCopperNetworkUCat F`)**:
   Dual series-parallel resistance/conductance AST over `[OrderedField F]` (`effectiveRes_pos`,
   `effectiveCond_eq_inv`), genuinely non-thin `ConductanceMonoidUCat F` and
   `ParallelCopperNetworkUCat F`, `parallelConductanceUFunctor`, Rayleigh strict impedance drop
   (`rayleigh_parallel_corridor_strict_impedance_drop`), and integer ceiling harmonic bridge
   (`natParallelResUohm_bounds_orderedField_harmonic`).
3. **TKP-GEN28 — Universal Arbitrary-Netlist Port-Graph Category & Tellegen Passivity**:
   Multi-branch passive `R/L/C` network over `ComplexExt F` (`passive_network_tellegen_real_power_nonneg`),
   genuinely non-thin `ArbitraryCircuitBlockUCat F` (`arbitraryCircuitBlockUCat_non_thin`), and
   universal composition theorem preserving submodular feeder inclusion-exclusion, ambient thermal
   envelope, Tellegen passivity, and square-root-free Middlebrook Nyquist non-encirclement
   (`arbitrary_circuit_block_composition_preserves_cost_thermal_passivity_nyquist`).
4. **TKP-GEN29 — Nonzero-Integrality-Gap Submodular Feeder Obstruction & Dual-Guided B&B Exactness**:
   3-stage, 3-Extended-SKU Triangle-Cover exact primal optimum `6000000`
   (`triangleCover_exact_primal_optimum`), unclosable 25% (`$1.50`) Lagrangian integrality
   gap across ALL dual-feasible splits (`submodular_feeder_integrality_gap_obstruction`), and live
   residual-dual branch-and-bound solver (`dualGuidedStageBnB`, `nodeDualLB`) proved globally exact
   even under strictly positive integrality gap (`dual_guided_bnb_exact_with_nonzero_gap`).
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

open FieldLean.Core

universe u

/-! ## Part 1 (TKP-GEN26): Steiner / Half-Perimeter Wirelength (HPWL) Lower-Bound Functor -/

/-- Manhattan length of a single routed trace segment (`|x2 - x1| + |y2 - y1|`, in µm). -/
def segManhattanLen (s : RoutedTraceSeg) : Nat := traceLengthUm s

/-- Horizontal (`Δx`) Manhattan projection of a routed trace segment (in µm). -/
def segDxUm (s : RoutedTraceSeg) : Nat := (s.x2Um - s.x1Um).natAbs

/-- Vertical (`Δy`) Manhattan projection of a routed trace segment (in µm). -/
def segDyUm (s : RoutedTraceSeg) : Nat := (s.y2Um - s.y1Um).natAbs

/-- Total Manhattan wirelength across a list of routed trace segments (in µm). -/
def listWirelengthUm (ts : List RoutedTraceSeg) : Nat :=
  ts.foldl (fun acc t => acc + traceLengthUm t) 0

/-- Total horizontal (`Δx`) wirelength across a list of routed trace segments (in µm). -/
def listDxUm : List RoutedTraceSeg → Nat
  | [] => 0
  | s :: ss => segDxUm s + listDxUm ss

/-- Total vertical (`Δy`) wirelength across a list of routed trace segments (in µm). -/
def listDyUm : List RoutedTraceSeg → Nat
  | [] => 0
  | s :: ss => segDyUm s + listDyUm ss

/-- Orthogonality predicate on a `RoutedTraceSeg`: horizontal (`y1 = y2`) or vertical (`x1 = x2`). -/
def IsOrthogonalSeg (s : RoutedTraceSeg) : Prop := s.y1Um = s.y2Um ∨ s.x1Um = s.x2Um

/-- Filter strictly horizontal segments (`y1 = y2`) from a routed segment list. -/
def horizSegs : List RoutedTraceSeg → List RoutedTraceSeg
  | [] => []
  | s :: ss => if s.y1Um == s.y2Um then s :: horizSegs ss else horizSegs ss

/-- Filter non-horizontal (vertical, for orthogonal nets) segments from a routed segment list. -/
def vertSegs : List RoutedTraceSeg → List RoutedTraceSeg
  | [] => []
  | s :: ss => if s.y1Um == s.y2Um then vertSegs ss else s :: vertSegs ss

/-- Undirected endpoint-incidence relation: segment `s` directly connects `p` and `q` in either
    orientation. -/
def segConnects (s : RoutedTraceSeg) (p q : Int × Int) : Prop :=
  (s.x1Um = p.1 ∧ s.y1Um = p.2 ∧ s.x2Um = q.1 ∧ s.y2Um = q.2) ∨
  (s.x2Um = p.1 ∧ s.y2Um = p.2 ∧ s.x1Um = q.1 ∧ s.y1Um = q.2)

/-- Contiguous chain of routed segments connecting start point `p` to end point `r`. -/
inductive ContiguousSegChain : Int × Int → Int × Int → List RoutedTraceSeg → Prop where
  | nil (p : Int × Int) : ContiguousSegChain p p []
  | cons {p q r : Int × Int} {s : RoutedTraceSeg} {rest : List RoutedTraceSeg}
      (hSeg : segConnects s p q) (hRest : ContiguousSegChain q r rest) :
      ContiguousSegChain p r (s :: rest)

/-- Duplicate-free predicate on a list of routed trace segments (simple path without repeated
    segment traversal). -/
inductive AllDistinctSegs : List RoutedTraceSeg → Prop where
  | nil : AllDistinctSegs []
  | cons {s : RoutedTraceSeg} {ss : List RoutedTraceSeg}
      (hNotMem : ¬ (s ∈ ss)) (hRest : AllDistinctSegs ss) : AllDistinctSegs (s :: ss)

private theorem listWirelengthUm_foldl_shift :
    ∀ (ts : List RoutedTraceSeg) (init : Nat),
      ts.foldl (fun acc t => acc + traceLengthUm t) init =
        init + ts.foldl (fun acc t => acc + traceLengthUm t) 0
  | [], init => (Nat.add_zero init).symm
  | t :: ts, init => by
    change ts.foldl (fun acc u => acc + traceLengthUm u) (init + traceLengthUm t) =
      init + ts.foldl (fun acc u => acc + traceLengthUm u) (0 + traceLengthUm t)
    rw [Nat.zero_add, listWirelengthUm_foldl_shift ts (init + traceLengthUm t),
        listWirelengthUm_foldl_shift ts (traceLengthUm t), Nat.add_assoc]

private theorem listWirelengthUm_cons (t : RoutedTraceSeg) (ts : List RoutedTraceSeg) :
    listWirelengthUm (t :: ts) = traceLengthUm t + listWirelengthUm ts := by
  unfold listWirelengthUm
  change ts.foldl (fun acc u => acc + traceLengthUm u) (0 + traceLengthUm t) =
    traceLengthUm t + ts.foldl (fun acc u => acc + traceLengthUm u) 0
  rw [Nat.zero_add]; exact listWirelengthUm_foldl_shift ts (traceLengthUm t)

private theorem listWirelengthUm_eq_dx_add_dy :
    ∀ (ts : List RoutedTraceSeg), listWirelengthUm ts = listDxUm ts + listDyUm ts
  | [] => rfl
  | t :: ts => by
    rw [listWirelengthUm_cons, listWirelengthUm_eq_dx_add_dy ts]
    exact _root_.AxiomaticCircuits.shared_248_n_swap_inner_b
      (segDxUm t) (segDyUm t) (listDxUm ts) (listDyUm ts)

private def natDist (m n : Nat) : Nat := (m - n) + (n - m)

private theorem nat_le_of_add_le_add_right : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | a, b, c + 1, h => by
    rw [Nat.add_succ, Nat.add_succ] at h
    exact nat_le_of_add_le_add_right (c := c) (Nat.le_of_succ_le_succ h)

private theorem natDist_comm (m n : Nat) : natDist m n = natDist n m :=
  Nat.add_comm (m - n) (n - m)

private theorem natDist_self (m : Nat) : natDist m m = 0 := by
  unfold natDist; rw [Nat.sub_self]

private theorem natDist_add_le (a b : Nat) : a ≤ b + natDist a b ∧ b ≤ a + natDist a b := by
  have hSub0 : ∀ {x y : Nat}, x ≤ y → x - y = 0 := by
    intro x; induction x with
    | zero =>
      intro y _; induction y with
      | zero => rfl
      | succ y0 ihy => change Nat.pred (0 - y0) = 0; rw [ihy (Nat.zero_le y0)]; rfl
    | succ x0 ihx =>
      intro y h; cases y with
      | zero => exact nomatch h
      | succ y0 => rw [Nat.succ_sub_succ]; exact ihx (Nat.le_of_succ_le_succ h)
  cases Nat.decLe a b with
  | isTrue hab =>
    have hEq : b = a + natDist a b := by
      unfold natDist; rw [hSub0 hab, Nat.zero_add, Nat.add_comm, _root_.AxiomaticCircuits.nat_sub_add_cancel hab]
    exact ⟨Nat.le_trans hab (Nat.le_add_right b (natDist a b)), Nat.le_of_eq hEq⟩
  | isFalse hnab =>
    have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hnab)
    have hEq : a = b + natDist a b := by
      unfold natDist; rw [hSub0 hba, Nat.add_zero, Nat.add_comm, _root_.AxiomaticCircuits.nat_sub_add_cancel hba]
    exact ⟨Nat.le_of_eq hEq, Nat.le_trans hba (Nat.le_add_right a (natDist a b))⟩

private theorem natDist_le_of_add {a b d : Nat} (h1 : a ≤ b + d) (h2 : b ≤ a + d) :
    natDist a b ≤ d := by
  have hSub0 : ∀ {x y : Nat}, x ≤ y → x - y = 0 := by
    intro x; induction x with
    | zero =>
      intro y _; induction y with
      | zero => rfl
      | succ y0 ihy => change Nat.pred (0 - y0) = 0; rw [ihy (Nat.zero_le y0)]; rfl
    | succ x0 ihx =>
      intro y h; cases y with
      | zero => exact nomatch h
      | succ y0 => rw [Nat.succ_sub_succ]; exact ihx (Nat.le_of_succ_le_succ h)
  cases Nat.decLe a b with
  | isTrue hab =>
    have hEq : natDist a b + a = b := by
      unfold natDist; rw [hSub0 hab, Nat.zero_add, _root_.AxiomaticCircuits.nat_sub_add_cancel hab]
    exact nat_le_of_add_le_add_right (c := a) (by rw [hEq, Nat.add_comm d a]; exact h2)
  | isFalse hnab =>
    have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hnab)
    have hEq : natDist a b + b = a := by
      unfold natDist; rw [hSub0 hba, Nat.add_zero, _root_.AxiomaticCircuits.nat_sub_add_cancel hba]
    exact nat_le_of_add_le_add_right (c := b) (by rw [hEq, Nat.add_comm d b]; exact h1)

private theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c :=
  natDist_le_of_add
    (by
      have h1 := (natDist_add_le a b).1
      have h2 := (natDist_add_le b c).1
      have h3 := Nat.le_trans h1 (Nat.add_le_add_right h2 (natDist a b))
      rw [Nat.add_assoc, Nat.add_comm (natDist b c) (natDist a b)] at h3; exact h3)
    (by
      have h1 := (natDist_add_le b c).2
      have h2 := (natDist_add_le a b).2
      have h3 := Nat.le_trans h1 (Nat.add_le_add_right h2 (natDist b c))
      rw [Nat.add_assoc] at h3; exact h3)

private theorem natDist_le_add (a b : Nat) : natDist a b ≤ a + b :=
  Nat.add_le_add (Nat.sub_le a b) (Nat.sub_le b a)

private theorem int_subNatNat_natAbs_eq_natDist (m n : Nat) :
    (Int.subNatNat m n).natAbs = natDist m n := by
  have hSub0 : ∀ {x y : Nat}, x ≤ y → x - y = 0 := by
    intro x; induction x with
    | zero =>
      intro y _; induction y with
      | zero => rfl
      | succ y0 ihy => change Nat.pred (0 - y0) = 0; rw [ihy (Nat.zero_le y0)]; rfl
    | succ x0 ihx =>
      intro y h; cases y with
      | zero => exact nomatch h
      | succ y0 => rw [Nat.succ_sub_succ]; exact ihx (Nat.le_of_succ_le_succ h)
  unfold Int.subNatNat natDist
  cases h : n - m with
  | zero => change m - n = (m - n) + 0; exact (Nat.add_zero _).symm
  | succ k =>
    have hLt : m < n := by
      cases Nat.decLe n m with
      | isTrue hnm => rw [hSub0 hnm] at h; exact nomatch h
      | isFalse hn => exact Nat.lt_of_not_ge hn
    have hmn0 : m - n = 0 := hSub0 (Nat.le_of_lt hLt)
    change k + 1 = (m - n) + (k + 1)
    rw [hmn0, Nat.zero_add]

private theorem int_sub_natAbs_ofNat_ofNat (m n : Nat) :
    (Int.ofNat m - Int.ofNat n).natAbs = natDist m n := by
  cases n with
  | zero =>
    have hZeroSub : 0 - m = 0 := by
      induction m with
      | zero => rfl
      | succ m0 ih => change Nat.pred (0 - m0) = 0; rw [ih]; rfl
    change (Int.ofNat (m + 0)).natAbs = natDist m 0
    unfold natDist; rw [Nat.add_zero, Nat.sub_zero, hZeroSub, Nat.add_zero]; rfl
  | succ n0 =>
    change (Int.subNatNat m (n0 + 1)).natAbs = natDist m (n0 + 1)
    exact int_subNatNat_natAbs_eq_natDist m (n0 + 1)

private theorem int_sub_natAbs_negSucc_negSucc (m n : Nat) :
    (Int.negSucc m - Int.negSucc n).natAbs = natDist m n := by
  change (Int.subNatNat (n + 1) (m + 1)).natAbs = natDist m n
  rw [int_subNatNat_natAbs_eq_natDist, natDist_comm]
  unfold natDist; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

private theorem int_sub_self_natAbs_zero (x : Int) : (x - x).natAbs = 0 := by
  cases x with
  | ofNat m => rw [int_sub_natAbs_ofNat_ofNat, natDist_self]
  | negSucc m => rw [int_sub_natAbs_negSucc_negSucc, natDist_self]

private theorem int_natAbs_sub_comm (a b : Int) : (a - b).natAbs = (b - a).natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rw [int_sub_natAbs_ofNat_ofNat, int_sub_natAbs_ofNat_ofNat, natDist_comm]
    | negSucc n =>
      cases m with
      | zero =>
        change (0 + (n + 1)) = (n + 1) + 0
        rw [Nat.zero_add, Nat.add_zero]
      | succ m0 =>
        change (m0 + 1) + (n + 1) = (n + m0 + 1) + 1
        rw [Nat.add_succ (m0 + 1) n, Nat.succ_add m0 n, Nat.add_comm m0 n]
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        change (m + 1) + 0 = 0 + (m + 1)
        rw [Nat.add_zero, Nat.zero_add]
      | succ n0 =>
        change (m + n0 + 1) + 1 = (n0 + 1) + (m + 1)
        rw [Nat.add_succ (n0 + 1) m, Nat.succ_add n0 m, Nat.add_comm n0 m]
    | negSucc n => rw [int_sub_natAbs_negSucc_negSucc, int_sub_natAbs_negSucc_negSucc, natDist_comm]

private theorem int_sub_natAbs_ofNat_negSucc (m n : Nat) :
    (Int.ofNat m - Int.negSucc n).natAbs = m + (n + 1) := rfl

private theorem int_sub_natAbs_negSucc_ofNat (m n : Nat) :
    (Int.negSucc m - Int.ofNat n).natAbs = (m + 1) + n := by
  rw [int_natAbs_sub_comm, int_sub_natAbs_ofNat_negSucc, Nat.add_comm]

private theorem int_natAbs_sub_triangle (x y z : Int) :
    (z - x).natAbs ≤ (z - y).natAbs + (y - x).natAbs := by
  cases z with
  | ofNat n =>
    cases y with
    | ofNat k =>
      cases x with
      | ofNat m =>
        rw [int_sub_natAbs_ofNat_ofNat, int_sub_natAbs_ofNat_ofNat, int_sub_natAbs_ofNat_ofNat]
        exact natDist_triangle n k m
      | negSucc m =>
        rw [int_sub_natAbs_ofNat_negSucc, int_sub_natAbs_ofNat_ofNat, int_sub_natAbs_ofNat_negSucc]
        have h1 := (natDist_add_le n k).1
        have h2 := Nat.add_le_add_right h1 (m + 1)
        rw [Nat.add_comm k (natDist n k), Nat.add_assoc (natDist n k) k (m + 1)] at h2; exact h2
    | negSucc k =>
      cases x with
      | ofNat m =>
        rw [int_sub_natAbs_ofNat_ofNat, int_sub_natAbs_ofNat_negSucc, int_sub_natAbs_negSucc_ofNat]
        exact Nat.le_trans (natDist_le_add n m)
          (Nat.add_le_add (Nat.le_add_right n (k + 1)) (Nat.le_add_left m (k + 1)))
      | negSucc m =>
        rw [int_sub_natAbs_ofNat_negSucc, int_sub_natAbs_ofNat_negSucc, int_sub_natAbs_negSucc_negSucc]
        have h1 : m + 1 ≤ (k + 1) + natDist k m := by
          have hk := (natDist_add_le k m).2
          rw [Nat.succ_add k (natDist k m)]
          exact Nat.succ_le_succ hk
        have h2 := Nat.add_le_add_left h1 n
        rw [← Nat.add_assoc n (k + 1) (natDist k m)] at h2; exact h2
  | negSucc n =>
    cases y with
    | ofNat k =>
      cases x with
      | ofNat m =>
        rw [int_sub_natAbs_negSucc_ofNat, int_sub_natAbs_negSucc_ofNat, int_sub_natAbs_ofNat_ofNat]
        have h1 := (natDist_add_le k m).2
        have h2 := Nat.add_le_add_left h1 (n + 1)
        rw [← Nat.add_assoc (n + 1) k (natDist k m)] at h2; exact h2
      | negSucc m =>
        rw [int_sub_natAbs_negSucc_negSucc, int_sub_natAbs_negSucc_ofNat, int_sub_natAbs_ofNat_negSucc]
        exact Nat.le_trans (natDist_le_add n m)
          (Nat.add_le_add (Nat.le_trans (Nat.le_add_right n 1) (Nat.le_add_right (n + 1) k))
            (Nat.le_trans (Nat.le_add_right m 1) (Nat.le_add_left (m + 1) k)))
    | negSucc k =>
      cases x with
      | ofNat m =>
        rw [int_sub_natAbs_negSucc_ofNat, int_sub_natAbs_negSucc_negSucc, int_sub_natAbs_negSucc_ofNat]
        have h1 : n + 1 ≤ natDist n k + (k + 1) := by
          have hn := (natDist_add_le n k).1
          rw [Nat.add_comm k (natDist n k)] at hn
          rw [Nat.add_succ (natDist n k) k]
          exact Nat.succ_le_succ hn
        have h2 := Nat.add_le_add_right h1 m
        rw [Nat.add_assoc (natDist n k) (k + 1) m] at h2; exact h2
      | negSucc m =>
        rw [int_sub_natAbs_negSucc_negSucc, int_sub_natAbs_negSucc_negSucc, int_sub_natAbs_negSucc_negSucc]
        exact natDist_triangle n k m

private theorem segConnects_dx_dy {s : RoutedTraceSeg} {p q : Int × Int}
    (h : segConnects s p q) :
    (q.1 - p.1).natAbs = segDxUm s ∧ (q.2 - p.2).natAbs = segDyUm s := by
  cases h with
  | inl hf =>
    rcases hf with ⟨hx1, hy1, hx2, hy2⟩
    unfold segDxUm segDyUm; rw [hx1, hy1, hx2, hy2]; exact ⟨rfl, rfl⟩
  | inr hb =>
    rcases hb with ⟨hx2, hy2, hx1, hy1⟩
    unfold segDxUm segDyUm
    rw [hx1, hy1, hx2, hy2, int_natAbs_sub_comm p.1 q.1, int_natAbs_sub_comm p.2 q.2]
    exact ⟨rfl, rfl⟩

/-- **Theorem TKP-GEN26A (`connected_orthogonal_chain_len_ge_span`)**:
    Constructive Manhattan chain lower bound (`0` axioms): for ANY contiguous chain
    `chain : List RoutedTraceSeg` connecting `(xStart, yStart)` to `(xEnd, yEnd)`:
    1. `(xEnd - xStart).natAbs ≤ listDxUm chain`,
    2. `(yEnd - yStart).natAbs ≤ listDyUm chain`, AND
    3. `(xEnd - xStart).natAbs + (yEnd - yStart).natAbs ≤ listWirelengthUm chain`! -/
theorem connected_orthogonal_chain_len_ge_span
    (xStart yStart xEnd yEnd : Int) (chain : List RoutedTraceSeg)
    (hChain : ContiguousSegChain (xStart, yStart) (xEnd, yEnd) chain) :
    (xEnd - xStart).natAbs ≤ listDxUm chain ∧
    (yEnd - yStart).natAbs ≤ listDyUm chain ∧
    (xEnd - xStart).natAbs + (yEnd - yStart).natAbs ≤ listWirelengthUm chain := by
  have hProj : ∀ {p r : Int × Int} {cs : List RoutedTraceSeg},
      ContiguousSegChain p r cs →
      (r.1 - p.1).natAbs ≤ listDxUm cs ∧ (r.2 - p.2).natAbs ≤ listDyUm cs := by
    intro p r cs hc
    induction hc with
    | nil pt => rw [int_sub_self_natAbs_zero pt.1, int_sub_self_natAbs_zero pt.2]; exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    | @cons p0 q0 r0 s rest hSeg _ ih =>
      have ⟨hdx, hdy⟩ := segConnects_dx_dy hSeg
      refine ⟨?_, ?_⟩
      · calc (r0.1 - p0.1).natAbs
          _ ≤ (r0.1 - q0.1).natAbs + (q0.1 - p0.1).natAbs := int_natAbs_sub_triangle p0.1 q0.1 r0.1
          _ = (q0.1 - p0.1).natAbs + (r0.1 - q0.1).natAbs := Nat.add_comm _ _
          _ ≤ segDxUm s + listDxUm rest := by rw [hdx]; exact Nat.add_le_add_left ih.1 (segDxUm s)
      · calc (r0.2 - p0.2).natAbs
          _ ≤ (r0.2 - q0.2).natAbs + (q0.2 - p0.2).natAbs := int_natAbs_sub_triangle p0.2 q0.2 r0.2
          _ = (q0.2 - p0.2).natAbs + (r0.2 - q0.2).natAbs := Nat.add_comm _ _
          _ ≤ segDyUm s + listDyUm rest := by rw [hdy]; exact Nat.add_le_add_left ih.2 (segDyUm s)
  have ⟨hx, hy⟩ := hProj hChain
  refine ⟨hx, hy, ?_⟩
  rw [listWirelengthUm_eq_dx_add_dy chain]
  exact Nat.add_le_add hx hy

private def removeFirstSeg (target : RoutedTraceSeg) : List RoutedTraceSeg → List RoutedTraceSeg
  | [] => []
  | s :: ss => if s == target then ss else s :: removeFirstSeg target ss

private def sumSegWeight (w : RoutedTraceSeg → Nat) : List RoutedTraceSeg → Nat
  | [] => 0
  | s :: ss => w s + sumSegWeight w ss

private theorem removeFirstSeg_mem_of_ne {target x : RoutedTraceSeg} (hNe : x ≠ target) :
    ∀ {segs : List RoutedTraceSeg}, x ∈ segs → x ∈ removeFirstSeg target segs
  | [], hx => nomatch hx
  | s :: ss, hx => by
    unfold removeFirstSeg
    cases hEq : (s == target) with
    | true =>
      have hst : s = target := of_decide_eq_true hEq
      cases hx with
      | head => exact absurd hst hNe
      | tail _ htl => exact htl
    | false =>
      cases hx with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail s (removeFirstSeg_mem_of_ne hNe htl)

private theorem sumSegWeight_removeFirstSeg (w : RoutedTraceSeg → Nat) (target : RoutedTraceSeg) :
    ∀ {segs : List RoutedTraceSeg}, target ∈ segs →
      w target + sumSegWeight w (removeFirstSeg target segs) = sumSegWeight w segs
  | [], hMem => nomatch hMem
  | s :: ss, hMem => by
    unfold removeFirstSeg
    cases hEq : (s == target) with
    | true => rw [of_decide_eq_true hEq]; rfl
    | false =>
      have hNe : s ≠ target := fun heq => by
        have ht : (s == target) = true := decide_eq_true heq
        rw [ht] at hEq; exact nomatch hEq
      cases hMem with
      | head => exact absurd rfl hNe
      | tail _ htl =>
        change w target + (w s + sumSegWeight w (removeFirstSeg target ss)) =
          w s + sumSegWeight w ss
        rw [← Nat.add_assoc, Nat.add_comm (w target) (w s), Nat.add_assoc,
            sumSegWeight_removeFirstSeg w target htl]

private theorem allDistinctSegs_subset_sum_le (w : RoutedTraceSeg → Nat) :
    ∀ {sub segs : List RoutedTraceSeg},
      AllDistinctSegs sub → (∀ s, s ∈ sub → s ∈ segs) →
      sumSegWeight w sub ≤ sumSegWeight w segs
  | [], segs, .nil, _ => Nat.zero_le (sumSegWeight w segs)
  | a :: tl, segs, .cons hNotMem hDistTl, hSub => by
    have haIn : a ∈ segs := hSub a (List.Mem.head tl)
    have hTlSub : ∀ x, x ∈ tl → x ∈ removeFirstSeg a segs := fun x hx =>
      removeFirstSeg_mem_of_ne (fun hxa => hNotMem (by rw [← hxa]; exact hx))
        (hSub x (List.Mem.tail a hx))
    change w a + sumSegWeight w tl ≤ sumSegWeight w segs
    rw [← sumSegWeight_removeFirstSeg w a haIn]
    exact Nat.add_le_add_left (allDistinctSegs_subset_sum_le w hDistTl hTlSub) (w a)

private theorem sumSegWeight_dx_eq : ∀ ts : List RoutedTraceSeg, sumSegWeight segDxUm ts = listDxUm ts
  | [] => rfl
  | s :: ss => congrArg (segDxUm s + ·) (sumSegWeight_dx_eq ss)

private theorem sumSegWeight_dy_eq : ∀ ts : List RoutedTraceSeg, sumSegWeight segDyUm ts = listDyUm ts
  | [] => rfl
  | s :: ss => congrArg (segDyUm s + ·) (sumSegWeight_dy_eq ss)

/-- Orthogonal decomposition lemma: for any list of orthogonal segments (`y1 = y2 ∨ x1 = x2`),
    horizontal segments capture 100% of `Δx` wirelength, vertical segments capture 100% of `Δy`
    wirelength, and total Manhattan wirelength equals their exact disjoint sum (`0` axioms). -/
theorem orthogonal_segs_split_horiz_vert :
    ∀ (segs : List RoutedTraceSeg), (∀ s, s ∈ segs → IsOrthogonalSeg s) →
      listDxUm segs = listWirelengthUm (horizSegs segs) ∧
      listDyUm segs = listWirelengthUm (vertSegs segs) ∧
      listWirelengthUm segs = listWirelengthUm (horizSegs segs) + listWirelengthUm (vertSegs segs)
  | [], _ => ⟨rfl, rfl, rfl⟩
  | s :: ss, hOrth => by
    have hs : IsOrthogonalSeg s := hOrth s (List.Mem.head ss)
    have ⟨ihX, ihY, _⟩ :=
      orthogonal_segs_split_horiz_vert ss (fun t ht => hOrth t (List.Mem.tail s ht))
    unfold horizSegs vertSegs
    cases hEqY : (s.y1Um == s.y2Um) with
    | true =>
      have hy : s.y1Um = s.y2Um := of_decide_eq_true hEqY
      have hDyZ : segDyUm s = 0 := by unfold segDyUm; rw [hy]; exact int_sub_self_natAbs_zero s.y2Um
      have hLenEqDx : traceLengthUm s = segDxUm s := by
        change segDxUm s + segDyUm s = segDxUm s; rw [hDyZ, Nat.add_zero]
      have hX : segDxUm s + listDxUm ss = listWirelengthUm (s :: horizSegs ss) := by
        rw [listWirelengthUm_cons, hLenEqDx, ihX]
      have hY : segDyUm s + listDyUm ss = listWirelengthUm (vertSegs ss) := by
        rw [hDyZ, Nat.zero_add, ihY]
      refine ⟨by rw [if_pos rfl]; exact hX, by rw [if_pos rfl]; exact hY, ?_⟩
      rw [if_pos rfl, if_pos rfl, listWirelengthUm_eq_dx_add_dy (s :: ss)]
      change (segDxUm s + listDxUm ss) + (segDyUm s + listDyUm ss) = _
      rw [hX, hY]
    | false =>
      have hyNe : s.y1Um ≠ s.y2Um := fun h => by
        have ht : (s.y1Um == s.y2Um) = true := decide_eq_true h
        rw [ht] at hEqY; exact nomatch hEqY
      have hx : s.x1Um = s.x2Um := match hs with | .inl hy => absurd hy hyNe | .inr hx => hx
      have hDxZ : segDxUm s = 0 := by unfold segDxUm; rw [hx]; exact int_sub_self_natAbs_zero s.x2Um
      have hLenEqDy : traceLengthUm s = segDyUm s := by
        change segDxUm s + segDyUm s = segDyUm s; rw [hDxZ, Nat.zero_add]
      have hX : segDxUm s + listDxUm ss = listWirelengthUm (horizSegs ss) := by
        rw [hDxZ, Nat.zero_add, ihX]
      have hY : segDyUm s + listDyUm ss = listWirelengthUm (s :: vertSegs ss) := by
        rw [listWirelengthUm_cons, hLenEqDy, ihY]
      refine ⟨by rw [if_neg (fun h => nomatch h)]; exact hX,
              by rw [if_neg (fun h => nomatch h)]; exact hY, ?_⟩
      rw [if_neg (fun h => nomatch h), if_neg (fun h => nomatch h), listWirelengthUm_eq_dx_add_dy (s :: ss)]
      change (segDxUm s + listDxUm ss) + (segDyUm s + listDyUm ss) = _
      rw [hX, hY]

/-- **Theorem TKP-GEN26B (`spanning_tree_wirelength_ge_hpwl`)**:
    Zero-axiom Steiner / spanning-tree Half-Perimeter Wirelength (HPWL) lower bound:
    For ANY orthogonal routed net `segs` containing a simple `x`-spanning chain `(xMin, yA) ⇝ (xMax, yB)`
    and a simple `y`-spanning chain `(xC, yMin) ⇝ (xD, yMax)` (even when overlapping on shared segments):
    1. `listWirelengthUm segs = listWirelengthUm (horizSegs segs) + listWirelengthUm (vertSegs segs)`,
    2. `(xMax - xMin).natAbs ≤ listWirelengthUm (horizSegs segs)`,
    3. `(yMax - yMin).natAbs ≤ listWirelengthUm (vertSegs segs)`, AND
    4. `(xMax - xMin).natAbs + (yMax - yMin).natAbs ≤ listWirelengthUm segs`! -/
theorem spanning_tree_wirelength_ge_hpwl
    (segs xChain yChain : List RoutedTraceSeg)
    (xMin xMax yMin yMax yA yB xC xD : Int)
    (hOrth : ∀ s, s ∈ segs → IsOrthogonalSeg s)
    (hXDist : AllDistinctSegs xChain) (hXSub : ∀ s, s ∈ xChain → s ∈ segs)
    (hXChain : ContiguousSegChain (xMin, yA) (xMax, yB) xChain)
    (hYDist : AllDistinctSegs yChain) (hYSub : ∀ s, s ∈ yChain → s ∈ segs)
    (hYChain : ContiguousSegChain (xC, yMin) (xD, yMax) yChain) :
    listWirelengthUm segs = listWirelengthUm (horizSegs segs) + listWirelengthUm (vertSegs segs) ∧
    (xMax - xMin).natAbs ≤ listWirelengthUm (horizSegs segs) ∧
    (yMax - yMin).natAbs ≤ listWirelengthUm (vertSegs segs) ∧
    (xMax - xMin).natAbs + (yMax - yMin).natAbs ≤ listWirelengthUm segs := by
  have ⟨hSplitX, hSplitY, hSplitTot⟩ := orthogonal_segs_split_horiz_vert segs hOrth
  have hXSpan := (connected_orthogonal_chain_len_ge_span xMin yA xMax yB xChain hXChain).1
  have hYSpan := (connected_orthogonal_chain_len_ge_span xC yMin xD yMax yChain hYChain).2.1
  have hXLe : listDxUm xChain ≤ listDxUm segs := by
    rw [← sumSegWeight_dx_eq xChain, ← sumSegWeight_dx_eq segs]
    exact allDistinctSegs_subset_sum_le segDxUm hXDist hXSub
  have hYLe : listDyUm yChain ≤ listDyUm segs := by
    rw [← sumSegWeight_dy_eq yChain, ← sumSegWeight_dy_eq segs]
    exact allDistinctSegs_subset_sum_le segDyUm hYDist hYSub
  have hHBound : (xMax - xMin).natAbs ≤ listWirelengthUm (horizSegs segs) := by
    rw [← hSplitX]; exact Nat.le_trans hXSpan hXLe
  have hVBound : (yMax - yMin).natAbs ≤ listWirelengthUm (vertSegs segs) := by
    rw [← hSplitY]; exact Nat.le_trans hYSpan hYLe
  refine ⟨hSplitTot, hHBound, hVBound, ?_⟩
  rw [hSplitTot]; exact Nat.add_le_add hHBound hVBound

/-- Certified placement-and-routing wirelength metric morphism carrying exact wirelength, HPWL
    lower bound, via count, and constructive HPWL witness (`0` axioms). -/
structure PlacementMetricHom where
  totalWirelengthUm : Nat
  totalHpwlUm       : Nat
  viaCount          : Nat
  hWireGeHpwl       : totalHpwlUm ≤ totalWirelengthUm

/-- Lift ANY routed orthogonal net with `x`- and `y`-spanning chains into `PlacementMetricHom`. -/
def PlacementMetricHom.ofRoutedNet
    (segs xChain yChain : List RoutedTraceSeg)
    (xMin xMax yMin yMax yA yB xC xD : Int) (viaCnt : Nat)
    (hOrth : ∀ s, s ∈ segs → IsOrthogonalSeg s)
    (hXDist : AllDistinctSegs xChain) (hXSub : ∀ s, s ∈ xChain → s ∈ segs)
    (hXChain : ContiguousSegChain (xMin, yA) (xMax, yB) xChain)
    (hYDist : AllDistinctSegs yChain) (hYSub : ∀ s, s ∈ yChain → s ∈ segs)
    (hYChain : ContiguousSegChain (xC, yMin) (xD, yMax) yChain) :
    PlacementMetricHom where
  totalWirelengthUm := listWirelengthUm segs
  totalHpwlUm       := (xMax - xMin).natAbs + (yMax - yMin).natAbs
  viaCount          := viaCnt
  hWireGeHpwl       :=
    (spanning_tree_wirelength_ge_hpwl segs xChain yChain xMin xMax yMin yMax yA yB xC xD
      hOrth hXDist hXSub hXChain hYDist hYSub hYChain).2.2.2

/-- **Genuinely Non-Thin Placement-Metric Category (`PlacementMetricUCat`)**:
    One-object Setoid-enriched monoidal category carrying certified
    `(totalWirelengthUm, totalHpwlUm, viaCount)` triples with exact equality (`0` axioms). -/
def PlacementMetricUCat : UCategory.{0, 0} Unit where
  Hom         := fun _ _ => PlacementMetricHom
  equiv       := fun m1 m2 =>
    m1.totalWirelengthUm = m2.totalWirelengthUm ∧
    m1.totalHpwlUm = m2.totalHpwlUm ∧
    m1.viaCount = m2.viaCount
  id          := fun _ => ⟨0, 0, 0, Nat.le_refl 0⟩
  comp        := fun m1 m2 =>
    ⟨m1.totalWirelengthUm + m2.totalWirelengthUm,
     m1.totalHpwlUm + m2.totalHpwlUm,
     m1.viaCount + m2.viaCount,
     Nat.add_le_add m1.hWireGeHpwl m2.hWireGeHpwl⟩
  equiv_refl  := fun _ => ⟨rfl, rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩
  equiv_trans := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => ⟨h1.trans k1, h2.trans k2, h3.trans k3⟩
  comp_congr  := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ =>
    ⟨by dsimp only; rw [h1, k1], by dsimp only; rw [h2, k2], by dsimp only; rw [h3, k3]⟩
  id_comp     := fun m =>
    ⟨Nat.zero_add m.totalWirelengthUm, Nat.zero_add m.totalHpwlUm, Nat.zero_add m.viaCount⟩
  comp_id     := fun m =>
    ⟨Nat.add_zero m.totalWirelengthUm, Nat.add_zero m.totalHpwlUm, Nat.add_zero m.viaCount⟩
  assoc       := fun m1 m2 m3 =>
    ⟨Nat.add_assoc m1.totalWirelengthUm m2.totalWirelengthUm m3.totalWirelengthUm,
     Nat.add_assoc m1.totalHpwlUm m2.totalHpwlUm m3.totalHpwlUm,
     Nat.add_assoc m1.viaCount m2.viaCount m3.viaCount⟩

/-- Non-thin wirelength projection functor `PlacementMetricUCat ⥤ AdditiveNatMonoidUCat` (`0` axioms). -/
def placementWirelengthUFunctor : UFunctor PlacementMetricUCat AdditiveNatMonoidUCat where
  obj       := fun _ => ()
  map       := fun m => m.totalWirelengthUm
  map_congr := fun h => h.1
  map_id    := fun _ => rfl
  map_comp  := fun _ _ => rfl

/-- Non-thin HPWL projection functor `PlacementMetricUCat ⥤ AdditiveNatMonoidUCat` (`0` axioms). -/
def placementHpwlUFunctor : UFunctor PlacementMetricUCat AdditiveNatMonoidUCat where
  obj       := fun _ => ()
  map       := fun m => m.totalHpwlUm
  map_congr := fun h => h.2.1
  map_id    := fun _ => rfl
  map_comp  := fun _ _ => rfl

/-- **Theorem TKP-GEN26C (`placementMetricUCat_non_thin`)**:
    Constructive non-thinness of `PlacementMetricUCat` separating a compact `12 mm` (`12000 µm`)
    feedback-node placement from a stretched `55 mm` (`55000 µm`) placement (`0` axioms). -/
theorem placementMetricUCat_non_thin :
    ∃ (mCompact mStretched : PlacementMetricUCat.Hom () ()),
      placementWirelengthUFunctor.map mCompact = (12000 : Nat) ∧
      placementWirelengthUFunctor.map mStretched = (55000 : Nat) ∧
      Nat.lt (placementWirelengthUFunctor.map mCompact)
             (placementWirelengthUFunctor.map mStretched) ∧
      ¬ PlacementMetricUCat.equiv mCompact mStretched := by
  let mCompact : PlacementMetricUCat.Hom () () := ⟨12000, 10000, 2, by decide⟩
  let mStretched : PlacementMetricUCat.Hom () () := ⟨55000, 50000, 6, by decide⟩
  have hLt : Nat.lt (placementWirelengthUFunctor.map mCompact)
      (placementWirelengthUFunctor.map mStretched) := by
    change (12000 : Nat) < 55000; decide
  exact ⟨mCompact, mStretched, rfl, rfl, hLt, fun ⟨hW, _, _⟩ => Nat.ne_of_lt hLt hW⟩


/-! ## Part 2 (TKP-GEN27): 2D Excised-Plane Rayleigh Parallel-Conductance Functor -/

/-- Recursive series-parallel positive copper corridor network over arbitrary `[OrderedField F]`:
    `atomic r hr` (single `≥ 400 µm` strip of resistance `r > 0`), `series` (`R = R₁ + R₂`), and
    `parallel` (`G = G₁ + G₂`, `R = (R₁ R₂) / (R₁ + R₂)`). -/
inductive SeriesParallelCopperNet (F : Type u) [OrderedField F] where
  | atomic   (r : F) (hr : (0 : F) < r)
  | series   (n1 n2 : SeriesParallelCopperNet F)
  | parallel (n1 n2 : SeriesParallelCopperNet F)

/-- Effective series-parallel DC resistance `R(n) ∈ F` of a copper corridor network. -/
def effectiveRes {F : Type u} [OrderedField F] : SeriesParallelCopperNet F → F
  | .atomic r _     => r
  | .series n1 n2   => effectiveRes n1 + effectiveRes n2
  | .parallel n1 n2 => (effectiveRes n1 * effectiveRes n2) / (effectiveRes n1 + effectiveRes n2)

/-- Effective series-parallel DC conductance `G(n) ∈ F` (exact dual recursion). -/
def effectiveCond {F : Type u} [OrderedField F] : SeriesParallelCopperNet F → F
  | .atomic r _     => inv r
  | .series n1 n2   => (effectiveCond n1 * effectiveCond n2) / (effectiveCond n1 + effectiveCond n2)
  | .parallel n1 n2 => effectiveCond n1 + effectiveCond n2

/-- Every `SeriesParallelCopperNet F` has strictly positive effective resistance (`0` axioms). -/
theorem effectiveRes_pos {F : Type u} [OrderedField F] :
    ∀ n : SeriesParallelCopperNet F, (0 : F) < effectiveRes n
  | .atomic _ hr => hr
  | .series n1 n2 => add_pos (effectiveRes_pos n1) (effectiveRes_pos n2)
  | .parallel n1 n2 => by
    unfold effectiveRes; rw [div_eq_mul_inv]
    exact OrderedField.mul_pos
      (OrderedField.mul_pos (effectiveRes_pos n1) (effectiveRes_pos n2))
      (inv_pos (add_pos (effectiveRes_pos n1) (effectiveRes_pos n2)))

/-- Every `SeriesParallelCopperNet F` has strictly positive effective conductance (`0` axioms). -/
theorem effectiveCond_pos {F : Type u} [OrderedField F] :
    ∀ n : SeriesParallelCopperNet F, (0 : F) < effectiveCond n
  | .atomic _ hr => inv_pos hr
  | .series n1 n2 => by
    unfold effectiveCond; rw [div_eq_mul_inv]
    exact OrderedField.mul_pos
      (OrderedField.mul_pos (effectiveCond_pos n1) (effectiveCond_pos n2))
      (inv_pos (add_pos (effectiveCond_pos n1) (effectiveCond_pos n2)))
  | .parallel n1 n2 => add_pos (effectiveCond_pos n1) (effectiveCond_pos n2)

/-- **Exact Series-Parallel Conductance-Resistance Duality (`effectiveCond_eq_inv`)**:
    For EVERY `SeriesParallelCopperNet F` over ANY `[OrderedField F]`,
    `effectiveCond n * effectiveRes n = 1` (`0` axioms). -/
theorem effectiveCond_eq_inv {F : Type u} [OrderedField F] :
    ∀ n : SeriesParallelCopperNet F, effectiveCond n * effectiveRes n = 1
  | .atomic r hr => inv_mul_cancel (ne_of_gt hr)
  | .series n1 n2 => by
    unfold effectiveCond effectiveRes
    have ih1 := effectiveCond_eq_inv n1
    have ih2 := effectiveCond_eq_inv n2
    have hGPos := add_pos (effectiveCond_pos n1) (effectiveCond_pos n2)
    have hSum : (effectiveCond n1 + effectiveCond n2) * (effectiveRes n1 * effectiveRes n2) =
        effectiveRes n1 + effectiveRes n2 := by
      rw [NonOrderedField.right_distrib,
          ← mul_assoc (effectiveCond n1) (effectiveRes n1) (effectiveRes n2), ih1, one_mul,
          mul_comm (effectiveRes n1) (effectiveRes n2),
          ← mul_assoc (effectiveCond n2) (effectiveRes n2) (effectiveRes n1), ih2, one_mul, add_comm]
    have hProd : (effectiveCond n1 * effectiveCond n2) * (effectiveRes n1 * effectiveRes n2) = 1 := by
      rw [mul_assoc (effectiveCond n1) (effectiveCond n2), ← mul_assoc (effectiveCond n2) (effectiveRes n1),
          mul_comm (effectiveCond n2) (effectiveRes n1), mul_assoc (effectiveRes n1), ih2, mul_one, ih1]
    rw [div_eq_mul_inv, ← hSum,
        mul_assoc (effectiveCond n1 * effectiveCond n2) (inv (effectiveCond n1 + effectiveCond n2)),
        ← mul_assoc (inv (effectiveCond n1 + effectiveCond n2)) (effectiveCond n1 + effectiveCond n2),
        inv_mul_cancel (ne_of_gt hGPos), one_mul, hProd]
  | .parallel n1 n2 => by
    unfold effectiveCond effectiveRes
    have ih1 := effectiveCond_eq_inv n1
    have ih2 := effectiveCond_eq_inv n2
    have hRPos := add_pos (effectiveRes_pos n1) (effectiveRes_pos n2)
    have hSum : (effectiveCond n1 + effectiveCond n2) * (effectiveRes n1 * effectiveRes n2) =
        effectiveRes n1 + effectiveRes n2 := by
      rw [NonOrderedField.right_distrib,
          ← mul_assoc (effectiveCond n1) (effectiveRes n1) (effectiveRes n2), ih1, one_mul,
          mul_comm (effectiveRes n1) (effectiveRes n2),
          ← mul_assoc (effectiveCond n2) (effectiveRes n2) (effectiveRes n1), ih2, one_mul, add_comm]
    rw [div_eq_mul_inv, ← mul_assoc, hSum, mul_inv_cancel (ne_of_gt hRPos)]

/-- Nonnegative conductance morphism `G ∈ F_{≥0}` over arbitrary `[OrderedField F]`. -/
structure NonnegConductanceHom (F : Type u) [OrderedField F] where
  cond    : F
  hNonneg : (0 : F) ≤ cond

/-- **Genuinely Non-Thin Conductance Monoid Category (`ConductanceMonoidUCat F`)**:
    Delooping of `(F_{≥0}, +, 0)` with exact equality `g1.cond = g2.cond` (`0` axioms). -/
def ConductanceMonoidUCat (F : Type u) [OrderedField F] : UCategory.{0, u} Unit where
  Hom         := fun _ _ => NonnegConductanceHom F
  equiv       := fun g1 g2 => g1.cond = g2.cond
  id          := fun _ => ⟨0, le_refl 0⟩
  comp        := fun g1 g2 => ⟨g1.cond + g2.cond, add_nonneg g1.hNonneg g2.hNonneg⟩
  equiv_refl  := fun _ => rfl
  equiv_symm  := fun h => h.symm
  equiv_trans := fun h1 h2 => h1.trans h2
  comp_congr  := fun h1 h2 => by dsimp only; rw [h1, h2]
  id_comp     := fun g => zero_add g.cond
  comp_id     := fun g => add_zero g.cond
  assoc       := fun g1 g2 g3 => add_assoc g1.cond g2.cond g3.cond

/-- Constructive non-thinness of `ConductanceMonoidUCat F`: `0 ≠ 1` (`0` axioms). -/
theorem conductanceMonoidUCat_non_thin {F : Type u} [OrderedField F] :
    ∃ (g0 g1 : (ConductanceMonoidUCat F).Hom () ()),
      ¬ (ConductanceMonoidUCat F).equiv g0 g1 :=
  ⟨(ConductanceMonoidUCat F).id (), ⟨1, le_of_lt OrderedField.zero_lt_one⟩,
   fun h => NonOrderedField.zero_ne_one h⟩

/-- Interior-disjoint parallel superposition on optional copper networks (`none` = open circuit). -/
def parallelSuperposeNet {F : Type u} [OrderedField F] :
    Option (SeriesParallelCopperNet F) → Option (SeriesParallelCopperNet F) →
    Option (SeriesParallelCopperNet F)
  | none, x => x
  | x, none => x
  | some n1, some n2 => some (.parallel n1 n2)

/-- Effective conductance of an optional copper network (`0` for open circuit `none`). -/
def optNetCond {F : Type u} [OrderedField F] : Option (SeriesParallelCopperNet F) → F
  | none => 0
  | some n => effectiveCond n

private theorem optNetCond_nonneg {F : Type u} [OrderedField F] :
    ∀ x : Option (SeriesParallelCopperNet F), (0 : F) ≤ optNetCond x
  | none => le_refl 0
  | some n => le_of_lt (effectiveCond_pos n)

private theorem optNetCond_parallelSuperpose {F : Type u} [OrderedField F]
    (x y : Option (SeriesParallelCopperNet F)) :
    optNetCond (parallelSuperposeNet x y) = optNetCond x + optNetCond y := by
  cases x with
  | none => cases y with | none => exact (zero_add (0 : F)).symm | some n2 => exact (zero_add (effectiveCond n2)).symm
  | some n1 => cases y with | none => exact (add_zero (effectiveCond n1)).symm | some _ => rfl

/-- **Genuinely Non-Thin Parallel Copper Network Category (`ParallelCopperNetworkUCat F`)**:
    Morphisms are optional `SeriesParallelCopperNet F` networks composed by parallel superposition
    `∥` and quotiented by exact effective conductance equality (`0` axioms). -/
def ParallelCopperNetworkUCat (F : Type u) [OrderedField F] : UCategory.{0, u} Unit where
  Hom         := fun _ _ => Option (SeriesParallelCopperNet F)
  equiv       := fun x y => optNetCond x = optNetCond y
  id          := fun _ => none
  comp        := parallelSuperposeNet
  equiv_refl  := fun _ => rfl
  equiv_symm  := fun h => h.symm
  equiv_trans := fun h1 h2 => h1.trans h2
  comp_congr  := fun hx hy => by
    dsimp only; rw [optNetCond_parallelSuperpose, optNetCond_parallelSuperpose, hx, hy]
  id_comp     := fun x => by dsimp only; rw [optNetCond_parallelSuperpose]; exact zero_add _
  comp_id     := fun x => by dsimp only; rw [optNetCond_parallelSuperpose]; exact add_zero _
  assoc       := fun x y z => by
    dsimp only
    rw [optNetCond_parallelSuperpose, optNetCond_parallelSuperpose,
        optNetCond_parallelSuperpose, optNetCond_parallelSuperpose]
    exact add_assoc (optNetCond x) (optNetCond y) (optNetCond z)

/-- Constructive non-thinness of `ParallelCopperNetworkUCat F`: single strip (`G = 1`) vs.
    two parallel strips (`G = 2`) (`0` axioms). -/
theorem parallelCopperNetworkUCat_non_thin {F : Type u} [OrderedField F] :
    ∃ (nSingle nDouble : (ParallelCopperNetworkUCat F).Hom () ()),
      ¬ (ParallelCopperNetworkUCat F).equiv nSingle nDouble := by
  let unitStrip : SeriesParallelCopperNet F := .atomic 1 OrderedField.zero_lt_one
  refine ⟨some unitStrip, some (.parallel unitStrip unitStrip), fun hEq => ?_⟩
  have hInv1 : inv (1 : F) = 1 := by
    have h := mul_inv_cancel (a := (1 : F)) (ne_of_gt OrderedField.zero_lt_one)
    rw [one_mul] at h; exact h
  have h1Eq2 : (1 : F) = 1 + 1 := by
    change inv (1 : F) = inv (1 : F) + inv (1 : F) at hEq
    rw [hInv1] at hEq; exact hEq
  have h1Lt2 : (1 : F) < 1 + 1 := by
    have h := OrderedField.add_lt_add_left OrderedField.zero_lt_one (1 : F)
    change (1 : F) + 0 < 1 + 1 at h; rw [add_zero] at h; exact h
  rw [← h1Eq2] at h1Lt2; exact OrderedField.lt_irrefl (1 : F) h1Lt2

/-- **Non-Thin Rayleigh Parallel-Conductance Functor (`parallelConductanceUFunctor F`)**:
    Maps parallel copper networks to additive conductances with `G(n₁ ∥ n₂) = G(n₁) + G(n₂)` (`0` axioms). -/
def parallelConductanceUFunctor (F : Type u) [OrderedField F] :
    UFunctor (ParallelCopperNetworkUCat F) (ConductanceMonoidUCat F) where
  obj       := fun _ => ()
  map       := fun x => ⟨optNetCond x, optNetCond_nonneg x⟩
  map_congr := fun h => h
  map_id    := fun _ => rfl
  map_comp  := fun x y => optNetCond_parallelSuperpose x y

/-- **Theorem TKP-GEN27A (`rayleigh_parallel_corridor_strict_impedance_drop`)**:
    Zero-axiom Rayleigh parallel monotonicity and strict ground-impedance drop over ANY
    `[OrderedField F]`: for ANY `R1 > 0, R2 > 0`, letting `Rpar := (R1 * R2) / (R1 + R2)`:
    1. `0 < Rpar`, 2. `Rpar < R1 ∧ Rpar < R2`,
    3. `(R1 ≤ R2 → Rpar + Rpar ≤ R2 ∧ Rpar < R1) ∧ (R2 ≤ R1 → Rpar + Rpar ≤ R1 ∧ Rpar < R2)`,
    4. `Rpar + Rpar ≤ R1 ∨ Rpar + Rpar ≤ R2`! -/
theorem rayleigh_parallel_corridor_strict_impedance_drop
    {F : Type u} [OrderedField F]
    (R1 R2 : F) (hR1 : (0 : F) < R1) (hR2 : (0 : F) < R2) :
    let Rpar := (R1 * R2) / (R1 + R2)
    (0 : F) < Rpar ∧ (Rpar < R1 ∧ Rpar < R2) ∧
    ((R1 ≤ R2 → Rpar + Rpar ≤ R2 ∧ Rpar < R1) ∧
     (R2 ≤ R1 → Rpar + Rpar ≤ R1 ∧ Rpar < R2)) ∧
    (Rpar + Rpar ≤ R1 ∨ Rpar + Rpar ≤ R2) := by
  intro Rpar
  have hSumPos : (0 : F) < R1 + R2 := add_pos hR1 hR2
  have hSumNe : R1 + R2 ≠ 0 := ne_of_gt hSumPos
  have hInvPos : (0 : F) < inv (R1 + R2) := inv_pos hSumPos
  have hParPos : (0 : F) < Rpar := by
    dsimp only [Rpar]; rw [div_eq_mul_inv]
    exact OrderedField.mul_pos (OrderedField.mul_pos hR1 hR2) hInvPos
  have hLt1 : Rpar < R1 := by
    have hNum : R1 * R2 < R1 * (R1 + R2) := by
      have hAdd := OrderedField.add_lt_add_left (OrderedField.mul_pos hR1 hR1) (R1 * R2)
      change R1 * R2 + 0 < R1 * R2 + R1 * R1 at hAdd
      rw [add_zero, add_comm (R1 * R2) (R1 * R1), ← mul_add] at hAdd; exact hAdd
    have hScaled := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hNum hInvPos
    rw [mul_assoc R1 (R1 + R2) (inv (R1 + R2)), mul_inv_cancel hSumNe, mul_one, ← div_eq_mul_inv] at hScaled
    exact hScaled
  have hLt2 : Rpar < R2 := by
    have hNum : R1 * R2 < R2 * (R1 + R2) := by
      have hAdd := OrderedField.add_lt_add_left (OrderedField.mul_pos hR2 hR2) (R2 * R1)
      change R2 * R1 + 0 < R2 * R1 + R2 * R2 at hAdd
      rw [add_zero, ← mul_add, mul_comm R2 R1] at hAdd; exact hAdd
    have hScaled := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hNum hInvPos
    rw [mul_assoc R2 (R1 + R2) (inv (R1 + R2)), mul_inv_cancel hSumNe, mul_one, ← div_eq_mul_inv] at hScaled
    exact hScaled
  have hDoubleAdd : Rpar + Rpar = ((R1 + R1) * R2) * inv (R1 + R2) := by
    dsimp only [Rpar]
    rw [div_eq_mul_inv, ← NonOrderedField.right_distrib, ← NonOrderedField.right_distrib]
  have hDoubleAddSymm : Rpar + Rpar = (R1 * (R2 + R2)) * inv (R1 + R2) := by
    dsimp only [Rpar]
    rw [div_eq_mul_inv, ← NonOrderedField.right_distrib, ← mul_add]
  have hHalf12 : R1 ≤ R2 → Rpar + Rpar ≤ R2 ∧ Rpar < R1 := fun h12 => by
    refine ⟨?_, hLt1⟩; rw [hDoubleAdd]
    have hMul1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right
      (_root_.AxiomaticCircuits.hyst_add_le_add (le_refl R1) h12) (le_of_lt hR2)
    have hMul2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hMul1 (le_of_lt hInvPos)
    rw [mul_comm (R1 + R2) R2, mul_assoc R2 (R1 + R2), mul_inv_cancel hSumNe, mul_one] at hMul2
    exact hMul2
  have hHalf21 : R2 ≤ R1 → Rpar + Rpar ≤ R1 ∧ Rpar < R2 := fun h21 => by
    refine ⟨?_, hLt2⟩; rw [hDoubleAddSymm]
    have hMul1 := _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt hR1)
      (_root_.AxiomaticCircuits.hyst_add_le_add h21 (le_refl R2))
    have hMul2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hMul1 (le_of_lt hInvPos)
    rw [mul_assoc R1 (R1 + R2), mul_inv_cancel hSumNe, mul_one] at hMul2
    exact hMul2
  have hOr : Rpar + Rpar ≤ R1 ∨ Rpar + Rpar ≤ R2 := by
    cases OrderedField.lt_trichotomy R1 R2 with
    | inl hlt => exact Or.inr (hHalf12 (le_of_lt hlt)).1
    | inr hrest =>
      cases hrest with
      | inl heq => exact Or.inr (hHalf12 (heq ▸ le_refl R1)).1
      | inr hgt => exact Or.inl (hHalf21 (le_of_lt hgt)).1
  exact ⟨hParPos, ⟨hLt1, hLt2⟩, ⟨hHalf12, hHalf21⟩, hOr⟩

/-- Exact integer ceiling of harmonic parallel resistance (µΩ):
    `⌈(r1 * r2) / (r1 + r2)⌉ = (r1 * r2 + r1 + r2 - 1) / (r1 + r2)`. -/
def natParallelResUohm (r1 r2 : Nat) : Nat := (r1 * r2 + r1 + r2 - 1) / (r1 + r2)

private theorem nat_mul_ceil_div_ge (p d : Nat) (hd : 1 ≤ d) : p ≤ d * ((p + d - 1) / d) := by
  have hDivMod : ∀ n : Nat, d * (n / d) + n % d = n := by
    intro n
    have hFuel : ∀ fuel m : Nat, m ≤ fuel → d * (m / d) + m % d = m := by
      intro fuel; induction fuel with
      | zero =>
        intro m hm; have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0
        rw [Nat.div_eq, Nat.mod_eq]
        cases d with
        | zero => rw [if_neg (fun h => nomatch h.1), if_neg (fun h => nomatch h.1)]
        | succ d0 => rw [if_neg (fun h => nomatch h.2), if_neg (fun h => nomatch h.2), Nat.mul_zero, Nat.zero_add]
      | succ f ih =>
        intro m hm; rw [Nat.div_eq, Nat.mod_eq]
        cases d with
        | zero => rw [if_neg (fun h => nomatch h.1), if_neg (fun h => nomatch h.1), Nat.mul_zero, Nat.zero_add]
        | succ d0 =>
          cases Nat.decLe (d0 + 1) m with
          | isTrue hle =>
            have hCond : 0 < d0 + 1 ∧ d0 + 1 ≤ m := ⟨Nat.zero_lt_succ d0, hle⟩
            rw [if_pos hCond, if_pos hCond]
            have hLtM : m - (d0 + 1) < m := Nat.sub_lt (Nat.le_trans (Nat.zero_lt_succ d0) hle) (Nat.zero_lt_succ d0)
            have hRec := ih (m - (d0 + 1)) (Nat.le_of_lt_succ (Nat.le_trans hLtM hm))
            rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (d0 + 1) ((m - (d0 + 1)) % (d0 + 1)),
                ← Nat.add_assoc, hRec, _root_.AxiomaticCircuits.nat_sub_add_cancel hle]
          | isFalse hno =>
            have hNCond : ¬ (0 < d0 + 1 ∧ d0 + 1 ≤ m) := fun h => hno h.2
            rw [if_neg hNCond, if_neg hNCond, Nat.mul_zero, Nat.zero_add]
    exact hFuel n n (Nat.le_refl n)
  have hModLt : (p + d - 1) % d < d := Nat.mod_lt (p + d - 1) hd
  have hModLe : (p + d - 1) % d ≤ d - 1 := by
    cases d with | zero => exact nomatch hd | succ _ => exact Nat.le_of_lt_succ hModLt
  have hSubAdd : p + (d - 1) = p + d - 1 := by
    cases d with | zero => exact nomatch hd | succ d0 => rw [Nat.succ_sub_one, Nat.add_succ p d0, Nat.succ_sub_one]
  exact nat_le_of_add_le_add_right (calc
    p + (p + d - 1) % d ≤ p + (d - 1) := Nat.add_le_add_left hModLe p
    _ = p + d - 1 := hSubAdd
    _ = d * ((p + d - 1) / d) + (p + d - 1) % d := (hDivMod (p + d - 1)).symm)

/-- **Theorem TKP-GEN27B (`natParallelResUohm_bounds_orderedField_harmonic`)**:
    Exact integer-to-continuum parallel-impedance ceiling bridge (`0` axioms): for ANY `r1 ≥ 1, r2 ≥ 1`
    and ANY `[OrderedField F]`, `natParallelResUohm r1 r2` rigorously upper-bounds `(r1 * r2) / (r1 + r2)`
    and stays strictly within `< 1 µΩ`! -/
theorem natParallelResUohm_bounds_orderedField_harmonic
    {F : Type u} [OrderedField F]
    (r1 r2 : Nat) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) :
    let cast := fun n : Nat => _root_.AxiomaticCircuits.smc_natCastField (F := F) n
    (0 : F) < (cast r1 * cast r2) / (cast r1 + cast r2) ∧
    (cast r1 * cast r2) / (cast r1 + cast r2) ≤ cast (natParallelResUohm r1 r2) ∧
    cast (natParallelResUohm r1 r2) < (cast r1 * cast r2) / (cast r1 + cast r2) + 1 := by
  intro cast
  have hCastAdd : ∀ a b : Nat, cast (a + b) = cast a + cast b := by
    intro a b; induction b with
    | zero => rw [Nat.add_zero]; exact (add_zero (cast a)).symm
    | succ b0 ih => rw [Nat.add_succ]; change cast (a + b0) + 1 = cast a + (cast b0 + 1); rw [ih, add_assoc]
  have hCastMul : ∀ a b : Nat, cast (a * b) = cast a * cast b := by
    intro a b; induction b with
    | zero => rw [Nat.mul_zero]; exact (mul_zero (cast a)).symm
    | succ b0 ih => rw [Nat.mul_succ, hCastAdd, ih]; change cast a * cast b0 + cast a = cast a * (cast b0 + 1); rw [mul_add, mul_one]
  have hCastLe : ∀ {m n : Nat}, m ≤ n → cast m ≤ cast n := by
    intro m n h
    have hSub : ∀ a d : Nat, cast a ≤ cast (a + d) := by
      intro a d; induction d with
      | zero => rw [Nat.add_zero]; exact le_refl _
      | succ d0 ih =>
        rw [Nat.add_succ]; change cast a ≤ cast (a + d0) + 1
        have hStep : cast (a + d0) + (0 : F) ≤ cast (a + d0) + 1 :=
          _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (cast (a + d0))) (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at hStep; exact _root_.AxiomaticCircuits.hyst_le_trans ih hStep
    have hEq : m + (n - m) = n := by
      clear hSub; induction m generalizing n with
      | zero => rw [Nat.sub_zero, Nat.zero_add]
      | succ _ ih => cases n with | zero => exact nomatch h | succ _ => rw [Nat.succ_sub_succ, Nat.succ_add]; exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))
    rw [← hEq]; exact hSub m (n - m)
  have hCastLt : ∀ {m n : Nat}, m + 1 ≤ n → cast m < cast n := fun {m n} h => by
    have h1 : cast m < cast (m + 1) := by
      have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (cast m)
      change cast m + (0 : F) < cast m + 1 at h0; rw [add_zero] at h0; exact h0
    cases (OrderedField.le_def _ _).1 (hCastLe h) with
    | inl hlt => exact OrderedField.lt_trans h1 hlt
    | inr heq => exact heq ▸ h1
  have hdGe1 : 1 ≤ r1 + r2 := Nat.le_trans hr1 (Nat.le_add_right r1 r2)
  have hSumPos : (0 : F) < cast r1 + cast r2 := by
    rw [← hCastAdd r1 r2]; exact hCastLt (m := 0) (n := r1 + r2) hdGe1
  have hSumNe : cast r1 + cast r2 ≠ 0 := ne_of_gt hSumPos
  have hInvPos : (0 : F) < inv (cast r1 + cast r2) := inv_pos hSumPos
  have hNatUpper : r1 * r2 ≤ (r1 + r2) * natParallelResUohm r1 r2 := by
    unfold natParallelResUohm; rw [Nat.add_assoc (r1 * r2) r1 r2]
    exact nat_mul_ceil_div_ge (r1 * r2) (r1 + r2) hdGe1
  have hUpper : (cast r1 * cast r2) / (cast r1 + cast r2) ≤ cast (natParallelResUohm r1 r2) := by
    have hFLe : cast (r1 * r2) ≤ cast ((r1 + r2) * natParallelResUohm r1 r2) := hCastLe hNatUpper
    rw [hCastMul r1 r2, hCastMul (r1 + r2), hCastAdd r1 r2] at hFLe
    have hScaled := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hFLe (le_of_lt hInvPos)
    rw [← div_eq_mul_inv, mul_comm (cast r1 + cast r2), mul_assoc, mul_inv_cancel hSumNe, mul_one] at hScaled
    exact hScaled
  have hNatTight : (r1 + r2) * natParallelResUohm r1 r2 + 1 ≤ r1 * r2 + (r1 + r2) := by
    unfold natParallelResUohm; rw [Nat.add_assoc (r1 * r2) r1 r2]
    have hDivMod : ∀ n d : Nat, d * (n / d) + n % d = n := by
      intro n d
      have hFuel : ∀ fuel m : Nat, m ≤ fuel → d * (m / d) + m % d = m := by
        intro fuel; induction fuel with
        | zero =>
          intro m hm; have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0
          rw [Nat.div_eq, Nat.mod_eq]
          cases d with
          | zero => rw [if_neg (fun h => nomatch h.1), if_neg (fun h => nomatch h.1)]
          | succ d0 => rw [if_neg (fun h => nomatch h.2), if_neg (fun h => nomatch h.2), Nat.mul_zero, Nat.zero_add]
        | succ f ih =>
          intro m hm; rw [Nat.div_eq, Nat.mod_eq]
          cases d with
          | zero => rw [if_neg (fun h => nomatch h.1), if_neg (fun h => nomatch h.1), Nat.mul_zero, Nat.zero_add]
          | succ d0 =>
            cases Nat.decLe (d0 + 1) m with
            | isTrue hle =>
              have hCond : 0 < d0 + 1 ∧ d0 + 1 ≤ m := ⟨Nat.zero_lt_succ d0, hle⟩
              rw [if_pos hCond, if_pos hCond]
              have hLtM : m - (d0 + 1) < m := Nat.sub_lt (Nat.le_trans (Nat.zero_lt_succ d0) hle) (Nat.zero_lt_succ d0)
              have hRec := ih (m - (d0 + 1)) (Nat.le_of_lt_succ (Nat.le_trans hLtM hm))
              rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (d0 + 1) ((m - (d0 + 1)) % (d0 + 1)),
                  ← Nat.add_assoc, hRec, _root_.AxiomaticCircuits.nat_sub_add_cancel hle]
            | isFalse hno =>
              have hNCond : ¬ (0 < d0 + 1 ∧ d0 + 1 ≤ m) := fun h => hno h.2
              rw [if_neg hNCond, if_neg hNCond, Nat.mul_zero, Nat.zero_add]
      exact hFuel n n (Nat.le_refl n)
    have hDivLe : (r1 + r2) * ((r1 * r2 + (r1 + r2) - 1) / (r1 + r2)) ≤ r1 * r2 + (r1 + r2) - 1 :=
      calc (r1 + r2) * ((r1 * r2 + (r1 + r2) - 1) / (r1 + r2))
        _ ≤ (r1 + r2) * ((r1 * r2 + (r1 + r2) - 1) / (r1 + r2)) + (r1 * r2 + (r1 + r2) - 1) % (r1 + r2) :=
            Nat.le_add_right _ _
        _ = r1 * r2 + (r1 + r2) - 1 := hDivMod _ _
    have hSub1 : (r1 * r2 + (r1 + r2) - 1) + 1 = r1 * r2 + (r1 + r2) := by
      cases hSum : r1 + r2 with
      | zero => rw [hSum] at hdGe1; exact nomatch hdGe1
      | succ d0 => rw [Nat.add_succ (r1 * r2) d0, Nat.succ_sub_one]
    rw [← hSub1]; exact Nat.add_le_add_right hDivLe 1
  have hTight : cast (natParallelResUohm r1 r2) < (cast r1 * cast r2) / (cast r1 + cast r2) + 1 := by
    have hFLt : cast ((r1 + r2) * natParallelResUohm r1 r2) < cast (r1 * r2 + (r1 + r2)) := hCastLt hNatTight
    rw [hCastMul (r1 + r2), hCastAdd (r1 * r2), hCastMul r1 r2, hCastAdd r1 r2] at hFLt
    have hScaled := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hFLt hInvPos
    rw [mul_comm (cast r1 + cast r2), mul_assoc, mul_inv_cancel hSumNe, mul_one,
        NonOrderedField.right_distrib, ← div_eq_mul_inv, mul_inv_cancel hSumNe] at hScaled
    exact hScaled
  have hParPos : (0 : F) < (cast r1 * cast r2) / (cast r1 + cast r2) := by
    rw [div_eq_mul_inv]
    exact OrderedField.mul_pos
      (OrderedField.mul_pos (hCastLt (m := 0) (n := r1) hr1) (hCastLt (m := 0) (n := r2) hr2))
      hInvPos
  exact ⟨hParPos, hUpper, hTight⟩


/-! ## Part 3 (TKP-GEN28): Universal Arbitrary-Netlist Port-Graph Category & Tellegen Passivity -/

/-- Passive linear time-invariant RLC branch over arbitrary `[OrderedField F]`:
    `resistor r hr` (`Z = r`), `inductor omegaL` (`Z = j ωL`), `capacitor invOmegaC` (`Z = -j/(ωC)`). -/
inductive PassiveBranch (F : Type u) [OrderedField F] where
  | resistor  (r : F) (hr : (0 : F) ≤ r)
  | inductor  (omegaL : F)
  | capacitor (invOmegaC : F)

/-- Complex impedance `Z_k ∈ ComplexExt F` of a passive `R/L/C` branch. -/
def PassiveBranch.impedance {F : Type u} [OrderedField F] : PassiveBranch F → ComplexExt F
  | .resistor r _        => ⟨r, 0⟩
  | .inductor omegaL     => ⟨0, omegaL⟩
  | .capacitor invOmegaC => ⟨0, -invOmegaC⟩

/-- Complex branch voltage `V_k = Z_k * I_k` for arbitrary complex branch current `I_k`. -/
def branchVoltage {F : Type u} [OrderedField F] (b : PassiveBranch F) (I : ComplexExt F) :
    ComplexExt F := b.impedance * I

/-- Complex active (real) power dissipated in branch `b`: `P_k = Re(V_k * conj(I_k))`. -/
def branchActivePower {F : Type u} [OrderedField F] (b : PassiveBranch F) (I : ComplexExt F) : F :=
  (branchVoltage b I * ComplexExt.conj I).re

/-- Purely resistive Joule power `R_k * ‖I_k‖²` (exact `0` for inductors and capacitors). -/
def branchResistivePower {F : Type u} [OrderedField F] (b : PassiveBranch F) (I : ComplexExt F) : F :=
  match b with | .resistor r _ => r * ComplexExt.normSq I | .inductor _ => 0 | .capacitor _ => 0

/-- Total Tellegen active power `∑_k Re(V_k * conj(I_k))` across an arbitrary passive branch list. -/
def networkActivePower {F : Type u} [OrderedField F] :
    List (PassiveBranch F × ComplexExt F) → F
  | [] => 0
  | (b, I) :: rest => branchActivePower b I + networkActivePower rest

/-- Total resistive Joule dissipation `∑_{k ∈ R} R_k * ‖I_k‖²` across an arbitrary branch list. -/
def networkResistivePower {F : Type u} [OrderedField F] :
    List (PassiveBranch F × ComplexExt F) → F
  | [] => 0
  | (b, I) :: rest => branchResistivePower b I + networkResistivePower rest

private theorem complex_impedance_activePower_eq_re_mul_normSq
    {F : Type u} [OrderedField F] (Z I : ComplexExt F) :
    ((Z * I) * ComplexExt.conj I).re = Z.re * ComplexExt.normSq I := by
  change (Z.re * I.re - Z.im * I.im) * I.re - (Z.re * I.im + Z.im * I.re) * (-I.im) =
    Z.re * (I.re * I.re + I.im * I.im)
  rw [sub_eq_add_neg (Z.re * I.re) (Z.im * I.im), sub_eq_add_neg,
      _root_.AxiomaticCircuits.shared_614_mul_neg (Z.re * I.im + Z.im * I.re) I.im, neg_neg,
      NonOrderedField.right_distrib, NonOrderedField.right_distrib,
      _root_.AxiomaticCircuits.shared_828_neg_mul,
      mul_assoc Z.re I.re I.re, mul_assoc Z.im I.im I.re,
      mul_assoc Z.re I.im I.im, mul_assoc Z.im I.re I.im, mul_comm I.im I.re,
      add_assoc (Z.re * (I.re * I.re)) (-(Z.im * (I.re * I.im))),
      ← add_assoc (-(Z.im * (I.re * I.im))) (Z.re * (I.im * I.im)) (Z.im * (I.re * I.im)),
      add_comm (-(Z.im * (I.re * I.im))) (Z.re * (I.im * I.im)),
      add_assoc (Z.re * (I.im * I.im)) (-(Z.im * (I.re * I.im))) (Z.im * (I.re * I.im)),
      neg_add_cancel, add_zero, ← mul_add]

private theorem complexExt_normSq_pos_of_ne_zero {F : Type u} [OrderedField F]
    (I : ComplexExt F) (hNe : I ≠ ComplexExt.zero) : (0 : F) < ComplexExt.normSq I := by
  have hSqPosOfNe : ∀ x : F, x ≠ 0 → (0 : F) < x * x := fun x hx => by
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hNegPos : (0 : F) < -x := by
        have h := OrderedField.add_lt_add_left hlt (-x)
        rw [neg_add_cancel, add_zero] at h; exact h
      have hProd := OrderedField.mul_pos hNegPos hNegPos
      rw [_root_.AxiomaticCircuits.shared_828_neg_mul, _root_.AxiomaticCircuits.shared_614_mul_neg, neg_neg] at hProd
      exact hProd
    | inr hrest => cases hrest with | inl heq => exact absurd heq hx | inr hgt => exact OrderedField.mul_pos hgt hgt
  have hAddPosL : ∀ {a b : F}, (0 : F) < a → (0 : F) ≤ b → (0 : F) < a + b := fun {a b} ha hb =>
    match (OrderedField.le_def 0 b).1 hb with | .inl hlt => add_pos ha hlt | .inr heq => by rw [← heq, add_zero]; exact ha
  unfold ComplexExt.normSq AxiomaticCircuits.sq
  cases OrderedField.lt_trichotomy I.re 0 with
  | inl hlt => exact hAddPosL (hSqPosOfNe I.re (fun h => OrderedField.lt_irrefl 0 (h ▸ hlt))) (_root_.AxiomaticCircuits.sq_nonneg I.im)
  | inr hrest =>
    cases hrest with
    | inr hReGt => exact hAddPosL (OrderedField.mul_pos hReGt hReGt) (_root_.AxiomaticCircuits.sq_nonneg I.im)
    | inl hRe0 =>
      rw [add_comm]
      cases OrderedField.lt_trichotomy I.im 0 with
      | inl hImLt => exact hAddPosL (hSqPosOfNe I.im (fun h => OrderedField.lt_irrefl 0 (h ▸ hImLt))) (_root_.AxiomaticCircuits.sq_nonneg I.re)
      | inr hImRest =>
        cases hImRest with
        | inl hIm0 => exact absurd (ComplexExt.ext hRe0 hIm0) hNe
        | inr hImGt => exact hAddPosL (OrderedField.mul_pos hImGt hImGt) (_root_.AxiomaticCircuits.sq_nonneg I.re)

private theorem branchActivePower_eq_resistive {F : Type u} [OrderedField F]
    (b : PassiveBranch F) (I : ComplexExt F) : branchActivePower b I = branchResistivePower b I := by
  unfold branchActivePower branchVoltage
  rw [complex_impedance_activePower_eq_re_mul_normSq]
  cases b with
  | resistor _ _ => rfl
  | inductor _ => exact zero_mul (ComplexExt.normSq I)
  | capacitor _ => exact zero_mul (ComplexExt.normSq I)

private theorem branchActivePower_nonneg {F : Type u} [OrderedField F]
    (b : PassiveBranch F) (I : ComplexExt F) : (0 : F) ≤ branchActivePower b I := by
  rw [branchActivePower_eq_resistive]
  cases b with
  | resistor _ hr => exact mul_nonneg hr (add_nonneg (_root_.AxiomaticCircuits.sq_nonneg I.re) (_root_.AxiomaticCircuits.sq_nonneg I.im))
  | inductor _ => exact le_refl 0
  | capacitor _ => exact le_refl 0

/-- **Theorem TKP-GEN28A (`passive_network_tellegen_real_power_nonneg`)**:
    Zero-axiom universal Tellegen passive-network power theorem over ANY `[OrderedField F]` and
    `ComplexExt F`: for ANY finite list of passive `R/L/C` branches with arbitrary complex branch
    currents `bs`:
    1. `networkActivePower bs = networkResistivePower bs` (L/C contribute exact `0` real power),
    2. `(0 : F) ≤ networkActivePower bs`,
    3. `∀ bs2, networkActivePower (bs ++ bs2) = networkActivePower bs + networkActivePower bs2`,
    4. Strict dissipation `(0 : F) < networkActivePower bs` whenever any positive resistor carries
       nonzero current! -/
theorem passive_network_tellegen_real_power_nonneg
    {F : Type u} [OrderedField F]
    (bs : List (PassiveBranch F × ComplexExt F)) :
    networkActivePower bs = networkResistivePower bs ∧
    (0 : F) ≤ networkActivePower bs ∧
    (∀ bs2 : List (PassiveBranch F × ComplexExt F),
      networkActivePower (bs ++ bs2) = networkActivePower bs + networkActivePower bs2) ∧
    (∀ (r : F) (hr : (0 : F) ≤ r) (I : ComplexExt F),
      (PassiveBranch.resistor r hr, I) ∈ bs → (0 : F) < r → I ≠ ComplexExt.zero →
      (0 : F) < networkActivePower bs) := by
  have hEq : ∀ xs : List (PassiveBranch F × ComplexExt F), networkActivePower xs = networkResistivePower xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨b, I⟩
      change branchActivePower b I + networkActivePower tl = branchResistivePower b I + networkResistivePower tl
      rw [branchActivePower_eq_resistive, ih]
  have hNonneg : ∀ xs : List (PassiveBranch F × ComplexExt F), (0 : F) ≤ networkActivePower xs := by
    intro xs; induction xs with
    | nil => exact le_refl 0
    | cons hd tl ih => rcases hd with ⟨b, I⟩; exact add_nonneg (branchActivePower_nonneg b I) ih
  have hAppend : ∀ xs ys : List (PassiveBranch F × ComplexExt F),
      networkActivePower (xs ++ ys) = networkActivePower xs + networkActivePower ys := by
    intro xs; induction xs with
    | nil => intro ys; exact (zero_add (networkActivePower ys)).symm
    | cons hd tl ih =>
      intro ys; rcases hd with ⟨b, I⟩
      change branchActivePower b I + networkActivePower (tl ++ ys) =
        (branchActivePower b I + networkActivePower tl) + networkActivePower ys
      rw [ih ys, add_assoc]
  have hAddPosL : ∀ {a b : F}, (0 : F) < a → (0 : F) ≤ b → (0 : F) < a + b := fun {a b} ha hb =>
    match (OrderedField.le_def 0 b).1 hb with | .inl hlt => add_pos ha hlt | .inr heq => by rw [← heq, add_zero]; exact ha
  have hStrict : ∀ (xs : List (PassiveBranch F × ComplexExt F))
      (r : F) (hr : (0 : F) ≤ r) (I : ComplexExt F),
      (PassiveBranch.resistor r hr, I) ∈ xs → (0 : F) < r → I ≠ ComplexExt.zero →
      (0 : F) < networkActivePower xs := by
    intro xs r hr I hMem hrPos hINe
    induction xs with
    | nil => exact nomatch hMem
    | cons hd tl ih =>
      rcases hd with ⟨b, J⟩
      cases hMem with
      | head =>
        change (0 : F) < branchActivePower (.resistor r hr) I + networkActivePower tl
        rw [branchActivePower_eq_resistive]
        exact hAddPosL (OrderedField.mul_pos hrPos (complexExt_normSq_pos_of_ne_zero I hINe)) (hNonneg tl)
      | tail _ htl =>
        change (0 : F) < branchActivePower b J + networkActivePower tl
        rw [add_comm]; exact hAddPosL (ih htl) (branchActivePower_nonneg b J)
  exact ⟨hEq bs, hNonneg bs, hAppend bs, hStrict bs⟩

/-- Constructive smooth-max loop-gain-squared composition `g1 ⊕ g2 := g1 + g2 - g1 * g2` on `[0, 1]`
    over arbitrary `[OrderedField F]` (zero `DecidableLE`, zero `Classical.choice`). -/
def loopGainSqCompose {F : Type u} [OrderedField F] (g1 g2 : F) : F := g1 + g2 - g1 * g2

private theorem one_sub_loopGainSqCompose {F : Type u} [OrderedField F] (g1 g2 : F) :
    1 - loopGainSqCompose g1 g2 = (1 - g1) * (1 - g2) := by
  unfold loopGainSqCompose
  rw [sub_eq_add_neg (g1 + g2), sub_eq_add_neg 1, _root_.AxiomaticCircuits.shared_631_foc_neg_add, neg_neg,
      sub_eq_add_neg 1 g1, sub_eq_add_neg 1 g2,
      NonOrderedField.right_distrib, mul_add, mul_add, one_mul, one_mul, mul_one,
      _root_.AxiomaticCircuits.shared_828_neg_mul,
      _root_.AxiomaticCircuits.shared_614_mul_neg,
      neg_neg, _root_.AxiomaticCircuits.shared_631_foc_neg_add g1 g2,
      ← add_assoc 1 (-g1 + -g2) (g1 * g2), ← add_assoc 1 (-g1) (-g2),
      add_assoc 1 (-g1) (-g2), add_comm (-g1) (-g2),
      ← add_assoc 1 (-g2) (-g1), add_assoc (1 + -g2) (-g1) (g1 * g2)]

private theorem loopGainSqCompose_zero_left {F : Type u} [OrderedField F] (g : F) :
    loopGainSqCompose 0 g = g := by
  unfold loopGainSqCompose; rw [zero_add, zero_mul, sub_eq_add_neg, NonOrderedField.neg_zero, add_zero]

private theorem loopGainSqCompose_zero_right {F : Type u} [OrderedField F] (g : F) :
    loopGainSqCompose g 0 = g := by
  unfold loopGainSqCompose; rw [add_zero, mul_zero, sub_eq_add_neg, NonOrderedField.neg_zero, add_zero]

private theorem loopGainSqCompose_assoc {F : Type u} [OrderedField F] (g1 g2 g3 : F) :
    loopGainSqCompose (loopGainSqCompose g1 g2) g3 = loopGainSqCompose g1 (loopGainSqCompose g2 g3) := by
  have h1 : 1 - loopGainSqCompose (loopGainSqCompose g1 g2) g3 =
      1 - loopGainSqCompose g1 (loopGainSqCompose g2 g3) := by
    rw [one_sub_loopGainSqCompose, one_sub_loopGainSqCompose,
        one_sub_loopGainSqCompose, one_sub_loopGainSqCompose, mul_assoc]
  rw [sub_eq_add_neg, sub_eq_add_neg] at h1
  have h3 := congrArg Neg.neg (NonOrderedField.add_left_cancel h1)
  rw [neg_neg, neg_neg] at h3; exact h3

private theorem loopGainSqCompose_bounds {F : Type u} [OrderedField F]
    {g1 g2 : F} (h10 : (0 : F) ≤ g1) (h11 : g1 ≤ 1) (h20 : (0 : F) ≤ g2) (h21 : g2 ≤ 1) :
    g1 ≤ loopGainSqCompose g1 g2 ∧ g2 ≤ loopGainSqCompose g1 g2 ∧
    (0 : F) ≤ loopGainSqCompose g1 g2 ∧ loopGainSqCompose g1 g2 ≤ 1 := by
  have h1Sub := _root_.AxiomaticCircuits.efuse_sub_nonneg_of_le h11
  have h2Sub := _root_.AxiomaticCircuits.efuse_sub_nonneg_of_le h21
  have hGe1 : g1 ≤ loopGainSqCompose g1 g2 := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    have hId : loopGainSqCompose g1 g2 - g1 = g2 * (1 - g1) := by
      unfold loopGainSqCompose
      rw [sub_eq_add_neg (g1 + g2), sub_eq_add_neg, add_assoc g1 g2 (-(g1 * g2)),
          add_comm g1 (g2 + -(g1 * g2)), add_assoc (g2 + -(g1 * g2)) g1 (-g1), add_neg_cancel g1,
          add_zero, sub_eq_add_neg 1 g1, mul_add, mul_one,
          _root_.AxiomaticCircuits.shared_614_mul_neg, mul_comm g2 g1]
    rw [hId]; exact mul_nonneg h20 h1Sub
  have hGe2 : g2 ≤ loopGainSqCompose g1 g2 := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    have hId : loopGainSqCompose g1 g2 - g2 = g1 * (1 - g2) := by
      unfold loopGainSqCompose
      rw [sub_eq_add_neg (g1 + g2), sub_eq_add_neg, add_comm g1 g2, add_assoc g2 g1 (-(g1 * g2)),
          add_comm g2 (g1 + -(g1 * g2)), add_assoc (g1 + -(g1 * g2)) g2 (-g2), add_neg_cancel g2,
          add_zero, sub_eq_add_neg 1 g2, mul_add, mul_one, _root_.AxiomaticCircuits.shared_614_mul_neg]
    rw [hId]; exact mul_nonneg h10 h2Sub
  have hLe1 : loopGainSqCompose g1 g2 ≤ 1 := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    rw [one_sub_loopGainSqCompose]; exact mul_nonneg h1Sub h2Sub
  exact ⟨hGe1, hGe2, _root_.AxiomaticCircuits.hyst_le_trans h10 hGe1, hLe1⟩

private theorem loopGainSqCompose_lt_one {F : Type u} [OrderedField F]
    {g1 g2 : F} (h1 : g1 < 1) (h2 : g2 < 1) : loopGainSqCompose g1 g2 < 1 := by
  have hSubPos : ∀ {x : F}, x < 1 → (0 : F) < 1 - x := fun {x} hx => by
    have h := OrderedField.add_lt_add_left hx (-x)
    rw [neg_add_cancel, add_comm (-x) 1, ← sub_eq_add_neg] at h; exact h
  have hProdPos : (0 : F) < 1 - loopGainSqCompose g1 g2 := by
    rw [one_sub_loopGainSqCompose]; exact OrderedField.mul_pos (hSubPos h1) (hSubPos h2)
  have h := OrderedField.add_lt_add_left hProdPos (loopGainSqCompose g1 g2)
  rw [add_zero, sub_eq_add_neg, add_comm 1, ← add_assoc, add_neg_cancel, zero_add] at h
  exact h

private theorem middlebrook_from_normSq_lt_one {F : Type u} [OrderedField F]
    (Tm : ComplexExt F) {g : F} (hg0 : (0 : F) ≤ g) (hg1 : g < 1)
    (hTm : ComplexExt.normSq Tm ≤ g) :
    ((1 - g) / 2) * ((1 - g) / 2) ≤ ComplexExt.normSq (ComplexExt.one + Tm) ∧
    (ComplexExt.one + Tm ≠ ComplexExt.zero) := by
  let alpha : F := (1 + g) / 2
  have hTwoPos : (0 : F) < (2 : F) := _root_.AxiomaticCircuits.two_pos
  have hTwoNe : (2 : F) ≠ 0 := ne_of_gt hTwoPos
  have hInv2Pos : (0 : F) < inv (2 : F) := inv_pos hTwoPos
  have hOneAddGPos : (0 : F) < 1 + g :=
    match (OrderedField.le_def 0 g).1 hg0 with
    | .inl hlt => add_pos OrderedField.zero_lt_one hlt
    | .inr heq => by rw [← heq, add_zero]; exact OrderedField.zero_lt_one
  have hAlphaNonneg : (0 : F) ≤ alpha := by
    dsimp only [alpha]; rw [div_eq_mul_inv]; exact le_of_lt (OrderedField.mul_pos hOneAddGPos hInv2Pos)
  have hAlphaLt1 : alpha < 1 := by
    dsimp only [alpha]
    have hScaled := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right
      (OrderedField.add_lt_add_left hg1 (1 : F)) hInv2Pos
    change (1 + g) * inv 2 < (2 : F) * inv 2 at hScaled
    rw [mul_inv_cancel hTwoNe, ← div_eq_mul_inv] at hScaled; exact hScaled
  have hOneSubAlpha : 1 - alpha = (1 - g) / 2 := by
    dsimp only [alpha]; rw [div_eq_mul_inv, div_eq_mul_inv]
    have h2Sub : (2 : F) + -(1 + g) = 1 - g := by
      have hTwoEq : (2 : F) = 1 + 1 := rfl
      rw [hTwoEq, _root_.AxiomaticCircuits.shared_631_foc_neg_add 1 g, add_assoc (1 : F) 1 ((-1) + (-g)),
          ← add_assoc (1 : F) (-1) (-g), add_neg_cancel (1 : F), zero_add, ← sub_eq_add_neg]
    calc (1 : F) - (1 + g) * inv 2
      _ = (2 : F) * inv 2 + -(1 + g) * inv 2 := by
          rw [mul_inv_cancel hTwoNe, sub_eq_add_neg, _root_.AxiomaticCircuits.shared_828_neg_mul]
      _ = ((2 : F) + -(1 + g)) * inv 2 := (NonOrderedField.right_distrib _ _ _).symm
      _ = (1 - g) * inv 2 := by rw [h2Sub]
  have hGeAlphaSq : g ≤ alpha * alpha := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    have hDiffEq : alpha * alpha - g = ((1 - g) / 2) * ((1 - g) / 2) := by
      dsimp only [alpha]
      have hTwo : (2 : F) = 1 + 1 := rfl
      have hInv2Sq : ((2 : F) * (2 : F)) * (inv 2 * inv 2) = 1 := by
        rw [mul_assoc (2 : F) 2, ← mul_assoc (2 : F) (inv 2), mul_inv_cancel hTwoNe, one_mul, mul_inv_cancel hTwoNe]
      have hNumId : (1 + g) * (1 + g) - ((2 : F) * (2 : F)) * g = (1 - g) * (1 - g) := by
        have hLHS : (1 + g) * (1 + g) = 1 + (g + g) + g * g := by
          rw [NonOrderedField.right_distrib, mul_add, mul_add, one_mul, one_mul, mul_one,
              ← add_assoc (1 + g) g (g * g), add_assoc 1 g g]
        have h4g : ((2 : F) * (2 : F)) * g = (g + g) + (g + g) := by
          rw [hTwo, NonOrderedField.right_distrib, mul_add, one_mul,
              NonOrderedField.right_distrib, NonOrderedField.right_distrib, one_mul]
        have hRHS : (1 - g) * (1 - g) = 1 + (-(g + g)) + g * g := by
          rw [sub_eq_add_neg, NonOrderedField.right_distrib, mul_add, mul_add, one_mul, mul_one,
              _root_.AxiomaticCircuits.shared_828_neg_mul,
              _root_.AxiomaticCircuits.shared_614_mul_neg 1 g, one_mul,
              _root_.AxiomaticCircuits.shared_614_mul_neg g g, neg_neg,
              _root_.AxiomaticCircuits.shared_631_foc_neg_add g g, ← add_assoc (1 + -g) (-g) (g * g), add_assoc 1 (-g) (-g)]
        rw [hLHS, h4g, hRHS, sub_eq_add_neg, _root_.AxiomaticCircuits.shared_631_foc_neg_add (g + g) (g + g),
            add_assoc (1 + (g + g)) (g * g), add_comm (g * g) (-(g + g) + -(g + g)),
            ← add_assoc (1 + (g + g)) (-(g + g) + -(g + g)) (g * g),
            ← add_assoc (1 + (g + g)) (-(g + g)) (-(g + g)),
            add_assoc 1 (g + g) (-(g + g)), add_neg_cancel (g + g), add_zero]
      have hMulPair : ∀ x : F, (x * inv 2) * (x * inv 2) = (x * x) * (inv 2 * inv 2) := fun x => by
        rw [mul_assoc x (inv 2), ← mul_assoc (inv 2) x, mul_comm (inv 2) x, mul_assoc x (inv 2), ← mul_assoc x x]
      have hGScale : g = (((2 : F) * (2 : F)) * g) * (inv 2 * inv 2) := by
        rw [mul_comm ((2 : F) * (2 : F)) g, mul_assoc g ((2 : F) * (2 : F)), hInv2Sq, mul_one]
      rw [div_eq_mul_inv, div_eq_mul_inv, hMulPair (1 + g), hMulPair (1 - g), ← hNumId,
          sub_eq_add_neg ((1 + g) * (1 + g)),
          NonOrderedField.right_distrib ((1 + g) * (1 + g)) (-(((2 : F) * (2 : F)) * g)) (inv 2 * inv 2),
          _root_.AxiomaticCircuits.shared_828_neg_mul, ← sub_eq_add_neg, ← hGScale]
    rw [hDiffEq]; exact _root_.AxiomaticCircuits.sq_nonneg ((1 - g) / 2)
  have hMid := middlebrook_returnRatio_nyquist_nonEncirclement_and_peaking_bounds Tm
    hAlphaNonneg hAlphaLt1 (_root_.AxiomaticCircuits.hyst_le_trans hTm hGeAlphaSq)
  rw [hOneSubAlpha] at hMid; exact ⟨hMid.1, hMid.2.1⟩

/-- Arbitrary multi-net circuit block morphism over `[OrderedField F]` carrying submodular turnkey
    BOM/feeder cost, ambient temperature ceiling, arbitrary passive `R/L/C` branch list, and
    loop-gain-squared envelope `maxLoopGainSq ∈ [0, 1]`. -/
structure ArbitraryCircuitBlockHom (F : Type u) [OrderedField F] where
  costVal         : TurnkeyCostVal
  maxAmbTempC     : Nat
  passiveBranches : List (PassiveBranch F)
  maxLoopGainSq   : F
  hLoopNonneg     : (0 : F) ≤ maxLoopGainSq
  hLoopLeOne      : maxLoopGainSq ≤ 1

/-- Multi-net block gluing composing ANY two arbitrary circuit blocks (`0` axioms). -/
def ArbitraryCircuitBlockHom.glue {F : Type u} [OrderedField F]
    (b1 b2 : ArbitraryCircuitBlockHom F) : ArbitraryCircuitBlockHom F where
  costVal         := TurnkeyCostVal.combine b1.costVal b2.costVal
  maxAmbTempC     := Nat.max b1.maxAmbTempC b2.maxAmbTempC
  passiveBranches := b1.passiveBranches ++ b2.passiveBranches
  maxLoopGainSq   := loopGainSqCompose b1.maxLoopGainSq b2.maxLoopGainSq
  hLoopNonneg     := (loopGainSqCompose_bounds b1.hLoopNonneg b1.hLoopLeOne b2.hLoopNonneg b2.hLoopLeOne).2.2.1
  hLoopLeOne      := (loopGainSqCompose_bounds b1.hLoopNonneg b1.hLoopLeOne b2.hLoopNonneg b2.hLoopLeOne).2.2.2

/-- **Genuinely Non-Thin Arbitrary-Circuit-Block Category (`ArbitraryCircuitBlockUCat F`)**:
    One-object Setoid-enriched monoidal category whose morphisms are arbitrary multi-net circuit
    subblocks with non-thin equivalence comparing exact `skuMaskEquiv`, unit cost, ambient
    temperature ceiling, and loop-gain-squared bound (`0` axioms). -/
def ArbitraryCircuitBlockUCat (F : Type u) [OrderedField F] : UCategory.{0, u} Unit where
  Hom         := fun _ _ => ArbitraryCircuitBlockHom F
  equiv       := fun b1 b2 =>
    skuMaskEquiv b1.costVal.activeSkus b2.costVal.activeSkus ∧
    b1.costVal.unitMicroUsd = b2.costVal.unitMicroUsd ∧
    b1.maxAmbTempC = b2.maxAmbTempC ∧
    b1.maxLoopGainSq = b2.maxLoopGainSq
  id          := fun _ => ⟨TurnkeyCostVal.zero, 0, [], 0, le_refl 0, le_of_lt OrderedField.zero_lt_one⟩
  comp        := ArbitraryCircuitBlockHom.glue
  equiv_refl  := fun b => ⟨skuMaskEquiv_refl b.costVal.activeSkus, rfl, rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2, h3, h4⟩ => ⟨skuMaskEquiv_symm h1, h2.symm, h3.symm, h4.symm⟩
  equiv_trans := fun ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩ =>
    ⟨skuMaskEquiv_trans h1 k1, h2.trans k2, h3.trans k3, h4.trans k4⟩
  comp_congr  := fun ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩ =>
    ⟨skuMaskUnion_congr h1 k1,
     by dsimp only [ArbitraryCircuitBlockHom.glue, TurnkeyCostVal.combine]; rw [h2, k2],
     by dsimp only [ArbitraryCircuitBlockHom.glue]; rw [h3, k3],
     by dsimp only [ArbitraryCircuitBlockHom.glue]; rw [h4, k4]⟩
  id_comp     := fun b => by
    have hMaxZeroL : ∀ n : Nat, Nat.max 0 n = n := fun n => by
      change (if 0 ≤ n then n else 0) = n; rw [if_pos (Nat.zero_le n)]
    exact ⟨skuMaskEquiv_refl b.costVal.activeSkus, Nat.zero_add b.costVal.unitMicroUsd,
           hMaxZeroL b.maxAmbTempC, loopGainSqCompose_zero_left b.maxLoopGainSq⟩
  comp_id     := fun b => by
    have hMaxZeroR : ∀ n : Nat, Nat.max n 0 = n := fun n => by
      change (if n ≤ 0 then 0 else n) = n
      cases n with | zero => rw [if_pos (Nat.le_refl 0)] | succ n0 => rw [if_neg (Nat.not_le_of_gt (Nat.zero_lt_succ n0))]
    refine ⟨?_, Nat.add_zero b.costVal.unitMicroUsd, hMaxZeroR b.maxAmbTempC,
            loopGainSqCompose_zero_right b.maxLoopGainSq⟩
    dsimp only [ArbitraryCircuitBlockHom.glue, TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    rw [skuMaskUnion_right_nil b.costVal.activeSkus]; exact skuMaskEquiv_refl b.costVal.activeSkus
  assoc       := fun b1 b2 b3 => by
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
    exact ⟨skuMaskUnion_assoc_equiv b1.costVal.activeSkus b2.costVal.activeSkus b3.costVal.activeSkus,
           Nat.add_assoc b1.costVal.unitMicroUsd b2.costVal.unitMicroUsd b3.costVal.unitMicroUsd,
           hMaxAssoc b1.maxAmbTempC b2.maxAmbTempC b3.maxAmbTempC,
           loopGainSqCompose_assoc b1.maxLoopGainSq b2.maxLoopGainSq b3.maxLoopGainSq⟩

/-- Constructive non-thinness of `ArbitraryCircuitBlockUCat F`: empty identity block vs. loaded
    `85°C` resistive subblock (`0` axioms). -/
theorem arbitraryCircuitBlockUCat_non_thin {F : Type u} [OrderedField F] :
    ∃ (b0 b1 : (ArbitraryCircuitBlockUCat F).Hom () ()),
      ¬ (ArbitraryCircuitBlockUCat F).equiv b0 b1 :=
  ⟨(ArbitraryCircuitBlockUCat F).id (),
   ⟨{ unitMicroUsd := 50000, activeSkus := [true] }, 85,
    [.resistor 1 (le_of_lt OrderedField.zero_lt_one)], 0,
    le_refl 0, le_of_lt OrderedField.zero_lt_one⟩,
   fun ⟨_, hUnit, _, _⟩ => nomatch hUnit⟩

/-- **Theorem TKP-GEN28B (`arbitrary_circuit_block_composition_preserves_cost_thermal_passivity_nyquist`)**:
    Universal arbitrary-circuit multi-net composition theorem over ANY `[OrderedField F]` (`0` axioms):
    gluing ANY two blocks `b1, b2` into `b12 := b1.glue b2` preserves submodular turnkey feeder
    inclusion-exclusion, max-ambient thermal envelope, Tellegen active-power additivity &
    nonnegativity, and Middlebrook Nyquist non-encirclement whenever `b1.maxLoopGainSq < 1` and
    `b2.maxLoopGainSq < 1`! -/
theorem arbitrary_circuit_block_composition_preserves_cost_thermal_passivity_nyquist
    {F : Type u} [OrderedField F]
    (fees : List Nat) (b1 b2 : ArbitraryCircuitBlockHom F) :
    let b12 := b1.glue b2
    (turnkeyTotalMicroUsd fees b12.costVal +
      skuFeederFee fees (skuMaskInter b1.costVal.activeSkus b2.costVal.activeSkus) =
      turnkeyTotalMicroUsd fees b1.costVal + turnkeyTotalMicroUsd fees b2.costVal) ∧
    (b12.maxAmbTempC = Nat.max b1.maxAmbTempC b2.maxAmbTempC ∧
     b1.maxAmbTempC ≤ b12.maxAmbTempC ∧ b2.maxAmbTempC ≤ b12.maxAmbTempC) ∧
    (∀ (bs1 bs2 : List (PassiveBranch F × ComplexExt F)),
      bs1.map Prod.fst = b1.passiveBranches → bs2.map Prod.fst = b2.passiveBranches →
      (bs1 ++ bs2).map Prod.fst = b12.passiveBranches ∧
      networkActivePower (bs1 ++ bs2) = networkActivePower bs1 + networkActivePower bs2 ∧
      (0 : F) ≤ networkActivePower (bs1 ++ bs2)) ∧
    (b1.maxLoopGainSq < 1 → b2.maxLoopGainSq < 1 →
      b1.maxLoopGainSq ≤ b12.maxLoopGainSq ∧ b2.maxLoopGainSq ≤ b12.maxLoopGainSq ∧
      b12.maxLoopGainSq < 1 ∧
      ∀ Tm : ComplexExt F, ComplexExt.normSq Tm ≤ b12.maxLoopGainSq →
        ((1 - b12.maxLoopGainSq) / 2) * ((1 - b12.maxLoopGainSq) / 2) ≤
          ComplexExt.normSq (ComplexExt.one + Tm) ∧
        ComplexExt.one + Tm ≠ ComplexExt.zero) := by
  intro b12
  have hCost :=
    (turnkeyCost_lax_monoidal_defect_and_strict_feeder_consolidation fees b1.costVal b2.costVal).1
  have hTherm : b12.maxAmbTempC = Nat.max b1.maxAmbTempC b2.maxAmbTempC ∧
      b1.maxAmbTempC ≤ b12.maxAmbTempC ∧ b2.maxAmbTempC ≤ b12.maxAmbTempC := by
    refine ⟨rfl, ?_, ?_⟩
    · change b1.maxAmbTempC ≤ if b1.maxAmbTempC ≤ b2.maxAmbTempC then b2.maxAmbTempC else b1.maxAmbTempC
      cases Nat.decLe b1.maxAmbTempC b2.maxAmbTempC with
      | isTrue h => rw [if_pos h]; exact h | isFalse h => rw [if_neg h]; exact Nat.le_refl _
    · change b2.maxAmbTempC ≤ if b1.maxAmbTempC ≤ b2.maxAmbTempC then b2.maxAmbTempC else b1.maxAmbTempC
      cases Nat.decLe b1.maxAmbTempC b2.maxAmbTempC with
      | isTrue h => rw [if_pos h]; exact Nat.le_refl _ | isFalse h => rw [if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)
  have hMapApp : ∀ xs ys : List (PassiveBranch F × ComplexExt F),
      (xs ++ ys).map Prod.fst = xs.map Prod.fst ++ ys.map Prod.fst := by
    intro xs; induction xs with | nil => intro _; rfl | cons a _ ih => intro ys; exact congrArg (List.cons a.1) (ih ys)
  refine ⟨hCost, hTherm, fun bs1 bs2 h1 h2 =>
    ⟨by rw [hMapApp, h1, h2]; rfl,
     (passive_network_tellegen_real_power_nonneg bs1).2.2.1 bs2,
     (passive_network_tellegen_real_power_nonneg (bs1 ++ bs2)).2.1⟩, fun h1 h2 => ?_⟩
  have hBnd := loopGainSqCompose_bounds b1.hLoopNonneg b1.hLoopLeOne b2.hLoopNonneg b2.hLoopLeOne
  have hLt := loopGainSqCompose_lt_one h1 h2
  exact ⟨hBnd.1, hBnd.2.1, hLt, fun Tm hTm => middlebrook_from_normSq_lt_one Tm hBnd.2.2.1 hLt hTm⟩


/-! ## Part 4 (TKP-GEN29): Nonzero-Integrality-Gap Submodular Feeder Obstruction & Dual-Guided B&B -/

/-- Explicit 3-Extended-SKU `$3.00` (`3000000 µUSD`) feeder fee schedule for Triangle-Cover. -/
def triangleCoverFeederFees : List Nat := [3000000, 3000000, 3000000]

/-- Single-Extended-SKU candidates activating SKU 0, SKU 1, and SKU 2 (`unitMicroUsd = 0`). -/
def triSku0 : TurnkeyCostVal := { unitMicroUsd := 0, activeSkus := [true, false, false] }
def triSku1 : TurnkeyCostVal := { unitMicroUsd := 0, activeSkus := [false, true, false] }
def triSku2 : TurnkeyCostVal := { unitMicroUsd := 0, activeSkus := [false, false, true] }

/-- 3-Stage Triangle-Cover candidate sets: `X₀ = {SKU0, SKU1}`, `X₁ = {SKU1, SKU2}`, `X₂ = {SKU2, SKU0}`. -/
def triangleCoverStages : List (List TurnkeyCostVal) :=
  [[triSku0, triSku1], [triSku1, triSku2], [triSku2, triSku0]]

/-- Uniform half-split dual weight allocation attaining exact `4500000 µUSD` (`$4.50`). -/
def triangleCoverOptDualAlloc : List (List Nat) :=
  [[1500000, 1500000, 0], [0, 1500000, 1500000], [1500000, 0, 1500000]]

/-- Minimum dual-weighted stage cost across a stage's candidate list `C`. -/
def stageDualMin (w : List Nat) : List TurnkeyCostVal → Nat
  | [] => 0
  | [c] => turnkeyTotalMicroUsd w c
  | c :: c2 :: cs => Nat.min (turnkeyTotalMicroUsd w c) (stageDualMin w (c2 :: cs))

/-- Decoupled Lagrangian dual lower bound `∑_i min_{c ∈ C_i} L_i(w_i, c)`. -/
def decoupledLagrangianLB : List (List Nat) → List (List TurnkeyCostVal) → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, C :: Cs => stageDualMin w C + decoupledLagrangianLB ws Cs

private def getFeeAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getFeeAt xs k

private theorem nat_min_le_left (a b : Nat) : Nat.min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  cases Nat.decLe a b with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl a
  | isFalse h => rw [if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)

private theorem nat_min_le_right (a b : Nat) : Nat.min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  cases Nat.decLe a b with
  | isTrue h => rw [if_pos h]; exact h
  | isFalse h => rw [if_neg h]; exact Nat.le_refl b

private theorem stageDualMin_le_mem (w : List Nat) :
    ∀ {C : List TurnkeyCostVal} {c : TurnkeyCostVal},
      c ∈ C → stageDualMin w C ≤ turnkeyTotalMicroUsd w c
  | [], _, hc => nomatch hc
  | [_], _, hc => by cases hc with | head => exact Nat.le_refl _ | tail _ h => exact nomatch h
  | a :: b :: cs, c, hc => by
    change Nat.min (turnkeyTotalMicroUsd w a) (stageDualMin w (b :: cs)) ≤ turnkeyTotalMicroUsd w c
    cases hc with
    | head => exact nat_min_le_left _ _
    | tail _ htl => exact Nat.le_trans (nat_min_le_right _ _) (stageDualMin_le_mem w htl)

private theorem decoupledLagrangianLB_le_dualStageCostSum :
    ∀ {ws : List (List Nat)} {cs : List TurnkeyCostVal} {Cs : List (List TurnkeyCostVal)},
      ws.length = Cs.length → TupleInStageCands cs Cs →
      decoupledLagrangianLB ws Cs ≤ dualStageCostSum ws cs
  | [], [], [], _, _ => Nat.le_refl 0
  | [], _ :: _, [], _, hIn => nomatch hIn
  | [], _, _ :: _, hLen, _ => nomatch hLen
  | _ :: _, _, [], hLen, _ => nomatch hLen
  | _ :: _, [], _ :: _, _, hIn => nomatch hIn
  | w :: _, _ :: _, _ :: _, hLen, hIn =>
    Nat.add_le_add (stageDualMin_le_mem w hIn.1)
      (decoupledLagrangianLB_le_dualStageCostSum (Nat.succ.inj hLen) hIn.2)

/-- **Theorem TKP-GEN29A (`triangleCover_exact_primal_optimum`)**:
    Every combination in `triangleCoverStages` costs at least `6000000 µUSD` (`$6.00`), and
    `[triSku0, triSku1, triSku0]` attains exact `6000000` (`0` axioms). -/
theorem triangleCover_exact_primal_optimum :
    (∀ cand : List TurnkeyCostVal, TupleInStageCands cand triangleCoverStages →
      6000000 ≤ turnkeyTotalMicroUsd triangleCoverFeederFees (combineCostList cand)) ∧
    (TupleInStageCands [triSku0, triSku1, triSku0] triangleCoverStages ∧
     turnkeyTotalMicroUsd triangleCoverFeederFees (combineCostList [triSku0, triSku1, triSku0]) = 6000000) := by
  refine ⟨fun cand hIn => ?_, ⟨List.Mem.head _, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), trivial⟩, rfl⟩
  cases cand with
  | nil => exact nomatch hIn
  | cons c0 r0 =>
    cases r0 with
    | nil => exact nomatch hIn.2
    | cons c1 r1 =>
      cases r1 with
      | nil => exact nomatch hIn.2.2
      | cons c2 r2 =>
        cases r2 with
        | cons _ _ => exact nomatch hIn.2.2.2
        | nil =>
          rcases hIn with ⟨h0, h1, h2, _⟩
          cases h0 with
          | head =>
            cases h1 with
            | head => cases h2 with | head => decide | tail _ h2b => cases h2b with | head => decide | tail _ h => exact nomatch h
            | tail _ h1b => cases h1b with
              | head => cases h2 with | head => decide | tail _ h2b => cases h2b with | head => decide | tail _ h => exact nomatch h
              | tail _ h => exact nomatch h
          | tail _ h0b =>
            cases h0b with
            | head =>
              cases h1 with
              | head => cases h2 with | head => decide | tail _ h2b => cases h2b with | head => decide | tail _ h => exact nomatch h
              | tail _ h1b => cases h1b with
                | head => cases h2 with | head => decide | tail _ h2b => cases h2b with | head => decide | tail _ h => exact nomatch h
                | tail _ h => exact nomatch h
            | tail _ h => exact nomatch h

private theorem getFeeAt_pointwiseAdd :
    ∀ (a b : List Nat) (k : Nat), getFeeAt (listNatPointwiseAdd a b) k = getFeeAt a k + getFeeAt b k
  | [], b, k => (Nat.zero_add (getFeeAt b k)).symm
  | x :: _, [], 0 => (Nat.add_zero x).symm
  | _ :: xs, [], k + 1 => (Nat.add_zero (getFeeAt xs k)).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, k + 1 => getFeeAt_pointwiseAdd xs ys k

private theorem getFeeAt_pointwiseLe :
    ∀ {a b : List Nat}, listNatPointwiseLe a b → ∀ k : Nat, getFeeAt a k ≤ getFeeAt b k
  | [], b, _, k => Nat.zero_le (getFeeAt b k)
  | _ :: _, [], h, 0 => by rw [h.1]; exact Nat.le_refl 0
  | _ :: _, [], h, k + 1 => getFeeAt_pointwiseLe h.2 k
  | _ :: _, _ :: _, h, 0 => h.1
  | _ :: _, _ :: _, h, k + 1 => getFeeAt_pointwiseLe h.2 k

private theorem turnkeyTotal_triSku0 (w : List Nat) : turnkeyTotalMicroUsd w triSku0 = getFeeAt w 0 := by
  unfold turnkeyTotalMicroUsd triSku0; dsimp only; rw [Nat.zero_add]
  cases w with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => exact Nat.add_zero x
    | cons _ ys =>
      change x + (0 + skuFeederFee ys [false]) = x; rw [Nat.zero_add]
      cases ys with
      | nil => exact Nat.add_zero x
      | cons _ zs =>
        change x + (0 + skuFeederFee zs []) = x
        have hz : skuFeederFee zs [] = 0 := by cases zs <;> rfl
        rw [Nat.zero_add, hz, Nat.add_zero]

private theorem turnkeyTotal_triSku1 (w : List Nat) : turnkeyTotalMicroUsd w triSku1 = getFeeAt w 1 := by
  unfold turnkeyTotalMicroUsd triSku1; dsimp only; rw [Nat.zero_add]
  cases w with
  | nil => rfl
  | cons _ xs =>
    change 0 + skuFeederFee xs [true, false] = getFeeAt xs 0; rw [Nat.zero_add]
    cases xs with
    | nil => rfl
    | cons y ys =>
      change y + skuFeederFee ys [false] = y
      cases ys with
      | nil => exact Nat.add_zero y
      | cons _ zs =>
        change y + (0 + skuFeederFee zs []) = y
        have hz : skuFeederFee zs [] = 0 := by cases zs <;> rfl
        rw [Nat.zero_add, hz, Nat.add_zero]

private theorem turnkeyTotal_triSku2 (w : List Nat) : turnkeyTotalMicroUsd w triSku2 = getFeeAt w 2 := by
  unfold turnkeyTotalMicroUsd triSku2; dsimp only; rw [Nat.zero_add]
  cases w with
  | nil => rfl
  | cons _ xs =>
    change 0 + skuFeederFee xs [false, true] = getFeeAt xs 1; rw [Nat.zero_add]
    cases xs with
    | nil => rfl
    | cons _ ys =>
      change 0 + skuFeederFee ys [true] = getFeeAt ys 0; rw [Nat.zero_add]
      cases ys with
      | nil => rfl
      | cons z zs =>
        change z + skuFeederFee zs [] = z
        have hz : skuFeederFee zs [] = 0 := by cases zs <;> rfl
        rw [hz, Nat.add_zero]

/-- **Theorem TKP-GEN29B (`submodular_feeder_integrality_gap_obstruction`)**:
    Zero-axiom unclosable 25% (`$1.50`) Lagrangian integrality-gap obstruction:
    1. For EVERY dual-feasible 3-stage split table `dualAlloc`, `2 * LB ≤ 9000000`, `LB ≤ 4500000`,
       and `LB + 1500000 ≤ 6000000`,
    2. `triangleCoverOptDualAlloc` is dual-feasible and attains exact `4500000`, AND
    3. NO dual-feasible 3-stage split table can close the complementary-slackness gap on ANY
       stagewise dual-minimal candidate tuple! -/
theorem submodular_feeder_integrality_gap_obstruction :
    (∀ dualAlloc : List (List Nat),
      dualAlloc.length = 3 →
      listNatPointwiseLe (sumWeightVecs dualAlloc) triangleCoverFeederFees →
      2 * decoupledLagrangianLB dualAlloc triangleCoverStages ≤ 9000000 ∧
      decoupledLagrangianLB dualAlloc triangleCoverStages ≤ 4500000 ∧
      decoupledLagrangianLB dualAlloc triangleCoverStages + 1500000 ≤ 6000000) ∧
    (listNatPointwiseLe (sumWeightVecs triangleCoverOptDualAlloc) triangleCoverFeederFees ∧
     decoupledLagrangianLB triangleCoverOptDualAlloc triangleCoverStages = 4500000) ∧
    (∀ (dualAlloc : List (List Nat)) (opt : List TurnkeyCostVal),
      dualAlloc.length = 3 →
      listNatPointwiseLe (sumWeightVecs dualAlloc) triangleCoverFeederFees →
      TupleInStageCands opt triangleCoverStages →
      TupleStagewiseDualMin dualAlloc opt triangleCoverStages →
      dualStageCostSum dualAlloc opt + 1500000 ≤
        turnkeyTotalMicroUsd triangleCoverFeederFees (combineCostList opt)) := by
  have hBoundAll : ∀ dualAlloc : List (List Nat),
      dualAlloc.length = 3 →
      listNatPointwiseLe (sumWeightVecs dualAlloc) triangleCoverFeederFees →
      2 * decoupledLagrangianLB dualAlloc triangleCoverStages ≤ 9000000 ∧
      decoupledLagrangianLB dualAlloc triangleCoverStages ≤ 4500000 ∧
      decoupledLagrangianLB dualAlloc triangleCoverStages + 1500000 ≤ 6000000 := by
    intro dualAlloc hLen hFeas
    cases dualAlloc with | nil => exact Nat.noConfusion hLen | cons w0 r0 =>
    cases r0 with | nil => exact Nat.noConfusion (Nat.succ.inj hLen) | cons w1 r1 =>
    cases r1 with | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hLen)) | cons w2 r2 =>
    cases r2 with | cons _ _ => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hLen))) | nil =>
    have hSumAt : ∀ k : Nat, getFeeAt w0 k + (getFeeAt w1 k + getFeeAt w2 k) ≤
        getFeeAt triangleCoverFeederFees k := fun k => by
      have h := getFeeAt_pointwiseLe hFeas k
      change getFeeAt (listNatPointwiseAdd w0 (listNatPointwiseAdd w1 (listNatPointwiseAdd w2 []))) k ≤ _ at h
      rw [getFeeAt_pointwiseAdd, getFeeAt_pointwiseAdd, getFeeAt_pointwiseAdd] at h
      change getFeeAt w0 k + (getFeeAt w1 k + (getFeeAt w2 k + 0)) ≤ _ at h
      rw [Nat.add_zero] at h; exact h
    have hF0 : getFeeAt w0 0 + getFeeAt w2 0 ≤ 3000000 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) (hSumAt 0)
    have hF1 : getFeeAt w0 1 + getFeeAt w1 1 ≤ 3000000 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (hSumAt 1)
    have hF2 : getFeeAt w1 2 + getFeeAt w2 2 ≤ 3000000 :=
      Nat.le_trans (Nat.le_add_left _ _) (hSumAt 2)
    let m0 := Nat.min (getFeeAt w0 0) (getFeeAt w0 1)
    let m1 := Nat.min (getFeeAt w1 1) (getFeeAt w1 2)
    let m2 := Nat.min (getFeeAt w2 2) (getFeeAt w2 0)
    have hLbEq : decoupledLagrangianLB [w0, w1, w2] triangleCoverStages = m0 + m1 + m2 := by
      change Nat.min (turnkeyTotalMicroUsd w0 triSku0) (turnkeyTotalMicroUsd w0 triSku1) +
        (Nat.min (turnkeyTotalMicroUsd w1 triSku1) (turnkeyTotalMicroUsd w1 triSku2) +
        (Nat.min (turnkeyTotalMicroUsd w2 triSku2) (turnkeyTotalMicroUsd w2 triSku0) + 0)) = m0 + m1 + m2
      rw [turnkeyTotal_triSku0, turnkeyTotal_triSku1, turnkeyTotal_triSku1,
          turnkeyTotal_triSku2, turnkeyTotal_triSku2, turnkeyTotal_triSku0, Nat.add_zero, ← Nat.add_assoc]
    have h2M : 2 * (m0 + m1 + m2) = (m0 + m2) + ((m0 + m1) + (m1 + m2)) :=
      calc 2 * (m0 + m1 + m2)
        _ = (m0 + m1 + m2) + (m0 + m1 + m2) := by rw [Nat.succ_mul, Nat.one_mul]
        _ = ((m0 + m1) + m2) + (m0 + (m1 + m2)) := by rw [Nat.add_assoc m0 m1 m2]
        _ = ((m0 + m1) + m0) + (m2 + (m1 + m2)) :=
            _root_.AxiomaticCircuits.shared_248_n_swap_inner_b (m0 + m1) m2 m0 (m1 + m2)
        _ = (m0 + (m0 + m1)) + (m2 + (m1 + m2)) := by rw [Nat.add_comm (m0 + m1) m0]
        _ = (m0 + m2) + ((m0 + m1) + (m1 + m2)) :=
            _root_.AxiomaticCircuits.shared_248_n_swap_inner_b m0 (m0 + m1) m2 (m1 + m2)
    have hDouble : 2 * decoupledLagrangianLB [w0, w1, w2] triangleCoverStages ≤ 9000000 := by
      rw [hLbEq, h2M]
      exact Nat.add_le_add
        (Nat.le_trans (Nat.add_le_add (nat_min_le_left _ _) (nat_min_le_right _ _)) hF0)
        (Nat.add_le_add
          (Nat.le_trans (Nat.add_le_add (nat_min_le_right _ _) (nat_min_le_left _ _)) hF1)
          (Nat.le_trans (Nat.add_le_add (nat_min_le_right _ _) (nat_min_le_left _ _)) hF2))
    have hHalf : decoupledLagrangianLB [w0, w1, w2] triangleCoverStages ≤ 4500000 := by
      cases Nat.decLe (decoupledLagrangianLB [w0, w1, w2] triangleCoverStages) 4500000 with
      | isTrue hok => exact hok
      | isFalse hno =>
        exact absurd (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.lt_of_not_ge hno)) hDouble) (by decide)
    exact ⟨hDouble, hHalf, Nat.add_le_add_right hHalf 1500000⟩
  refine ⟨hBoundAll, ⟨⟨by decide, by decide, by decide, trivial⟩, rfl⟩,
    fun dualAlloc opt hLen hFeas hIn hMin => ?_⟩
  have hDualEqLb : ∀ (ws : List (List Nat)) (os : List TurnkeyCostVal) (Cs : List (List TurnkeyCostVal)),
      TupleStagewiseDualMin ws os Cs → TupleInStageCands os Cs →
      dualStageCostSum ws os = decoupledLagrangianLB ws Cs := by
    intro ws; induction ws with
    | nil =>
      intro os Cs hM _
      cases os with | cons _ _ => exact nomatch hM | nil => cases Cs with | nil => rfl | cons _ _ => exact nomatch hM
    | cons w ws ih =>
      intro os Cs hM hI
      cases os with | nil => exact nomatch hM | cons o os' =>
      cases Cs with | nil => exact nomatch hM | cons C Cs' =>
      have hStageLe : turnkeyTotalMicroUsd w o ≤ stageDualMin w C := by
        have hAux : ∀ L : List TurnkeyCostVal, L ≠ [] →
            (∀ x, x ∈ L → turnkeyTotalMicroUsd w o ≤ turnkeyTotalMicroUsd w x) →
            turnkeyTotalMicroUsd w o ≤ stageDualMin w L := by
          intro L; induction L with
          | nil => intro hNe _; exact absurd rfl hNe
          | cons a as ihl =>
            intro _ hAll
            cases as with
            | nil => exact hAll a (List.Mem.head [])
            | cons b bs =>
              change turnkeyTotalMicroUsd w o ≤
                if turnkeyTotalMicroUsd w a ≤ stageDualMin w (b :: bs)
                then turnkeyTotalMicroUsd w a else stageDualMin w (b :: bs)
              cases Nat.decLe (turnkeyTotalMicroUsd w a) (stageDualMin w (b :: bs)) with
              | isTrue hle => rw [if_pos hle]; exact hAll a (List.Mem.head _)
              | isFalse hgt => rw [if_neg hgt]; exact ihl (fun h => nomatch h) (fun x hx => hAll x (List.Mem.tail a hx))
        exact hAux C (fun hEmpty => by rw [hEmpty] at hI; exact nomatch hI.1) hM.1
      have hStageEq := Nat.le_antisymm hStageLe (stageDualMin_le_mem w hI.1)
      change turnkeyTotalMicroUsd w o + dualStageCostSum ws os' = stageDualMin w C + decoupledLagrangianLB ws Cs'
      rw [hStageEq, ih os' Cs' hM.2 hI.2]
  rw [hDualEqLb dualAlloc opt triangleCoverStages hMin hIn]
  exact Nat.le_trans (Nat.add_le_add_right (hBoundAll dualAlloc hLen hFeas).2.1 1500000)
    (triangleCover_exact_primal_optimum.1 opt hIn)

/-- Residual feeder fee vector after prefix mask `active` has already paid for its loaded SKUs. -/
def residualFees : List Nat → SkuMask → List Nat
  | [], _ => []
  | f :: fs, [] => f :: fs
  | f :: fs, b :: bs => (if b then 0 else f) :: residualFees fs bs

/-- Mask a per-stage dual weight vector by zeroing out every SKU already paid for in `active`. -/
def maskDualVec : SkuMask → List Nat → List Nat
  | [], w => w
  | _ :: _, [] => []
  | b :: bs, x :: xs => (if b then 0 else x) :: maskDualVec bs xs

/-- Mask every remaining stage's dual weight vector against already-active prefix SKUs. -/
def maskDualAlloc (active : SkuMask) (ws : List (List Nat)) : List (List Nat) :=
  ws.map (maskDualVec active)

/-- Admissible residual-dual lower bound at ANY partial branch-and-bound assignment `(pref, remCands)`. -/
def nodeDualLB (fees : List Nat) (pref : TurnkeyCostVal)
    (remDual : List (List Nat)) (remCands : List (List TurnkeyCostVal)) : Nat :=
  turnkeyTotalMicroUsd fees pref +
    decoupledLagrangianLB (maskDualAlloc pref.activeSkus remDual) remCands

private def foldCandsBnb {α β : Type} (f : β → α → β) : List α → β → β
  | [], acc => acc
  | x :: xs, acc => foldCandsBnb f xs (f acc x)

/-- Live executable dual-bound-tightened branch-and-bound recursive kernel (`0` axioms, pure
    structural recursion on `remCands`). -/
def dualGuidedStageBnBAux (fees : List Nat) :
    List (List Nat) → List (List TurnkeyCostVal) →
    TurnkeyCostVal → List TurnkeyCostVal → Option (List TurnkeyCostVal × Nat) →
    Option (List TurnkeyCostVal × Nat)
  | _, [], pref, revChosen, best =>
    let cost := turnkeyTotalMicroUsd fees pref
    match best with
    | none => some (revChosen.reverse, cost)
    | some (_, bestCost) =>
      if Nat.ble bestCost cost then best else some (revChosen.reverse, cost)
  | remDual, cands :: restCands, pref, revChosen, best =>
    let lb := nodeDualLB fees pref remDual (cands :: restCands)
    let pruned := match best with | none => false | some (_, bestCost) => Nat.ble bestCost lb
    if pruned then best
    else
      let nextDual := match remDual with | [] => [] | _ :: ds => ds
      foldCandsBnb
        (fun curBest c =>
          dualGuidedStageBnBAux fees nextDual restCands
            (TurnkeyCostVal.combine pref c) (c :: revChosen) curBest)
        cands best

/-- Top-level executable **Dual-Guided Branch-and-Bound Solver (`dualGuidedStageBnB`)** (`0` axioms). -/
def dualGuidedStageBnB (fees : List Nat) (dualAlloc : List (List Nat))
    (stageCands : List (List TurnkeyCostVal)) : Option (List TurnkeyCostVal × Nat) :=
  dualGuidedStageBnBAux fees dualAlloc stageCands TurnkeyCostVal.zero [] none

private theorem skuFeederFee_union_eq_add_residual :
    ∀ (fees : List Nat) (a b : SkuMask),
      skuFeederFee fees (skuMaskUnion a b) =
        skuFeederFee fees a + skuFeederFee (residualFees fees a) b
  | [], a, b => by
    rw [skuFeederFee_nil_left, skuFeederFee_nil_left]
    change 0 = 0 + skuFeederFee [] b; rw [skuFeederFee_nil_left]
  | f :: fs, [], b => (Nat.zero_add (skuFeederFee (f :: fs) b)).symm
  | f :: fs, x :: xs, [] => by
    rw [skuMaskUnion_right_nil]; exact (Nat.add_zero (skuFeederFee (f :: fs) (x :: xs))).symm
  | f :: fs, x :: xs, y :: ys => by
    change (if x || y then f else 0) + skuFeederFee fs (skuMaskUnion xs ys) =
      ((if x then f else 0) + skuFeederFee fs xs) +
      ((if y then (if x then 0 else f) else 0) + skuFeederFee (residualFees fs xs) ys)
    rw [skuFeederFee_union_eq_add_residual fs xs ys, _root_.AxiomaticCircuits.shared_248_n_swap_inner_b]
    cases x with
    | true =>
      cases y with
      | true => change f + _ = (f + 0) + _; rw [Nat.add_zero]
      | false => change f + _ = (f + 0) + _; rw [Nat.add_zero]
    | false =>
      cases y with
      | true => change f + _ = (0 + f) + _; rw [Nat.zero_add]
      | false => rfl

private theorem turnkeyTotal_combine_residual (fees : List Nat) (pref tailCost : TurnkeyCostVal) :
    turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine pref tailCost) =
      turnkeyTotalMicroUsd fees pref +
        turnkeyTotalMicroUsd (residualFees fees pref.activeSkus) tailCost := by
  unfold turnkeyTotalMicroUsd TurnkeyCostVal.combine; dsimp only
  rw [skuFeederFee_union_eq_add_residual, _root_.AxiomaticCircuits.shared_248_n_swap_inner_b]

private theorem maskDualVec_pointwiseAdd :
    ∀ (m : SkuMask) (a b : List Nat),
      maskDualVec m (listNatPointwiseAdd a b) =
        listNatPointwiseAdd (maskDualVec m a) (maskDualVec m b)
  | [], _, _ => rfl
  | _ :: _, [], [] => rfl
  | _ :: _, [], _ :: _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | b :: bs, x :: xs, y :: ys => by
    change (if b then 0 else x + y) :: maskDualVec bs (listNatPointwiseAdd xs ys) =
      ((if b then 0 else x) + (if b then 0 else y)) ::
        listNatPointwiseAdd (maskDualVec bs xs) (maskDualVec bs ys)
    rw [maskDualVec_pointwiseAdd bs xs ys]; cases b <;> rfl

private theorem sumWeightVecs_maskDualAlloc (m : SkuMask) :
    ∀ ws : List (List Nat), sumWeightVecs (maskDualAlloc m ws) = maskDualVec m (sumWeightVecs ws)
  | [] => by cases m <;> rfl
  | w :: ws => by
    change listNatPointwiseAdd (maskDualVec m w) (sumWeightVecs (maskDualAlloc m ws)) =
      maskDualVec m (listNatPointwiseAdd w (sumWeightVecs ws))
    rw [sumWeightVecs_maskDualAlloc m ws, maskDualVec_pointwiseAdd m w (sumWeightVecs ws)]

private theorem listNatPointwiseLe_mask_residual :
    ∀ (m : SkuMask) (w fees : List Nat),
      listNatPointwiseLe w fees → listNatPointwiseLe (maskDualVec m w) (residualFees fees m)
  | [], _, fees, h => by cases fees <;> exact h
  | _ :: _, [], _, _ => trivial
  | b :: bs, _ :: xs, [], h => by
    change (if b then 0 else _) = 0 ∧ listNatPointwiseLe (maskDualVec bs xs) []
    refine ⟨?_, listNatPointwiseLe_mask_residual bs xs [] h.2⟩
    rw [h.1]; cases b <;> rfl
  | b :: bs, _ :: xs, _ :: fs, h => by
    change (if b then 0 else _) ≤ (if b then 0 else _) ∧
      listNatPointwiseLe (maskDualVec bs xs) (residualFees fs bs)
    refine ⟨?_, listNatPointwiseLe_mask_residual bs xs fs h.2⟩
    cases b with | true => exact Nat.le_refl 0 | false => exact h.1

private theorem listNatPointwiseLe_tail_of_add :
    ∀ (a b fees : List Nat),
      listNatPointwiseLe (listNatPointwiseAdd a b) fees → listNatPointwiseLe b fees
  | [], _, _, h => h
  | _ :: _, [], _, _ => trivial
  | x :: xs, y :: ys, [], h =>
    ⟨Nat.le_zero.mp (Nat.le_trans (Nat.le_add_left y x) (Nat.le_of_eq h.1)),
     listNatPointwiseLe_tail_of_add xs ys [] h.2⟩
  | x :: xs, y :: ys, _ :: fs, h =>
    ⟨Nat.le_trans (Nat.le_add_left y x) h.1, listNatPointwiseLe_tail_of_add xs ys fs h.2⟩

private theorem maskDualAlloc_length (m : SkuMask) :
    ∀ ws : List (List Nat), (maskDualAlloc m ws).length = ws.length
  | [] => rfl
  | _ :: ws => congrArg Nat.succ (maskDualAlloc_length m ws)

/-- Admissibility of `nodeDualLB`: for ANY dual-feasible `remDual` and ANY suffix completion
    `tail ∈ remCands`, `nodeDualLB` never overestimates exact completed turnkey cost (`0` axioms). -/
theorem nodeDualLB_admissible
    (fees : List Nat) (pref : TurnkeyCostVal)
    (remDual : List (List Nat)) (remCands : List (List TurnkeyCostVal))
    (hLen : remDual.length = remCands.length)
    (hFeas : listNatPointwiseLe (sumWeightVecs remDual) fees)
    (tail : List TurnkeyCostVal) (hTail : TupleInStageCands tail remCands) :
    nodeDualLB fees pref remDual remCands ≤
      turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine pref (combineCostList tail)) := by
  unfold nodeDualLB; rw [turnkeyTotal_combine_residual]; apply Nat.add_le_add_left
  let mDual := maskDualAlloc pref.activeSkus remDual
  have hmLen : mDual.length = remCands.length := (maskDualAlloc_length pref.activeSkus remDual).trans hLen
  have hmFeas : listNatPointwiseLe (sumWeightVecs mDual) (residualFees fees pref.activeSkus) := by
    dsimp only [mDual]; rw [sumWeightVecs_maskDualAlloc]
    exact listNatPointwiseLe_mask_residual pref.activeSkus (sumWeightVecs remDual) fees hFeas
  have hTailLen : tail.length = remCands.length := by
    clear hLen hFeas hmLen hmFeas mDual
    induction tail generalizing remCands with
    | nil => cases remCands with | nil => rfl | cons _ _ => exact nomatch hTail
    | cons _ _ ih => cases remCands with | nil => exact nomatch hTail | cons _ Cs => exact congrArg Nat.succ (ih Cs hTail.2)
  exact Nat.le_trans (decoupledLagrangianLB_le_dualStageCostSum hmLen hTail)
    (((submodular_feeder_primal_dual_gap_and_lagrangian_certificate
      (residualFees fees pref.activeSkus) mDual hmFeas).1 tail (hmLen.trans hTailLen.symm)).2)

private def CostValEquiv (c1 c2 : TurnkeyCostVal) : Prop :=
  c1.unitMicroUsd = c2.unitMicroUsd ∧ skuMaskEquiv c1.activeSkus c2.activeSkus

private theorem combineCostList_append_equiv (xs ys : List TurnkeyCostVal) :
    CostValEquiv (combineCostList (xs ++ ys))
      (TurnkeyCostVal.combine (combineCostList xs) (combineCostList ys)) := by
  induction xs with
  | nil => exact ⟨(Nat.zero_add _).symm, skuMaskEquiv_refl _⟩
  | cons a tl ih =>
    refine ⟨?_, skuMaskEquiv_trans (skuMaskUnion_congr (skuMaskEquiv_refl a.activeSkus) ih.2)
      (skuMaskEquiv_symm (skuMaskUnion_assoc_equiv a.activeSkus (combineCostList tl).activeSkus (combineCostList ys).activeSkus))⟩
    change a.unitMicroUsd + (combineCostList (tl ++ ys)).unitMicroUsd =
      (a.unitMicroUsd + (combineCostList tl).unitMicroUsd) + (combineCostList ys).unitMicroUsd
    rw [ih.1, Nat.add_assoc]; rfl

private theorem turnkeyTotal_congr_costEquiv (fees : List Nat) {c1 c2 : TurnkeyCostVal}
    (h : CostValEquiv c1 c2) : turnkeyTotalMicroUsd fees c1 = turnkeyTotalMicroUsd fees c2 := by
  unfold turnkeyTotalMicroUsd; rw [h.1, skuFeederFee_congr_of_equiv fees h.2]

private theorem costValEquiv_combine {a1 a2 b1 b2 : TurnkeyCostVal}
    (ha : CostValEquiv a1 a2) (hb : CostValEquiv b1 b2) :
    CostValEquiv (TurnkeyCostVal.combine a1 b1) (TurnkeyCostVal.combine a2 b2) :=
  ⟨by unfold TurnkeyCostVal.combine; dsimp only; rw [ha.1, hb.1], skuMaskUnion_congr ha.2 hb.2⟩

private theorem tupleInStageCands_append :
    ∀ {xs ys : List TurnkeyCostVal} {As Bs : List (List TurnkeyCostVal)},
      TupleInStageCands xs As → TupleInStageCands ys Bs → TupleInStageCands (xs ++ ys) (As ++ Bs)
  | [], _, [], _, _, hy => hy
  | [], _, _ :: _, _, hx, _ => nomatch hx
  | _ :: _, _, [], _, hx, _ => nomatch hx
  | _ :: _, _, _ :: _, _, hx, hy => ⟨hx.1, tupleInStageCands_append hx.2 hy⟩

private theorem list_append_assoc_cands :
    ∀ (xs ys zs : List TurnkeyCostVal), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | a :: tl, ys, zs => congrArg (List.cons a) (list_append_assoc_cands tl ys zs)

private theorem list_append_nil_cands : ∀ xs : List TurnkeyCostVal, xs ++ [] = xs
  | [] => rfl
  | a :: tl => congrArg (List.cons a) (list_append_nil_cands tl)

private theorem list_reverseAux_eq_append :
    ∀ (xs acc : List TurnkeyCostVal), List.reverseAux xs acc = List.reverseAux xs [] ++ acc
  | [], _ => rfl
  | a :: tl, acc => by
    change List.reverseAux tl (a :: acc) = List.reverseAux tl [a] ++ acc
    rw [list_reverseAux_eq_append tl (a :: acc), list_reverseAux_eq_append tl [a],
        list_append_assoc_cands]
    rfl

private theorem list_reverse_cons_cands (c : TurnkeyCostVal) (xs : List TurnkeyCostVal) :
    (c :: xs).reverse = xs.reverse ++ [c] :=
  list_reverseAux_eq_append xs [c]

private theorem nat_ble_true_iff_le (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => exact ⟨fun _ => Nat.zero_le b, fun _ => by cases b <;> rfl⟩
  | succ _ ih =>
    cases b with
    | zero => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    | succ b0 =>
      have ⟨h1, h2⟩ := ih b0
      exact ⟨fun h => Nat.succ_le_succ (h1 h), fun h => h2 (Nat.le_of_succ_le_succ h)⟩

private theorem nat_le_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b ≤ a := by
  cases Nat.decLe a b with
  | isTrue hle => have ht := (nat_ble_true_iff_le a b).2 hle; rw [ht] at h; exact nomatch h
  | isFalse hno => exact Nat.le_of_lt (Nat.lt_of_not_ge hno)

private theorem dualGuidedStageBnBAux_exact
    (fees : List Nat) (fullStages : List (List TurnkeyCostVal)) :
    ∀ (remCands : List (List TurnkeyCostVal)) (remDual : List (List Nat))
      (prefStages : List (List TurnkeyCostVal)) (pref : TurnkeyCostVal)
      (revChosen : List TurnkeyCostVal) (best : Option (List TurnkeyCostVal × Nat)),
      fullStages = prefStages ++ remCands →
      remDual.length = remCands.length →
      listNatPointwiseLe (sumWeightVecs remDual) fees →
      TupleInStageCands revChosen.reverse prefStages →
      CostValEquiv pref (combineCostList revChosen.reverse) →
      (∀ sol cost, best = some (sol, cost) →
        TupleInStageCands sol fullStages ∧ cost = turnkeyTotalMicroUsd fees (combineCostList sol)) →
      let res := dualGuidedStageBnBAux fees remDual remCands pref revChosen best
      (∀ sol cost, res = some (sol, cost) →
        TupleInStageCands sol fullStages ∧ cost = turnkeyTotalMicroUsd fees (combineCostList sol)) ∧
      (∀ bSol bCost, best = some (bSol, bCost) →
        ∃ rSol rCost, res = some (rSol, rCost) ∧ rCost ≤ bCost) ∧
      (∀ tail : List TurnkeyCostVal, TupleInStageCands tail remCands →
        ∃ rSol rCost, res = some (rSol, rCost) ∧
          rCost ≤ turnkeyTotalMicroUsd fees (combineCostList (revChosen.reverse ++ tail))) := by
  intro remCands
  induction remCands with
  | nil =>
    intro remDual prefStages pref revChosen best hFull _ _ hPrefIn hPrefEq hBestValid
    have hAppNil : ∀ ls : List (List TurnkeyCostVal), ls ++ [] = ls := by
      intro ls; induction ls with | nil => rfl | cons a _ ih => exact congrArg (List.cons a) ih
    have hFullEq : fullStages = prefStages := by rw [hFull, hAppNil]
    have hPrefCostEq := turnkeyTotal_congr_costEquiv fees hPrefEq
    have hChosenValid : TupleInStageCands revChosen.reverse fullStages ∧
        turnkeyTotalMicroUsd fees pref = turnkeyTotalMicroUsd fees (combineCostList revChosen.reverse) := by
      rw [hFullEq]; exact ⟨hPrefIn, hPrefCostEq⟩
    cases best with
    | none =>
      dsimp only [dualGuidedStageBnBAux]
      refine ⟨fun sol cost hEq => by cases hEq; exact hChosenValid,
              fun _ _ h => (nomatch h), fun tail hTail => ?_⟩
      cases tail with
      | cons _ _ => exact nomatch hTail
      | nil => rw [list_append_nil_cands]; exact ⟨revChosen.reverse, turnkeyTotalMicroUsd fees pref, rfl, Nat.le_of_eq hPrefCostEq⟩
    | some p =>
      rcases p with ⟨bSol, bCost⟩
      dsimp only [dualGuidedStageBnBAux]
      cases hCmp : Nat.ble bCost (turnkeyTotalMicroUsd fees pref) with
      | true =>
        rw [if_pos rfl]
        have hLe := (nat_ble_true_iff_le _ _).1 hCmp
        refine ⟨fun sol cost hEq => hBestValid sol cost hEq,
                fun _ _ h => by cases h; exact ⟨bSol, bCost, rfl, Nat.le_refl bCost⟩,
                fun tail hTail => ?_⟩
        cases tail with
        | cons _ _ => exact nomatch hTail
        | nil => rw [list_append_nil_cands, ← hPrefCostEq]; exact ⟨bSol, bCost, rfl, hLe⟩
      | false =>
        rw [if_neg (fun h => nomatch h)]
        have hLe := nat_le_of_ble_false hCmp
        refine ⟨fun sol cost hEq => by cases hEq; exact hChosenValid,
                fun _ _ h => by cases h; exact ⟨revChosen.reverse, turnkeyTotalMicroUsd fees pref, rfl, hLe⟩,
                fun tail hTail => ?_⟩
        cases tail with
        | cons _ _ => exact nomatch hTail
        | nil => rw [list_append_nil_cands]; exact ⟨revChosen.reverse, turnkeyTotalMicroUsd fees pref, rfl, Nat.le_of_eq hPrefCostEq⟩
  | cons cands restCands ih =>
    intro remDual prefStages pref revChosen best hFull hLen hFeas hPrefIn hPrefEq hBestValid
    cases remDual with
    | nil => exact nomatch hLen
    | cons w ws =>
      have hNextLen : ws.length = restCands.length := Nat.succ.inj hLen
      have hNextFeas : listNatPointwiseLe (sumWeightVecs ws) fees :=
        listNatPointwiseLe_tail_of_add w (sumWeightVecs ws) fees hFeas
      have hFullSplit : fullStages = (prefStages ++ [cands]) ++ restCands := by
        have hAppSingle : ∀ (xs : List (List TurnkeyCostVal)) (a : List TurnkeyCostVal) (ys : List (List TurnkeyCostVal)),
            (xs ++ [a]) ++ ys = xs ++ (a :: ys) := by
          intro xs; induction xs with | nil => intro _ _; rfl | cons x _ ihx => intro a ys; exact congrArg (List.cons x) (ihx a ys)
        rw [hAppSingle, hFull]
      have hExplore :
          let res := foldCandsBnb
            (fun curBest c => dualGuidedStageBnBAux fees ws restCands (TurnkeyCostVal.combine pref c) (c :: revChosen) curBest)
            cands best
          (∀ sol cost, res = some (sol, cost) →
            TupleInStageCands sol fullStages ∧ cost = turnkeyTotalMicroUsd fees (combineCostList sol)) ∧
          (∀ bSol bCost, best = some (bSol, bCost) → ∃ rSol rCost, res = some (rSol, rCost) ∧ rCost ≤ bCost) ∧
          (∀ tail : List TurnkeyCostVal, TupleInStageCands tail (cands :: restCands) →
            ∃ rSol rCost, res = some (rSol, rCost) ∧
              rCost ≤ turnkeyTotalMicroUsd fees (combineCostList (revChosen.reverse ++ tail))) := by
        have hFoldLoop :
            ∀ (cs : List TurnkeyCostVal) (curBest : Option (List TurnkeyCostVal × Nat)),
              (∀ c, c ∈ cs → c ∈ cands) →
              (∀ sol cost, curBest = some (sol, cost) →
                TupleInStageCands sol fullStages ∧ cost = turnkeyTotalMicroUsd fees (combineCostList sol)) →
              let res := foldCandsBnb
                (fun acc c => dualGuidedStageBnBAux fees ws restCands (TurnkeyCostVal.combine pref c) (c :: revChosen) acc)
                cs curBest
              (∀ sol cost, res = some (sol, cost) →
                TupleInStageCands sol fullStages ∧ cost = turnkeyTotalMicroUsd fees (combineCostList sol)) ∧
              (∀ bSol bCost, curBest = some (bSol, bCost) → ∃ rSol rCost, res = some (rSol, rCost) ∧ rCost ≤ bCost) ∧
              (∀ c tailRest, c ∈ cs → TupleInStageCands tailRest restCands →
                ∃ rSol rCost, res = some (rSol, rCost) ∧
                  rCost ≤ turnkeyTotalMicroUsd fees (combineCostList (revChosen.reverse ++ (c :: tailRest)))) := by
          intro cs; induction cs with
          | nil =>
            intro curBest _ hCurValid
            exact ⟨hCurValid, fun bSol bCost hEq => ⟨bSol, bCost, hEq, Nat.le_refl bCost⟩, fun _ _ hc _ => nomatch hc⟩
          | cons c cs' ihCs =>
            intro curBest hSubC hCurValid
            have hRevCons : (c :: revChosen).reverse = revChosen.reverse ++ [c] := list_reverse_cons_cands c revChosen
            have hNextPrefIn : TupleInStageCands (c :: revChosen).reverse (prefStages ++ [cands]) := by
              rw [hRevCons]; exact tupleInStageCands_append hPrefIn ⟨hSubC c (List.Mem.head cs'), trivial⟩
            have hNextPrefEq : CostValEquiv (TurnkeyCostVal.combine pref c) (combineCostList (c :: revChosen).reverse) := by
              rw [hRevCons]
              have hSingleEq : CostValEquiv c (combineCostList [c]) :=
                ⟨(Nat.add_zero c.unitMicroUsd).symm, by
                  change skuMaskEquiv c.activeSkus (skuMaskUnion c.activeSkus [])
                  rw [skuMaskUnion_right_nil]; exact skuMaskEquiv_refl c.activeSkus⟩
              have h1 := costValEquiv_combine hPrefEq hSingleEq
              have h2 := combineCostList_append_equiv revChosen.reverse [c]
              exact ⟨h1.1.trans h2.1.symm, skuMaskEquiv_trans h1.2 (skuMaskEquiv_symm h2.2)⟩
            have hStep := ih ws (prefStages ++ [cands]) (TurnkeyCostVal.combine pref c)
              (c :: revChosen) curBest hFullSplit hNextLen hNextFeas hNextPrefIn hNextPrefEq hCurValid
            have hRest := ihCs
              (dualGuidedStageBnBAux fees ws restCands (TurnkeyCostVal.combine pref c) (c :: revChosen) curBest)
              (fun x hx => hSubC x (List.Mem.tail c hx)) hStep.1
            refine ⟨hRest.1, fun bSol bCost hCurEq => ?_, fun c' tailRest hc' hTailRest => ?_⟩
            · have ⟨mSol, mCost, hMEq, hMLt⟩ := hStep.2.1 bSol bCost hCurEq
              have ⟨rSol, rCost, hREq, hRLt⟩ := hRest.2.1 mSol mCost hMEq
              exact ⟨rSol, rCost, hREq, Nat.le_trans hRLt hMLt⟩
            · cases hc' with
              | head =>
                have ⟨mSol, mCost, hMEq, hMLt⟩ := hStep.2.2 tailRest hTailRest
                have ⟨rSol, rCost, hREq, hRLt⟩ := hRest.2.1 mSol mCost hMEq
                rw [hRevCons, list_append_assoc_cands] at hMLt
                exact ⟨rSol, rCost, hREq, Nat.le_trans hRLt hMLt⟩
              | tail _ hInTail => exact hRest.2.2 c' tailRest hInTail hTailRest
        have hAll := hFoldLoop cands best (fun _ h => h) hBestValid
        refine ⟨hAll.1, hAll.2.1, fun tail hTail => ?_⟩
        cases tail with | nil => exact nomatch hTail | cons c tailRest => exact hAll.2.2 c tailRest hTail.1 hTail.2
      cases best with
      | none =>
        dsimp only [dualGuidedStageBnBAux]
        rw [if_neg (fun h => nomatch h)]
        exact hExplore
      | some p =>
        rcases p with ⟨bSol, bCost⟩
        dsimp only [dualGuidedStageBnBAux]
        cases hBle : Nat.ble bCost (nodeDualLB fees pref (w :: ws) (cands :: restCands)) with
        | true =>
          rw [if_pos rfl]
          have hbLeLb := (nat_ble_true_iff_le _ _).1 hBle
          refine ⟨fun sol cost hEq => hBestValid sol cost hEq,
                  fun _ _ hEq => by cases hEq; exact ⟨bSol, bCost, rfl, Nat.le_refl bCost⟩,
                  fun tail hTail => ⟨bSol, bCost, rfl, ?_⟩⟩
          have hAdm := nodeDualLB_admissible fees pref (w :: ws) (cands :: restCands) hLen hFeas tail hTail
          have hCombEq : turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine pref (combineCostList tail)) =
              turnkeyTotalMicroUsd fees (combineCostList (revChosen.reverse ++ tail)) :=
            (turnkeyTotal_congr_costEquiv fees (costValEquiv_combine hPrefEq ⟨rfl, skuMaskEquiv_refl _⟩)).trans
              (turnkeyTotal_congr_costEquiv fees (combineCostList_append_equiv revChosen.reverse tail)).symm
          rw [← hCombEq]; exact Nat.le_trans hbLeLb hAdm
        | false =>
          rw [if_neg (fun h => nomatch h)]
          exact hExplore

/-- **Theorem TKP-GEN29C (`dual_guided_bnb_exact_with_nonzero_gap`)**:
    Zero-axiom universal exactness of the live dual-bound-tightened branch-and-bound solver
    `dualGuidedStageBnB` even under a strictly positive Lagrangian integrality gap, plus `rfl`
    witness returning exact `some 6000000` (`$6.00`) on `triangleCoverStages`! -/
theorem dual_guided_bnb_exact_with_nonzero_gap :
    (∀ (fees : List Nat) (dualAlloc : List (List Nat)) (stageCands : List (List TurnkeyCostVal)),
      dualAlloc.length = stageCands.length →
      listNatPointwiseLe (sumWeightVecs dualAlloc) fees →
      (∀ opt optCost,
        dualGuidedStageBnB fees dualAlloc stageCands = some (opt, optCost) →
        TupleInStageCands opt stageCands ∧ optCost = turnkeyTotalMicroUsd fees (combineCostList opt)) ∧
      (∀ witness : List TurnkeyCostVal, TupleInStageCands witness stageCands →
        ∃ opt optCost,
          dualGuidedStageBnB fees dualAlloc stageCands = some (opt, optCost) ∧
          TupleInStageCands opt stageCands ∧
          optCost = turnkeyTotalMicroUsd fees (combineCostList opt) ∧
          ∀ cand : List TurnkeyCostVal, TupleInStageCands cand stageCands →
            optCost ≤ turnkeyTotalMicroUsd fees (combineCostList cand))) ∧
    ((dualGuidedStageBnB triangleCoverFeederFees triangleCoverOptDualAlloc triangleCoverStages).map
      Prod.snd = some 6000000) := by
  refine ⟨fun fees dualAlloc stageCands hLen hFeas => ?_, rfl⟩
  have hMain := dualGuidedStageBnBAux_exact fees stageCands stageCands dualAlloc []
    TurnkeyCostVal.zero [] none rfl hLen hFeas trivial ⟨rfl, skuMaskEquiv_refl []⟩
    (fun _ _ h => nomatch h)
  refine ⟨hMain.1, fun witness hWit => ?_⟩
  have ⟨opt, optCost, hRes, _⟩ := hMain.2.2 witness hWit
  have ⟨hOptIn, hOptCost⟩ := hMain.1 opt optCost hRes
  refine ⟨opt, optCost, hRes, hOptIn, hOptCost, fun cand hCand => ?_⟩
  have ⟨opt2, optCost2, hRes2, hLe⟩ := hMain.2.2 cand hCand
  have hEq : some (opt, optCost) = some (opt2, optCost2) := hRes.symm.trans hRes2
  cases hEq; exact hLe

end TurnkeyPcba

end AxiomaticCircuits
