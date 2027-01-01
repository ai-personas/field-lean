import FieldLean.Core.Meta.CategoriesAndDuality
import FieldLean.Hardware.TurnkeyPcbaUniversalCircuitTheory
import FieldLean.Hardware.TurnkeyPcbaLayoutLvs

set_option autoImplicit false

/-!
# Spatial Sheaf Excision, Grothendieck Stackup Fibration, $D_4 \ltimes \mathbb{Z}^2$ Groupoid & Orbifold Collapse (`TKP-SCAL30`–`TKP-SCAL33`)

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`,
`0 warnings`, `0 maxHeartbeats` overrides, `0` thin `equiv`) genuinely **non-thin** categorical
scaling theorems for large-scale multi-layer PCBA / EDA synthesis and sign-off:

1. **TKP-SCAL30 — Spatial Sheaf Excision, Constructive Mayer–Vietoris $H_0$ LVS Pushout & Balanced
   Spatial Tree $O(\log N)$ Gluing**:
   - `CuTile`, `CuCobordismHom`, genuinely non-thin `CuCobordismUCat : UCategory Int`
     (`cuCobordismUCat_non_thin`), and `cuCobordismPrimCountUFunctor`.
   - `spatial_sheaf_drc_excision`: Collar-localized sheaf excision proving that gluing two
     internally DRC-clean tiles across a cut `xCut` with collar half-width `hc ≥ 0` requires
     ONLY collar-to-collar checks (`A_col × B_col`), touching zero interior pairs.
   - `mayer_vietoris_blind_lvs_gluing`: Constructive $H_0$ Mayer–Vietoris pushout preserving
     tag-blind 3D copper connectivity coloring and zero-shorts across arbitrary-length `k`-hop
     walks over `U1 ⊕ U2` with zero re-checking of interior edges.
   - `SpatialBoardTree` and `balanced_spatial_tree_drc_excision`: Hierarchical binary spatial
     partition gluing proving global pairwise diff-net disjointness over `tree.flattenPrims`.

2. **TKP-SCAL31 — Arbitrary-$L$ Grothendieck Stackup Fibration, $O(L)$ Fiber Decoupling, $O(1)$
   Plane-Insertion Pullback & 3D Multi-Plane Rayleigh Conductance**:
   - `MultiLayerPrim`, `MultiLayerVia`, `MultiLayerBoard`, `StackupLayerEmbed`, and genuinely
     non-thin `StackupFibrationUCat : UCategory Nat` (`stackupFibrationUCat_non_thin`).
   - `stackup_fibration_exact_layer_decoupling`: Exact iff (`↔`) decoupling of global multi-layer
     same-layer diff-net DRC into $L$ independent 2D planar fibers `b.prims.filter (·.layer == ℓ)`.
   - `stackup_plane_insertion_preserves_drc_zero_recheck`: Injective stackup upgrading
     (`2L → 4L → 8L → 16L → ...`) with arbitrary fresh single-net solid planes preserves global
     multi-layer DRC unconditionally in $O(1)$ proof steps with zero re-check of existing layers.
   - `multiPlane_rayleigh_parallel_conductance_drop`: Strict multi-plane impedance drop over
     arbitrary `[OrderedField F]` for any non-empty list of positive plane resistances `r :: rs`.

3. **TKP-SCAL32 — Arbitrary Footprints, $D_4 \ltimes \mathbb{Z}^2$ Isometry Groupoid, BGA/QFN
   Lattice Quotient $O(P^2) \to O(1)$ & Minkowski Hull Kan Extension**:
   - `D4Sym`, `RigidMotion2D`, `applyD4Point`, `applyD4Box`, `compRigidMotion`, `invRigidMotion`,
     genuinely non-thin `D4RigidMotionGroupoidUCat : UCategory Unit` with constructive `UIso`
     inverses (`rigidMotion_uIso`, `d4RigidMotionGroupoidUCat_non_thin`).
   - `d4_isometry_preserves_boxDisjoint` and `d4_isometry_preserves_footprint_drc`: Certifying
     any `ArbitraryFootprint` once in local coordinates certifies all placements in $D_4 \ltimes \mathbb{Z}^2$.
   - `bgaGridPads` and `bga_lattice_quotient_o1_drc`: Collapses all $\binom{RC}{2}$ distinct ball
     pairs of an arbitrary $R \times C$ BGA array to a single pitch inequality `padW + cMin ≤ pitch`.
   - `minkowski_hull_disjoint_implies_all_pads_disjoint` and `minkowski_hull_d4_placed_disjoint`:
     $O(1)$ inter-footprint pad separation from bounding-hull disjointness.

4. **TKP-SCAL33 — Symmetry-Quotient / Equivariant Orbifold Collapse for $K$-Channel / $K$-Phase Arrays**:
   - `OrbifoldArrayHom`, genuinely non-thin `OrbifoldArrayUCat : UCategory Nat`
     (`orbifoldArrayUCat_non_thin`), and `orbifoldChannelCountUFunctor`.
   - `replicateChannelArray` and `orbifold_k_array_o1_drc_certification`: Certifies an arbitrary
     $K$-copy translated array globally from a single prototype channel and `W < strideX` in $O(1)$.
   - `orbifold_k_phase_parallel_current_and_impedance`: Exact $K$-fold current sharing, $K$-fold
     ampacity scaling, $K^2$-fold per-phase Joule loss cut, $K$-fold total loss cut, and $K$-fold
     parallel impedance drop over arbitrary `[OrderedField F]` for all `K ≥ 1`.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

open FieldLean.Core

universe u

/-! ## Shared Geometric Predicates on `Box2DUm` -/

/-- Strict axis-aligned 2D geometric separation between two copper boxes (`b1` and `b2` do not touch
    or overlap). Propositional counterpart of `boxDisjointBool`. -/
def boxDisjoint (b1 b2 : Box2DUm) : Prop :=
  b1.x2 < b2.x1 ∨ b2.x2 < b1.x1 ∨ b1.y2 < b2.y1 ∨ b2.y2 < b1.y1

/-- Axis-aligned box containment: `inner` lies completely inside `outer`. -/
def boxContained (inner outer : Box2DUm) : Prop :=
  outer.x1 ≤ inner.x1 ∧ inner.x2 ≤ outer.x2 ∧ outer.y1 ≤ inner.y1 ∧ inner.y2 ≤ outer.y2

/-- Minimum copper-to-copper separation of at least `cMin` (µm) along X or Y. -/
def boxSeparatedBy (cMin : Int) (b1 b2 : Box2DUm) : Prop :=
  b1.x2 + cMin ≤ b2.x1 ∨ b2.x2 + cMin ≤ b1.x1 ∨
  b1.y2 + cMin ≤ b2.y1 ∨ b2.y2 + cMin ≤ b1.y1

/-- Symmetry of strict 2D box disjointness (`0` axioms). -/
theorem boxDisjoint_symm {b1 b2 : Box2DUm} (h : boxDisjoint b1 b2) : boxDisjoint b2 b1 :=
  match h with
  | Or.inl h1 => Or.inr (Or.inl h1)
  | Or.inr (Or.inl h2) => Or.inl h2
  | Or.inr (Or.inr (Or.inl h3)) => Or.inr (Or.inr (Or.inr h3))
  | Or.inr (Or.inr (Or.inr h4)) => Or.inr (Or.inr (Or.inl h4))

/-- Pairwise different-net copper disjointness over tagged 2D primitives `(netId, box)`. -/
def PairwiseDiffNetDisjoint (prims : List (Nat × Box2DUm)) : Prop :=
  ∀ a, a ∈ prims → ∀ b, b ∈ prims → a.1 ≠ b.1 → boxDisjoint a.2 b.2

/-- Cross different-net copper disjointness between two tagged 2D primitive lists. -/
def CrossDiffNetDisjoint (xs ys : List (Nat × Box2DUm)) : Prop :=
  ∀ a, a ∈ xs → ∀ b, b ∈ ys → a.1 ≠ b.1 → boxDisjoint a.2 b.2


/-! ## Part 1 (TKP-SCAL30): Spatial Sheaf Excision, Mayer–Vietoris $H_0$ LVS & Spatial Tree Gluing -/

/-- Axis-aligned 2D copper layout tile with bounding box `[xMin, xMax] × [yMin, yMax]` and
    tagged copper primitives `(netId, box)`. -/
structure CuTile where
  xMin  : Int
  xMax  : Int
  yMin  : Int
  yMax  : Int
  prims : List (Nat × Box2DUm)
deriving DecidableEq

/-- Bounding box of a `CuTile` as a `Box2DUm`. -/
def CuTile.box (t : CuTile) : Box2DUm :=
  { x1 := t.xMin, y1 := t.yMin, x2 := t.xMax, y2 := t.yMax }

/-- Containment invariant: every primitive of tile `t` lies inside `t.box`. -/
def CuTile.primsInTile (t : CuTile) : Prop :=
  ∀ p, p ∈ t.prims → boxContained p.2 t.box

/-- Sum of boundary net tags attached to a spatial tile cobordism. -/
def cuBoundaryTagSum : List Nat → Nat
  | []      => 0
  | n :: ns => n + cuBoundaryTagSum ns

/-- Verified spatial tile cobordism between vertical cut coordinates `x1` and `x2` (`x1 ≤ x2`),
    tracking exact primitive count and boundary tag list. -/
structure CuCobordismHom (x1 x2 : Int) where
  hSpan        : x1 ≤ x2
  primCount    : Nat
  boundaryTags : List Nat

/-- Lift a `CuTile` with valid horizontal span `t.xMin ≤ t.xMax` to a `CuCobordismHom`. -/
def CuTile.toCobordism (t : CuTile) (hSpan : t.xMin ≤ t.xMax) : CuCobordismHom t.xMin t.xMax where
  hSpan        := hSpan
  primCount    := t.prims.length
  boundaryTags := t.prims.map Prod.fst

/-- Spatial concatenation of two adjacent cobordisms `x1 → x2` and `x2 → x3` (`0` axioms). -/
def CuCobordismHom.concat {x1 x2 x3 : Int}
    (f : CuCobordismHom x1 x2) (g : CuCobordismHom x2 x3) : CuCobordismHom x1 x3 where
  hSpan := by
    have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
      cases h with | mk n => exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hElim f.hSpan
    obtain ⟨n, hn⟩ := hElim g.hSpan
    show Int.NonNeg (x3 - x1)
    have hSubAdd : (x3 - x2) + (x2 - x1) = x3 - x1 := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq x3 x2,
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq x2 x1,
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq x3 x1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-x2) x2 (-x1),
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add]
    rw [← hSubAdd, hn, hm]
    exact Int.NonNeg.mk (n + m)
  primCount    := f.primCount + g.primCount
  boundaryTags := f.boundaryTags ++ g.boundaryTags

/-- Boundary tag sum distributes additively across list concatenation (`0` axioms). -/
theorem cuBoundaryTagSum_append (xs ys : List Nat) :
    cuBoundaryTagSum (xs ++ ys) = cuBoundaryTagSum xs + cuBoundaryTagSum ys := by
  induction xs with
  | nil => exact (Nat.zero_add (cuBoundaryTagSum ys)).symm
  | cons a rest ih =>
    change a + cuBoundaryTagSum (rest ++ ys) = (a + cuBoundaryTagSum rest) + cuBoundaryTagSum ys
    rw [ih, Nat.add_assoc]

/-- **Genuinely Non-Thin Copper Tile Cobordism Category (`CuCobordismUCat`)**:
    Objects are vertical cut coordinates `x : Int`; morphisms `x1 ⟶ x2` are verified tile
    cobordisms `CuCobordismHom x1 x2`; composition is spatial concatenation; morphisms are
    equated by exact `(primCount, cuBoundaryTagSum boundaryTags)` (`0` axioms). -/
def CuCobordismUCat : UCategory.{0, 0} Int where
  Hom         := CuCobordismHom
  equiv       := fun f g => f.primCount = g.primCount ∧
                            cuBoundaryTagSum f.boundaryTags = cuBoundaryTagSum g.boundaryTags
  id          := fun x =>
    { hSpan := by
        show Int.NonNeg (x - x)
        rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq,
            _root_.AxiomaticCircuits.shared_881_i_add_right_neg]
        exact Int.NonNeg.mk 0
      primCount    := 0
      boundaryTags := [] }
  comp        := CuCobordismHom.concat
  equiv_refl  := fun _ => ⟨rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  equiv_trans := fun ⟨h1, h2⟩ ⟨k1, k2⟩ => ⟨h1.trans k1, h2.trans k2⟩
  comp_congr  := fun ⟨h1, h2⟩ ⟨k1, k2⟩ =>
    ⟨by change _ + _ = _ + _; rw [h1, k1],
     by change cuBoundaryTagSum (_ ++ _) = cuBoundaryTagSum (_ ++ _)
        rw [cuBoundaryTagSum_append, cuBoundaryTagSum_append, h2, k2]⟩
  id_comp     := fun f =>
    ⟨Nat.zero_add f.primCount, rfl⟩
  comp_id     := fun f =>
    ⟨Nat.add_zero f.primCount,
     by change cuBoundaryTagSum (f.boundaryTags ++ []) = cuBoundaryTagSum f.boundaryTags
        rw [cuBoundaryTagSum_append]; exact Nat.add_zero _⟩
  assoc       := fun f g h =>
    ⟨Nat.add_assoc f.primCount g.primCount h.primCount,
     by change cuBoundaryTagSum ((f.boundaryTags ++ g.boundaryTags) ++ h.boundaryTags) =
               cuBoundaryTagSum (f.boundaryTags ++ (g.boundaryTags ++ h.boundaryTags))
        rw [cuBoundaryTagSum_append, cuBoundaryTagSum_append,
            cuBoundaryTagSum_append, cuBoundaryTagSum_append, Nat.add_assoc]⟩

/-- Non-thin primitive-count functor `CuCobordismUCat ⥤ AdditiveNatMonoidUCat` (`0` axioms). -/
def cuCobordismPrimCountUFunctor : UFunctor CuCobordismUCat AdditiveNatMonoidUCat where
  obj       := fun _ => ()
  map       := fun f => f.primCount
  map_congr := fun h => h.1
  map_id    := fun _ => rfl
  map_comp  := fun _ _ => rfl

/-- **Theorem TKP-SCAL30A (`cuCobordismUCat_non_thin`)**:
    Constructive non-thinness of `CuCobordismUCat`: two cobordisms spanning `0 → 1000` with
    distinct primitive counts (`1` vs `2`) are strictly non-equivalent in `homSetoid` (`0` axioms). -/
theorem cuCobordismUCat_non_thin :
    ∃ (x1 x2 : Int) (f g : CuCobordismUCat.Hom x1 x2),
      ¬ (CuCobordismUCat.homSetoid x1 x2).equiv f g := by
  let hSpan : (0 : Int) ≤ (1000 : Int) := Int.NonNeg.mk 1000
  let f : CuCobordismUCat.Hom 0 1000 := ⟨hSpan, 1, [1]⟩
  let g : CuCobordismUCat.Hom 0 1000 := ⟨hSpan, 2, [1, 2]⟩
  exact ⟨0, 1000, f, g, fun ⟨hCnt, _⟩ => Nat.noConfusion (Nat.succ.inj hCnt)⟩

/-- **Theorem TKP-SCAL30B (`spatial_sheaf_drc_excision`)**:
    Constructive Spatial Sheaf Excision across a vertical cut `xCut` with collar half-width
    `hc ≥ 0` (`0` axioms). Given two tiles `A = A_int ++ A_col` and `B = B_int ++ B_col` where:
    - every interior primitive of `A` lies strictly left of the collar (`a.2.x2 < xCut - hc`),
    - every collar primitive of `A` stays within `a.2.x2 ≤ xCut + hc`,
    - every interior primitive of `B` lies strictly right of the collar (`xCut + hc < b.2.x1`),
    - every collar primitive of `B` stays within `xCut - hc ≤ b.2.x1`,
    - `A` and `B` are each internally pairwise diff-net disjoint, and
    - ONLY the boundary collar lists `A_col` and `B_col` are cross diff-net disjoint,
    then the glued tile `A ++ B` is **globally pairwise diff-net disjoint** with ZERO checks ever
    touching `A_int × B_int`, `A_int × B_col`, or `A_col × B_int`. -/
theorem spatial_sheaf_drc_excision
    (xCut hc : Int) (hHc : 0 ≤ hc)
    (A_int A_col B_int B_col : List (Nat × Box2DUm))
    (hAInt : ∀ a, a ∈ A_int → a.2.x2 < xCut - hc)
    (hACol : ∀ a, a ∈ A_col → a.2.x2 ≤ xCut + hc)
    (hBInt : ∀ b, b ∈ B_int → xCut + hc < b.2.x1)
    (hBCol : ∀ b, b ∈ B_col → xCut - hc ≤ b.2.x1)
    (hA : PairwiseDiffNetDisjoint (A_int ++ A_col))
    (hB : PairwiseDiffNetDisjoint (B_int ++ B_col))
    (hCollar : CrossDiffNetDisjoint A_col B_col) :
    PairwiseDiffNetDisjoint ((A_int ++ A_col) ++ (B_int ++ B_col)) := by
  have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
    cases h with | mk n => exact ⟨n, rfl⟩
  have hSubAdd : ∀ u v w : Int, (w - v) + (v - u) = w - u := fun u v w => by
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w v,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq w u,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
        _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
        _root_.AxiomaticCircuits.shared_149_i_zero_add]
  have hLeTrans : ∀ {u v w : Int}, u ≤ v → v ≤ w → u ≤ w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - u)
    rw [← hSubAdd u v w, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hLtOfLeOfLt : ∀ {u v w : Int}, u ≤ v → v < w → u < w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - (u + 1))
    have hEq : w - (u + 1) = (w - (v + 1)) + (v - u) := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w (v + 1),
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
          _root_.AxiomaticCircuits.shared_781_zi_neg_add v 1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc w (-v + -1) (v + -u),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) (-1) (v + -u),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-1) (v + -u),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) (v + -u) (-1),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          ← _root_.AxiomaticCircuits.shared_781_zi_neg_add u 1,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq w (u + 1)]
    rw [hEq, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hLtOfLtOfLe : ∀ {u v w : Int}, u < v → v ≤ w → u < w := fun h1 h2 => hLeTrans h1 h2
  have hCollarSpan : xCut - hc ≤ xCut + hc := by
    obtain ⟨m, hm⟩ := hElim hHc
    have hHcEq : hc = Int.ofNat m := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq hc 0] at hm
      have hNeg0 : -(0 : Int) = 0 := rfl
      rw [hNeg0, _root_.AxiomaticCircuits.shared_68_ib_add_zero] at hm
      exact hm
    show Int.NonNeg ((xCut + hc) - (xCut - hc))
    have hEq : (xCut + hc) - (xCut - hc) = hc + hc := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq (xCut + hc),
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq xCut hc,
          _root_.AxiomaticCircuits.shared_781_zi_neg_add xCut (-hc),
          _root_.AxiomaticCircuits.shared_713_zi_neg_neg hc,
          _root_.AxiomaticCircuits.shared_235_ib_add_comm xCut hc,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc hc xCut (-xCut + hc),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc xCut (-xCut) hc,
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add]
    rw [hEq, hHcEq]
    exact Int.NonNeg.mk (m + m)
  have hLtOfLt : ∀ {u v : Int}, u < v → u ≤ v := fun {u v} h => by
    obtain ⟨m, hm⟩ := hElim h
    show Int.NonNeg (v - u)
    have hEq : v - u = (v - (u + 1)) + 1 := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq v (u + 1),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v (-u + -1) 1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-u) (-1) 1,
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero,
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hm]
    exact Int.NonNeg.mk (m + 1)
  have hCrossAB : CrossDiffNetDisjoint (A_int ++ A_col) (B_int ++ B_col) := by
    intro a ha b hb hNe
    cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or ha with
    | inl haInt =>
      cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hb with
      | inl hbInt =>
        have h1 : a.2.x2 < xCut + hc := hLtOfLtOfLe (hAInt a haInt) hCollarSpan
        have h2 : a.2.x2 < b.2.x1 := hLtOfLtOfLe h1 (hLtOfLt (hBInt b hbInt))
        exact Or.inl h2
      | inr hbCol =>
        exact Or.inl (hLtOfLtOfLe (hAInt a haInt) (hBCol b hbCol))
    | inr haCol =>
      cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hb with
      | inl hbInt =>
        exact Or.inl (hLtOfLeOfLt (hACol a haCol) (hBInt b hbInt))
      | inr hbCol =>
        exact hCollar a haCol b hbCol hNe
  intro a ha b hb hNe
  cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or ha with
  | inl haA =>
    cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hb with
    | inl hbA => exact hA a haA b hbA hNe
    | inr hbB => exact hCrossAB a haA b hbB hNe
  | inr haB =>
    cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hb with
    | inl hbA => exact boxDisjoint_symm (hCrossAB b hbA a haB (fun h => hNe h.symm))
    | inr hbB => exact hB a haB b hbB hNe

/-- Arbitrary-length `k`-hop copper contact walk over an undirected touching relation `adj`. -/
inductive CopperTouchWalk {V : Type} (adj : V → V → Prop) : Nat → V → V → Prop where
  | zero (v : V) : CopperTouchWalk adj 0 v v
  | step {k : Nat} {u w v : V}
      (hEdge : adj u w) (hRest : CopperTouchWalk adj k w v) :
      CopperTouchWalk adj (k + 1) u v

/-- **Theorem TKP-SCAL30C (`mayer_vietoris_blind_lvs_gluing`)**:
    Constructive Mayer–Vietoris $H_0$ Tag-Blind LVS Pushout (`0` axioms). Given two 3D copper
    primitive regions `U1` (primitives `prim1`, net coloring `c1`) and `U2` (primitives `prim2`,
    net coloring `c2`) with symmetric physical contact `touches : α → α → Prop`, if:
    - `c1` respects every touching edge inside `U1`,
    - `c2` respects every touching edge inside `U2`, and
    - across the glued boundary interface (`u ∈ U1, v ∈ U2`), touching implies `c1 u = c2 v`,
    then the disjoint-union coloring `Sum.elim c1 c2` respects ALL touching edges across
    `U1 ⊕ U2` AND guarantees exact zero-shorts across walks of arbitrary length `k` (no path of
    any length `k` can connect two nodes of different colors across the glued board) with ZERO
    re-checking of interior edges. -/
theorem mayer_vietoris_blind_lvs_gluing
    {α U1 U2 : Type}
    (prim1 : U1 → α) (prim2 : U2 → α)
    (touches : α → α → Prop)
    (c1 : U1 → Nat) (c2 : U2 → Nat)
    (hSymm : ∀ x y : α, touches x y → touches y x)
    (hU1 : ∀ u1 u2 : U1, touches (prim1 u1) (prim1 u2) → c1 u1 = c1 u2)
    (hU2 : ∀ v1 v2 : U2, touches (prim2 v1) (prim2 v2) → c2 v1 = c2 v2)
    (hBdy : ∀ (u : U1) (v : U2), touches (prim1 u) (prim2 v) → c1 u = c2 v) :
    let touchesGlued : (U1 ⊕ U2) → (U1 ⊕ U2) → Prop :=
      fun x y => touches (Sum.elim prim1 prim2 x) (Sum.elim prim1 prim2 y)
    let colorGlued : (U1 ⊕ U2) → Nat := Sum.elim c1 c2
    (∀ x y : U1 ⊕ U2, touchesGlued x y → colorGlued x = colorGlued y) ∧
    (∀ (k : Nat) (x y : U1 ⊕ U2),
      colorGlued x ≠ colorGlued y → ¬ CopperTouchWalk touchesGlued k x y) := by
  intro touchesGlued colorGlued
  have hEdge : ∀ x y : U1 ⊕ U2, touchesGlued x y → colorGlued x = colorGlued y := by
    intro x y hT
    cases x with
    | inl u1 =>
      cases y with
      | inl u2 => exact hU1 u1 u2 hT
      | inr v2 => exact hBdy u1 v2 hT
    | inr v1 =>
      cases y with
      | inl u2 => exact (hBdy u2 v1 (hSymm (prim2 v1) (prim1 u2) hT)).symm
      | inr v2 => exact hU2 v1 v2 hT
  have hWalkEq : ∀ (k : Nat) (x y : U1 ⊕ U2),
      CopperTouchWalk touchesGlued k x y → colorGlued x = colorGlued y := by
    intro k x y hW
    induction hW with
    | zero _ => rfl
    | step hE _ ih => exact (hEdge _ _ hE).trans ih
  exact ⟨hEdge, fun k x y hNe hW => hNe (hWalkEq k x y hW)⟩

/-- Hierarchical binary spatial partition tree for $O(\log N)$ divide-and-conquer PCB gluing. -/
inductive SpatialBoardTree where
  | leaf (x1 x2 : Int) (prims : List (Nat × Box2DUm))
  | node (xCut : Int) (left right : SpatialBoardTree)
deriving DecidableEq

/-- Flatten all tagged copper primitives across a `SpatialBoardTree`. -/
def SpatialBoardTree.flattenPrims : SpatialBoardTree → List (Nat × Box2DUm)
  | .leaf _ _ prims    => prims
  | .node _ left right => left.flattenPrims ++ right.flattenPrims

/-- Leftmost X-coordinate of a `SpatialBoardTree`. -/
def SpatialBoardTree.xMin : SpatialBoardTree → Int
  | .leaf x1 _ _   => x1
  | .node _ left _ => left.xMin

/-- Rightmost X-coordinate of a `SpatialBoardTree`. -/
def SpatialBoardTree.xMax : SpatialBoardTree → Int
  | .leaf _ x2 _    => x2
  | .node _ _ right => right.xMax

/-- Recursive leaf-cleanliness and strict cut-separation predicate on a `SpatialBoardTree`:
    each leaf has a valid horizontal span `[x1, x2]`, is internally pairwise diff-net disjoint,
    and confines its primitives to `[x1, x2]`; each internal node cleanly separates `left.xMax < xCut < right.xMin`. -/
def SpatialBoardTree.ExcisedDrcClean : SpatialBoardTree → Prop
  | .leaf x1 x2 prims =>
      x1 ≤ x2 ∧
      PairwiseDiffNetDisjoint prims ∧
      (∀ p, p ∈ prims → x1 ≤ p.2.x1 ∧ p.2.x2 ≤ x2)
  | .node xCut left right =>
      left.ExcisedDrcClean ∧
      right.ExcisedDrcClean ∧
      left.xMax < xCut ∧
      xCut < right.xMin

/-- **Theorem TKP-SCAL30D (`balanced_spatial_tree_drc_excision`)**:
    Divide-and-conquer hierarchical spatial-tree DRC gluing (`0` axioms): if every leaf of a
    `SpatialBoardTree` is internally pairwise diff-net disjoint inside its span and every internal
    node satisfies `left.xMax < xCut < right.xMin`, then the flattened board `tree.flattenPrims`
    is globally pairwise diff-net disjoint and confined to `[tree.xMin, tree.xMax]`. -/
theorem balanced_spatial_tree_drc_excision (tree : SpatialBoardTree)
    (hClean : tree.ExcisedDrcClean) :
    PairwiseDiffNetDisjoint tree.flattenPrims ∧
    (∀ p, p ∈ tree.flattenPrims → tree.xMin ≤ p.2.x1 ∧ p.2.x2 ≤ tree.xMax) := by
  have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
    cases h with | mk n => exact ⟨n, rfl⟩
  have hSubAdd : ∀ u v w : Int, (w - v) + (v - u) = w - u := fun u v w => by
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w v,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq w u,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
        _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
        _root_.AxiomaticCircuits.shared_149_i_zero_add]
  have hLeTrans : ∀ {u v w : Int}, u ≤ v → v ≤ w → u ≤ w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - u)
    rw [← hSubAdd u v w, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hLtOfLt : ∀ {u v : Int}, u < v → u ≤ v := fun {u v} h => by
    obtain ⟨m, hm⟩ := hElim h
    show Int.NonNeg (v - u)
    have hEq : v - u = (v - (u + 1)) + 1 := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq v (u + 1),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v (-u + -1) 1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-u) (-1) 1,
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero,
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hm]
    exact Int.NonNeg.mk (m + 1)
  have hLtOfLeOfLt : ∀ {u v w : Int}, u ≤ v → v < w → u < w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - (u + 1))
    have hEq : w - (u + 1) = (w - (v + 1)) + (v - u) := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w (v + 1),
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
          _root_.AxiomaticCircuits.shared_781_zi_neg_add v 1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc w (-v + -1) (v + -u),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) (-1) (v + -u),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-1) (v + -u),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) (v + -u) (-1),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          ← _root_.AxiomaticCircuits.shared_781_zi_neg_add u 1,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq w (u + 1)]
    rw [hEq, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hStrong : ∀ t : SpatialBoardTree, t.ExcisedDrcClean →
      t.xMin ≤ t.xMax ∧
      PairwiseDiffNetDisjoint t.flattenPrims ∧
      (∀ p, p ∈ t.flattenPrims → t.xMin ≤ p.2.x1 ∧ p.2.x2 ≤ t.xMax) := by
    intro t
    induction t with
    | leaf x1 x2 prims =>
      intro ⟨hSpan, hDrc, hBnd⟩
      exact ⟨hSpan, hDrc, hBnd⟩
    | node xCut left right ihL ihR =>
      intro ⟨hCL, hCR, hLCut, hCutR⟩
      obtain ⟨hSpanL, hDrcL, hBndL⟩ := ihL hCL
      obtain ⟨hSpanR, hDrcR, hBndR⟩ := ihR hCR
      have hLR : left.xMax < right.xMin := hLeTrans hLCut (hLtOfLt hCutR)
      have hSpan : left.xMin ≤ right.xMax :=
        hLeTrans hSpanL (hLeTrans (hLtOfLt hLR) hSpanR)
      have hDrc : PairwiseDiffNetDisjoint (left.flattenPrims ++ right.flattenPrims) := by
        intro a ha b hb hNe
        cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or ha with
        | inl haL =>
          cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hb with
          | inl hbL => exact hDrcL a haL b hbL hNe
          | inr hbR =>
            have h1 : a.2.x2 < right.xMin := hLtOfLeOfLt (hBndL a haL).2 hLR
            exact Or.inl (hLeTrans h1 (hBndR b hbR).1)
        | inr haR =>
          cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hb with
          | inl hbL =>
            have h1 : b.2.x2 < right.xMin := hLtOfLeOfLt (hBndL b hbL).2 hLR
            exact Or.inr (Or.inl (hLeTrans h1 (hBndR a haR).1))
          | inr hbR => exact hDrcR a haR b hbR hNe
      have hBnd : ∀ p, p ∈ left.flattenPrims ++ right.flattenPrims →
          left.xMin ≤ p.2.x1 ∧ p.2.x2 ≤ right.xMax := by
        intro p hp
        cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hp with
        | inl hpL =>
          exact ⟨(hBndL p hpL).1,
                 hLeTrans (hBndL p hpL).2 (hLeTrans (hLtOfLt hLR) hSpanR)⟩
        | inr hpR =>
          exact ⟨hLeTrans hSpanL (hLeTrans (hLtOfLt hLR) (hBndR p hpR).1),
                 (hBndR p hpR).2⟩
      exact ⟨hSpan, hDrc, hBnd⟩
  have ⟨_, hDrc, hBnd⟩ := hStrong tree hClean
  exact ⟨hDrc, hBnd⟩


/-! ## Part 2 (TKP-SCAL31): Arbitrary-$L$ Grothendieck Stackup Fibration & Multi-Plane Rayleigh -/

/-- Copper primitive on an arbitrary layer index `layer : Nat` of an $L$-layer stackup. -/
structure MultiLayerPrim where
  layer : Nat
  netId : Nat
  box   : Box2DUm
deriving DecidableEq

/-- Through-hole or blind/buried plated via spanning layer indices `[zStart, zEnd]`. -/
structure MultiLayerVia where
  zStart : Nat
  zEnd   : Nat
  netId  : Nat
  box    : Box2DUm
deriving DecidableEq

/-- Arbitrary $L$-layer multi-layer PCB geometry IR (`L = 2, 4, 6, 8, 16, ...`). -/
structure MultiLayerBoard where
  numLayers : Nat
  prims     : List MultiLayerPrim
  vias      : List MultiLayerVia
deriving DecidableEq

/-- Injective layer-embedding morphism `L1 ⟶ L2` mapping `[0 .. L1)` injectively into `[0 .. L2)`. -/
structure StackupLayerEmbed (L1 L2 : Nat) where
  mapLayer : Nat → Nat
  hBounds  : ∀ i, i < L1 → mapLayer i < L2
  hInj     : ∀ i j, i < L1 → j < L1 → mapLayer i = mapLayer j → i = j

/-- **Genuinely Non-Thin Stackup Fibration Category (`StackupFibrationUCat`)**:
    Objects are layer counts `L : Nat`; morphisms `L1 ⟶ L2` are injective layer-embedding maps
    `[0 .. L1) ↪ [0 .. L2)` equated pointwise on `i < L1` (`0` axioms). -/
def StackupFibrationUCat : UCategory.{0, 0} Nat where
  Hom         := StackupLayerEmbed
  equiv       := fun {L1 _} f g => ∀ i, i < L1 → f.mapLayer i = g.mapLayer i
  id          := fun _ =>
    { mapLayer := fun i => i
      hBounds  := fun _ hi => hi
      hInj     := fun _ _ _ _ h => h }
  comp        := fun f g =>
    { mapLayer := fun i => g.mapLayer (f.mapLayer i)
      hBounds  := fun i hi => g.hBounds (f.mapLayer i) (f.hBounds i hi)
      hInj     := fun i j hi hj hEq =>
        f.hInj i j hi hj (g.hInj (f.mapLayer i) (f.mapLayer j) (f.hBounds i hi) (f.hBounds j hj) hEq) }
  equiv_refl  := fun _ _ _ => rfl
  equiv_symm  := fun h i hi => (h i hi).symm
  equiv_trans := fun h1 h2 i hi => (h1 i hi).trans (h2 i hi)
  comp_congr  := fun {_ _ _ _ f2 g1 _} hf hg i hi =>
    (congrArg g1.mapLayer (hf i hi)).trans (hg (f2.mapLayer i) (f2.hBounds i hi))
  id_comp     := fun _ _ _ => rfl
  comp_id     := fun _ _ _ => rfl
  assoc       := fun _ _ _ _ _ => rfl

/-- **Theorem TKP-SCAL31A (`stackupFibrationUCat_non_thin`)**:
    Constructive non-thinness of `StackupFibrationUCat`: upgrading a 2-layer board to a 4-layer
    stackup via outer-layer embedding `(0 ↦ 0, 1 ↦ 3)` vs. adjacent-layer embedding `(0 ↦ 0, 1 ↦ 1)`
    yields two strictly non-equivalent morphisms in `homSetoid 2 4` (`0` axioms). -/
theorem stackupFibrationUCat_non_thin :
    ∃ (L1 L2 : Nat) (f g : StackupFibrationUCat.Hom L1 L2),
      ¬ (StackupFibrationUCat.homSetoid L1 L2).equiv f g := by
  let fOuter : StackupLayerEmbed 2 4 :=
    { mapLayer := fun i => if i == 0 then 0 else 3
      hBounds := fun i hi => by
        cases i with
        | zero => exact by decide
        | succ i0 =>
          cases i0 with
          | zero => exact by decide
          | succ i1 => exact nomatch Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi)
      hInj := fun i j hi hj hEq => by
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j0 =>
            cases j0 with
            | zero => exact Nat.noConfusion hEq
            | succ j1 => exact nomatch Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)
        | succ i0 =>
          cases i0 with
          | zero =>
            cases j with
            | zero => exact Nat.noConfusion hEq
            | succ j0 =>
              cases j0 with
              | zero => rfl
              | succ j1 => exact nomatch Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)
          | succ i1 => exact nomatch Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi) }
  let gTopHalf : StackupLayerEmbed 2 4 :=
    { mapLayer := fun i => i
      hBounds := fun i hi => Nat.le_trans hi (by decide)
      hInj := fun _ _ _ _ h => h }
  refine ⟨2, 4, fOuter, gTopHalf, fun hEq => ?_⟩
  have hAt1 : (3 : Nat) = 1 := hEq 1 (by decide)
  exact Nat.noConfusion (Nat.succ.inj hAt1)

/-- Global multi-layer same-layer different-net DRC cleanliness across all layers of `prims`. -/
def MultiLayerSameLayerDrcClean (prims : List MultiLayerPrim) : Prop :=
  ∀ p, p ∈ prims → ∀ q, q ∈ prims → p.layer = q.layer → p.netId ≠ q.netId → boxDisjoint p.box q.box

/-- 2D Grothendieck fiber of `b.prims` at layer index `ℓ`. -/
def layerFiberPrims (b : MultiLayerBoard) (ℓ : Nat) : List MultiLayerPrim :=
  b.prims.filter (fun p => p.layer == ℓ)

/-- **Theorem TKP-SCAL31B (`stackup_fibration_exact_layer_decoupling`)**:
    Exact Grothendieck fibration decoupling (`0` axioms): assuming all primitives lie in
    `[0 .. b.numLayers)`, global multi-layer same-layer diff-net disjointness over `b.prims`
    holds **if and only if** every 2D planar fiber `b.prims.filter (·.layer == ℓ)` (`ℓ < b.numLayers`)
    is independently pairwise diff-net disjoint ($O(L)$ exact layer decoupling). -/
theorem stackup_fibration_exact_layer_decoupling (b : MultiLayerBoard)
    (hBounds : ∀ p, p ∈ b.prims → p.layer < b.numLayers) :
    MultiLayerSameLayerDrcClean b.prims ↔
      (∀ ℓ : Nat, ℓ < b.numLayers →
        ∀ p, p ∈ layerFiberPrims b ℓ →
        ∀ q, q ∈ layerFiberPrims b ℓ →
        p.netId ≠ q.netId → boxDisjoint p.box q.box) := by
  have hBeqEq : ∀ {a b : Nat}, (a == b) = true → a = b := fun {a b} h => by
    change decide (a = b) = true at h
    unfold decide at h
    cases hD : instDecidableEqNat a b with
    | isTrue heq => exact heq
    | isFalse _ => rw [hD] at h; exact nomatch h
  have hBeqRefl : ∀ a : Nat, (a == a) = true := fun a => by
    change decide (a = a) = true
    unfold decide
    cases hD : instDecidableEqNat a a with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne rfl)
  constructor
  · intro hGlobal ℓ _ p hp q hq hNe
    have ⟨hpM, hpL⟩ := _root_.AxiomaticCircuits.shared_598_mem_of_mem_filter hp
    have ⟨hqM, hqL⟩ := _root_.AxiomaticCircuits.shared_598_mem_of_mem_filter hq
    have hpEq : p.layer = ℓ := hBeqEq hpL
    have hqEq : q.layer = ℓ := hBeqEq hqL
    exact hGlobal p hpM q hqM (hpEq.trans hqEq.symm) hNe
  · intro hFibers p hp q hq hLayer hNe
    have hMemFilter : ∀ (ℓ : Nat) (xs : List MultiLayerPrim) (x : MultiLayerPrim),
        x ∈ xs → x.layer = ℓ → x ∈ xs.filter (fun y => y.layer == ℓ) := by
      intro ℓ xs x hx hxL
      induction xs with
      | nil => exact nomatch hx
      | cons hd tl ih =>
        cases hx with
        | head =>
          unfold List.filter
          have hBeq : (x.layer == ℓ) = true := by
            rw [hxL]; exact hBeqRefl ℓ
          rw [hBeq]
          exact List.Mem.head _
        | tail _ hxTl =>
          unfold List.filter
          cases (hd.layer == ℓ) with
          | true => exact List.Mem.tail _ (ih hxTl)
          | false => exact ih hxTl
    have hpF : p ∈ layerFiberPrims b p.layer := hMemFilter p.layer b.prims p hp rfl
    have hqF : q ∈ layerFiberPrims b p.layer := hMemFilter p.layer b.prims q hq hLayer.symm
    exact hFibers p.layer (hBounds p hp) p hpF q hqF hNe

/-- Push forward a multi-layer primitive list along an injective stackup embedding `emb`. -/
def liftPrimsAlongStackup {L1 L2 : Nat} (emb : StackupLayerEmbed L1 L2)
    (prims : List MultiLayerPrim) : List MultiLayerPrim :=
  prims.map fun p => { p with layer := emb.mapLayer p.layer }

/-- Validity of fresh single-net solid planes (e.g., `GND` / `PWR` shielding planes) inserted on
    layers strictly outside the image of `emb : L1 ↪ L2`. -/
def FreshSingleNetPlanes {L1 L2 : Nat} (emb : StackupLayerEmbed L1 L2)
    (planes : List MultiLayerPrim) : Prop :=
  (∀ pl, pl ∈ planes → pl.layer < L2) ∧
  (∀ pl, pl ∈ planes → ∀ i, i < L1 → emb.mapLayer i ≠ pl.layer) ∧
  (∀ pl1, pl1 ∈ planes → ∀ pl2, pl2 ∈ planes → pl1.layer = pl2.layer → pl1.netId = pl2.netId)

/-- **Theorem TKP-SCAL31C (`stackup_plane_insertion_preserves_drc_zero_recheck`)**:
    $O(1)$ Stackup Plane-Insertion Pullback (`0` axioms): for ANY injective layer embedding
    `emb : b.numLayers ↪ L2` (e.g. `2L → 4L → 8L → 16L`) and ANY fresh single-net solid planes
    strictly on unused layers `ℓ ∉ Im(emb)`, lifting existing primitives via
    `p ↦ { p with layer := emb.mapLayer p.layer }` and appending `freshPlanes` preserves both
    layer bounds (`< L2`) and global multi-layer DRC **unconditionally with ZERO re-check of
    existing layers**. -/
theorem stackup_plane_insertion_preserves_drc_zero_recheck
    (b : MultiLayerBoard)
    (hBounds : ∀ p, p ∈ b.prims → p.layer < b.numLayers)
    (hClean : MultiLayerSameLayerDrcClean b.prims)
    {L2 : Nat} (emb : StackupLayerEmbed b.numLayers L2)
    (freshPlanes : List MultiLayerPrim)
    (hFresh : FreshSingleNetPlanes emb freshPlanes) :
    let upgraded := liftPrimsAlongStackup emb b.prims ++ freshPlanes
    (∀ p, p ∈ upgraded → p.layer < L2) ∧
    MultiLayerSameLayerDrcClean upgraded := by
  intro upgraded
  have hMemMap : ∀ (xs : List MultiLayerPrim) (y : MultiLayerPrim),
      y ∈ liftPrimsAlongStackup emb xs →
      ∃ x, x ∈ xs ∧ { x with layer := emb.mapLayer x.layer } = y := by
    intro xs y hy
    induction xs with
    | nil => exact nomatch hy
    | cons hd tl ih =>
      cases hy with
      | head => exact ⟨hd, List.Mem.head _, rfl⟩
      | tail _ hyTl =>
        obtain ⟨x, hx, hxEq⟩ := ih hyTl
        exact ⟨x, List.Mem.tail _ hx, hxEq⟩
  have hUpBounds : ∀ p, p ∈ upgraded → p.layer < L2 := by
    intro p hp
    cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hp with
    | inl hpOld =>
      obtain ⟨p0, hp0, hpEq⟩ := hMemMap b.prims p hpOld
      rw [← hpEq]
      exact emb.hBounds p0.layer (hBounds p0 hp0)
    | inr hpNew =>
      exact hFresh.1 p hpNew
  have hUpClean : MultiLayerSameLayerDrcClean upgraded := by
    intro p hp q hq hLayer hNe
    cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hp with
    | inl hpOld =>
      obtain ⟨p0, hp0, hpEq⟩ := hMemMap b.prims p hpOld
      cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hq with
      | inl hqOld =>
        obtain ⟨q0, hq0, hqEq⟩ := hMemMap b.prims q hqOld
        rw [← hpEq, ← hqEq] at hLayer hNe ⊢
        have hOrigLayer : p0.layer = q0.layer :=
          emb.hInj p0.layer q0.layer (hBounds p0 hp0) (hBounds q0 hq0) hLayer
        exact hClean p0 hp0 q0 hq0 hOrigLayer hNe
      | inr hqNew =>
        rw [← hpEq] at hLayer
        exact False.elim (hFresh.2.1 q hqNew p0.layer (hBounds p0 hp0) hLayer)
    | inr hpNew =>
      cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hq with
      | inl hqOld =>
        obtain ⟨q0, hq0, hqEq⟩ := hMemMap b.prims q hqOld
        rw [← hqEq] at hLayer
        exact False.elim (hFresh.2.1 p hpNew q0.layer (hBounds q0 hq0) hLayer.symm)
      | inr hqNew =>
        exact False.elim (hNe (hFresh.2.2 p hpNew q hqNew hLayer))
  exact ⟨hUpBounds, hUpClean⟩

/-- Well-formedness of a multi-layer via inside an `numLayers`-layer stackup (`zStart ≤ zEnd < numLayers`). -/
def MultiLayerVia.wellFormed (numLayers : Nat) (v : MultiLayerVia) : Prop :=
  v.zStart ≤ v.zEnd ∧ v.zEnd < numLayers

/-- Predicate that a multi-layer via `v` physically spans layer index `ℓ` (`zStart ≤ ℓ ≤ zEnd`). -/
def MultiLayerVia.spansLayer (v : MultiLayerVia) (ℓ : Nat) : Prop :=
  v.zStart ≤ ℓ ∧ ℓ ≤ v.zEnd

/-- Well-formedness of all vias on a `MultiLayerBoard`. -/
def MultiLayerBoard.viasWellFormed (b : MultiLayerBoard) : Prop :=
  ∀ v, v ∈ b.vias → v.wellFormed b.numLayers

/-- Lift every multi-layer via along a stackup layer embedding `emb` by remapping `[zStart, zEnd]`. -/
def liftViasAlongStackup {L1 L2 : Nat} (emb : StackupLayerEmbed L1 L2)
    (vias : List MultiLayerVia) : List MultiLayerVia :=
  vias.map fun v => { v with zStart := emb.mapLayer v.zStart, zEnd := emb.mapLayer v.zEnd }

/-- **Theorem TKP-SCAL31E (`stackup_monotone_via_lifting_preserves_spans`)**:
    Under any monotone injective stackup embedding `emb : b.numLayers ↪ L2` (such as upgrading
    `2L → 4L → 8L` while preserving top-to-bottom stack order), lifting all board vias via
    `liftViasAlongStackup emb b.vias` preserves via well-formedness in `L2` and maps every
    spanned layer `ℓ` of via `v` into a spanned layer `emb.mapLayer ℓ` of the lifted via (`0` axioms). -/
theorem stackup_monotone_via_lifting_preserves_spans
    (b : MultiLayerBoard)
    (hViasWF : b.viasWellFormed)
    {L2 : Nat} (emb : StackupLayerEmbed b.numLayers L2)
    (hMono : ∀ i j : Nat, i < b.numLayers → j < b.numLayers → i ≤ j → emb.mapLayer i ≤ emb.mapLayer j) :
    (∀ v', v' ∈ liftViasAlongStackup emb b.vias → v'.wellFormed L2) ∧
    (∀ v, v ∈ b.vias → ∀ ℓ : Nat, v.spansLayer ℓ →
      ({ v with zStart := emb.mapLayer v.zStart, zEnd := emb.mapLayer v.zEnd } : MultiLayerVia).spansLayer
        (emb.mapLayer ℓ) ∧
      ({ v with zStart := emb.mapLayer v.zStart, zEnd := emb.mapLayer v.zEnd } : MultiLayerVia) ∈
        liftViasAlongStackup emb b.vias) := by
  have hMemMap : ∀ (xs : List MultiLayerVia) (y : MultiLayerVia),
      y ∈ liftViasAlongStackup emb xs →
      ∃ v, v ∈ xs ∧ { v with zStart := emb.mapLayer v.zStart, zEnd := emb.mapLayer v.zEnd } = y := by
    intro xs y hy
    induction xs with
    | nil => exact nomatch hy
    | cons hd tl ih =>
      cases hy with
      | head => exact ⟨hd, List.Mem.head _, rfl⟩
      | tail _ hyTl =>
        obtain ⟨v, hv, hvEq⟩ := ih hyTl
        exact ⟨v, List.Mem.tail _ hv, hvEq⟩
  have hMapMem : ∀ (xs : List MultiLayerVia) (v : MultiLayerVia),
      v ∈ xs →
      ({ v with zStart := emb.mapLayer v.zStart, zEnd := emb.mapLayer v.zEnd } : MultiLayerVia) ∈
        liftViasAlongStackup emb xs := by
    intro xs v hv
    induction xs with
    | nil => exact nomatch hv
    | cons hd tl ih =>
      cases hv with
      | head => exact List.Mem.head _
      | tail _ hvTl => exact List.Mem.tail _ (ih hvTl)
  constructor
  · intro v' hv'
    obtain ⟨v, hv, hvEq⟩ := hMemMap b.vias v' hv'
    obtain ⟨hStartLeEnd, hEndLt⟩ := hViasWF v hv
    have hStartLt : v.zStart < b.numLayers := Nat.le_trans (Nat.succ_le_succ hStartLeEnd) hEndLt
    rw [← hvEq]
    exact ⟨hMono v.zStart v.zEnd hStartLt hEndLt hStartLeEnd, emb.hBounds v.zEnd hEndLt⟩
  · intro v hv ℓ ⟨hLo, hHi⟩
    obtain ⟨hStartLeEnd, hEndLt⟩ := hViasWF v hv
    have hStartLt : v.zStart < b.numLayers := Nat.le_trans (Nat.succ_le_succ hStartLeEnd) hEndLt
    have hEllLt : ℓ < b.numLayers := Nat.le_trans (Nat.succ_le_succ hHi) hEndLt
    exact ⟨⟨hMono v.zStart ℓ hStartLt hEllLt hLo, hMono ℓ v.zEnd hEllLt hEndLt hHi⟩,
           hMapMem b.vias v hv⟩

/-- Total parallel conductance `G = ∑ inv(r_i)` of a list of plane resistances over `[OrderedField F]`. -/
def sumConductance {F : Type u} [OrderedField F] : List F → F
  | []      => 0
  | r :: rs => inv r + sumConductance rs

/-- Effective 3D multi-plane parallel resistance `R_3D = inv (sumConductance rs)`. -/
def effectiveMultiPlaneRes {F : Type u} [OrderedField F] (rs : List F) : F :=
  inv (sumConductance rs)

/-- **Theorem TKP-SCAL31D (`multiPlane_rayleigh_parallel_conductance_drop`)**:
    3D Multi-Plane Rayleigh Parallel Conductance & Strict Impedance Drop (`0` axioms):
    over arbitrary `[OrderedField F]`, for any non-empty list of positive plane resistances
    `r :: rs` (`0 < r`, `∀ x ∈ rs, 0 < x`), letting `r3D := effectiveMultiPlaneRes (r :: rs)`:
    1. `0 < r3D`,
    2. `r3D ≤ r`, and
    3. whenever `rs ≠ []`, **`r3D < r` AND `∀ x ∈ rs, r3D < x`** (strict impedance drop for
       arbitrary $L$-plane stitching). -/
theorem multiPlane_rayleigh_parallel_conductance_drop
    {F : Type u} [OrderedField F]
    (r : F) (rs : List F)
    (hr : (0 : F) < r) (hrs : ∀ x, x ∈ rs → (0 : F) < x) :
    let r3D := effectiveMultiPlaneRes (r :: rs)
    (0 : F) < r3D ∧ r3D ≤ r ∧
    (rs ≠ [] → r3D < r ∧ ∀ x, x ∈ rs → r3D < x) := by
  intro r3D
  have hInvInv : ∀ {a : F}, (0 : F) < a → inv (inv a) = a := fun {a} ha => by
    have h1 : inv (inv a) * inv a = 1 := inv_mul_cancel (ne_of_gt (inv_pos ha))
    have h2 : inv (inv a) * (inv a * a) = 1 * a := by
      rw [← mul_assoc, h1]
    rw [inv_mul_cancel (ne_of_gt ha), mul_one, one_mul] at h2
    exact h2
  have hInvLtOfLt : ∀ {a b : F}, (0 : F) < b → b < a → inv a < inv b := fun {a b} hb hba => by
    have ha : (0 : F) < a := OrderedField.lt_trans hb hba
    have hInvAPos : (0 : F) < inv a := inv_pos ha
    have hInvBPos : (0 : F) < inv b := inv_pos hb
    have h1 : b * inv a < a * inv a :=
      _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hba hInvAPos
    rw [mul_inv_cancel (ne_of_gt ha)] at h1
    have h2 : (b * inv a) * inv b < 1 * inv b :=
      _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right h1 hInvBPos
    rw [one_mul, mul_comm b (inv a), mul_assoc (inv a) b (inv b),
        mul_inv_cancel (ne_of_gt hb), mul_one] at h2
    exact h2
  have hInvLeOfLe : ∀ {a b : F}, (0 : F) < b → b ≤ a → inv a ≤ inv b := fun {a b} hb hle => by
    cases (OrderedField.le_def b a).1 hle with
    | inl hlt => exact le_of_lt (hInvLtOfLt hb hlt)
    | inr heq => rw [heq]; exact le_refl (inv a)
  have hSumNonneg : ∀ (ls : List F), (∀ x, x ∈ ls → (0 : F) < x) → (0 : F) ≤ sumConductance ls := by
    intro ls
    induction ls with
    | nil => intro _; exact le_refl 0
    | cons a tl ih =>
      intro hAll
      unfold sumConductance
      exact add_nonneg (le_of_lt (inv_pos (hAll a (List.Mem.head _))))
        (ih (fun x hx => hAll x (List.Mem.tail _ hx)))
  have hSumPosOfNeNil : ∀ (ls : List F), ls ≠ [] → (∀ x, x ∈ ls → (0 : F) < x) →
      (0 : F) < sumConductance ls := by
    intro ls hNe hAll
    cases ls with
    | nil => exact False.elim (hNe rfl)
    | cons a tl =>
      unfold sumConductance
      have hA : (0 : F) < inv a := inv_pos (hAll a (List.Mem.head _))
      have hTl : (0 : F) ≤ sumConductance tl := hSumNonneg tl (fun x hx => hAll x (List.Mem.tail _ hx))
      have hStep : inv a + (0 : F) ≤ inv a + sumConductance tl :=
        _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (inv a)) hTl
      rw [add_zero] at hStep
      exact _root_.AxiomaticCircuits.ord_lt_of_lt_of_le hA hStep
  have hMemLeSum : ∀ (ls : List F), (∀ x, x ∈ ls → (0 : F) < x) →
      ∀ x, x ∈ ls → inv x ≤ sumConductance ls := by
    intro ls
    induction ls with
    | nil => intro _ x hx; exact nomatch hx
    | cons a tl ih =>
      intro hAll x hx
      unfold sumConductance
      cases hx with
      | head =>
        have hTl := hSumNonneg tl (fun y hy => hAll y (List.Mem.tail _ hy))
        have hLe := _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (inv a)) hTl
        rw [add_zero] at hLe
        exact hLe
      | tail _ hxTl =>
        have hA := le_of_lt (inv_pos (hAll a (List.Mem.head _)))
        have hIH := ih (fun y hy => hAll y (List.Mem.tail _ hy)) x hxTl
        have hLe := _root_.AxiomaticCircuits.hyst_add_le_add hA hIH
        rw [zero_add] at hLe
        exact hLe
  have hInvRPos : (0 : F) < inv r := inv_pos hr
  have hRsNonneg : (0 : F) ≤ sumConductance rs := hSumNonneg rs hrs
  have hInvRLeTotal : inv r ≤ sumConductance (r :: rs) := by
    unfold sumConductance
    have hLe := _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (inv r)) hRsNonneg
    rw [add_zero] at hLe
    exact hLe
  have hTotalPos : (0 : F) < sumConductance (r :: rs) :=
    _root_.AxiomaticCircuits.ord_lt_of_lt_of_le hInvRPos hInvRLeTotal
  have hR3DPos : (0 : F) < r3D := inv_pos hTotalPos
  have hR3DLeR : r3D ≤ r := by
    have h := hInvLeOfLe hInvRPos hInvRLeTotal
    rw [hInvInv hr] at h
    exact h
  have hStrict : rs ≠ [] → r3D < r ∧ ∀ x, x ∈ rs → r3D < x := by
    intro hNe
    have hRsPos : (0 : F) < sumConductance rs := hSumPosOfNeNil rs hNe hrs
    have hInvRLtTotal : inv r < sumConductance (r :: rs) := by
      unfold sumConductance
      have h := OrderedField.add_lt_add_left hRsPos (inv r)
      change inv r + (0 : F) < inv r + sumConductance rs at h
      rw [add_zero] at h
      exact h
    have hR3DLtR : r3D < r := by
      have h := hInvLtOfLt hInvRPos hInvRLtTotal
      rw [hInvInv hr] at h
      exact h
    have hR3DLtX : ∀ x, x ∈ rs → r3D < x := by
      intro x hx
      have hxPos : (0 : F) < x := hrs x hx
      have hInvXPos : (0 : F) < inv x := inv_pos hxPos
      have hInvXLeRs : inv x ≤ sumConductance rs := hMemLeSum rs hrs x hx
      have hInvXLtTotal : inv x < sumConductance (r :: rs) := by
        unfold sumConductance
        have h1 : inv x + (0 : F) < inv x + inv r :=
          OrderedField.add_lt_add_left hInvRPos (inv x)
        rw [add_zero, add_comm (inv x) (inv r)] at h1
        have h2 : inv r + inv x ≤ inv r + sumConductance rs :=
          _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (inv r)) hInvXLeRs
        exact _root_.AxiomaticCircuits.ord_lt_of_lt_of_le h1 h2
      have h := hInvLtOfLt hInvXPos hInvXLtTotal
      rw [hInvInv hxPos] at h
      exact h
    exact ⟨hR3DLtR, hR3DLtX⟩
  exact ⟨hR3DPos, hR3DLeR, hStrict⟩


/-! ## Part 3 (TKP-SCAL32): $D_4 \ltimes \mathbb{Z}^2$ Groupoid, Arbitrary Footprints, BGA Quotient & Minkowski Hulls -/

/-- The 8-element dihedral symmetry group `D_4` of orthogonal 2D plane isometries. -/
inductive D4Sym where
  | rot0
  | rot90
  | rot180
  | rot270
  | flipX
  | flipY
  | flipDiag
  | flipAntiDiag
deriving DecidableEq

/-- Diagrammatic composition `s1 ≫ s2` in `D_4` (apply `s1` first, then `s2`). -/
def D4Sym.thenApply : D4Sym → D4Sym → D4Sym
  | .rot0, s2 => s2
  | .rot90, .rot0 => .rot90
  | .rot90, .rot90 => .rot180
  | .rot90, .rot180 => .rot270
  | .rot90, .rot270 => .rot0
  | .rot90, .flipX => .flipDiag
  | .rot90, .flipY => .flipAntiDiag
  | .rot90, .flipDiag => .flipY
  | .rot90, .flipAntiDiag => .flipX
  | .rot180, .rot0 => .rot180
  | .rot180, .rot90 => .rot270
  | .rot180, .rot180 => .rot0
  | .rot180, .rot270 => .rot90
  | .rot180, .flipX => .flipY
  | .rot180, .flipY => .flipX
  | .rot180, .flipDiag => .flipAntiDiag
  | .rot180, .flipAntiDiag => .flipDiag
  | .rot270, .rot0 => .rot270
  | .rot270, .rot90 => .rot0
  | .rot270, .rot180 => .rot90
  | .rot270, .rot270 => .rot180
  | .rot270, .flipX => .flipAntiDiag
  | .rot270, .flipY => .flipDiag
  | .rot270, .flipDiag => .flipX
  | .rot270, .flipAntiDiag => .flipY
  | .flipX, .rot0 => .flipX
  | .flipX, .rot90 => .flipAntiDiag
  | .flipX, .rot180 => .flipY
  | .flipX, .rot270 => .flipDiag
  | .flipX, .flipX => .rot0
  | .flipX, .flipY => .rot180
  | .flipX, .flipDiag => .rot270
  | .flipX, .flipAntiDiag => .rot90
  | .flipY, .rot0 => .flipY
  | .flipY, .rot90 => .flipDiag
  | .flipY, .rot180 => .flipX
  | .flipY, .rot270 => .flipAntiDiag
  | .flipY, .flipX => .rot180
  | .flipY, .flipY => .rot0
  | .flipY, .flipDiag => .rot90
  | .flipY, .flipAntiDiag => .rot270
  | .flipDiag, .rot0 => .flipDiag
  | .flipDiag, .rot90 => .flipX
  | .flipDiag, .rot180 => .flipAntiDiag
  | .flipDiag, .rot270 => .flipY
  | .flipDiag, .flipX => .rot90
  | .flipDiag, .flipY => .rot270
  | .flipDiag, .flipDiag => .rot0
  | .flipDiag, .flipAntiDiag => .rot180
  | .flipAntiDiag, .rot0 => .flipAntiDiag
  | .flipAntiDiag, .rot90 => .flipY
  | .flipAntiDiag, .rot180 => .flipDiag
  | .flipAntiDiag, .rot270 => .flipX
  | .flipAntiDiag, .flipX => .rot270
  | .flipAntiDiag, .flipY => .rot90
  | .flipAntiDiag, .flipDiag => .rot180
  | .flipAntiDiag, .flipAntiDiag => .rot0

/-- Group inverse in `D_4`. -/
def D4Sym.inv : D4Sym → D4Sym
  | .rot0         => .rot0
  | .rot90        => .rot270
  | .rot180       => .rot180
  | .rot270       => .rot90
  | .flipX        => .flipX
  | .flipY        => .flipY
  | .flipDiag     => .flipDiag
  | .flipAntiDiag => .flipAntiDiag

/-- Linear action of `D4Sym` on an integer micrometer coordinate `(x, y) ∈ ℤ²`. -/
def applyD4Linear (s : D4Sym) (p : Int × Int) : Int × Int :=
  match s with
  | .rot0         => (p.1, p.2)
  | .rot90        => (-p.2, p.1)
  | .rot180       => (-p.1, -p.2)
  | .rot270       => (p.2, -p.1)
  | .flipX        => (-p.1, p.2)
  | .flipY        => (p.1, -p.2)
  | .flipDiag     => (p.2, p.1)
  | .flipAntiDiag => (-p.2, -p.1)

/-- Element of the planar rigid-motion semidirect product group `D_4 ⋉ ℤ²`:
    `p ↦ applyD4Linear sym p + (tx, ty)`. -/
structure RigidMotion2D where
  sym : D4Sym
  tx  : Int
  ty  : Int
deriving DecidableEq

/-- Apply a rigid motion `m ∈ D_4 ⋉ ℤ²` to a 2D integer point `(x, y)`. -/
def applyD4Point (m : RigidMotion2D) (p : Int × Int) : Int × Int :=
  let q := applyD4Linear m.sym p
  (q.1 + m.tx, q.2 + m.ty)

/-- Orientation-preserving action of `RigidMotion2D` on an axis-aligned `Box2DUm`
    (swapping bounds whenever an axis is negated so `x1 ≤ x2` and `y1 ≤ y2` are preserved). -/
def applyD4Box (m : RigidMotion2D) (b : Box2DUm) : Box2DUm :=
  let lin : Box2DUm :=
    match m.sym with
    | .rot0         => { x1 := b.x1,  y1 := b.y1,  x2 := b.x2,  y2 := b.y2 }
    | .rot90        => { x1 := -b.y2, y1 := b.x1,  x2 := -b.y1, y2 := b.x2 }
    | .rot180       => { x1 := -b.x2, y1 := -b.y2, x2 := -b.x1, y2 := -b.y1 }
    | .rot270       => { x1 := b.y1,  y1 := -b.x2, x2 := b.y2,  y2 := -b.x1 }
    | .flipX        => { x1 := -b.x2, y1 := b.y1,  x2 := -b.x1, y2 := b.y2 }
    | .flipY        => { x1 := b.x1,  y1 := -b.y2, x2 := b.x2,  y2 := -b.y1 }
    | .flipDiag     => { x1 := b.y1,  y1 := b.x1,  x2 := b.y2,  y2 := b.x2 }
    | .flipAntiDiag => { x1 := -b.y2, y1 := -b.x2, x2 := -b.y1, y2 := -b.x1 }
  { x1 := lin.x1 + m.tx, y1 := lin.y1 + m.ty, x2 := lin.x2 + m.tx, y2 := lin.y2 + m.ty }

/-- Diagrammatic composition `m1 ≫ m2` in `D_4 ⋉ ℤ²` (apply `m1`, then `m2`). -/
def compRigidMotion (m1 m2 : RigidMotion2D) : RigidMotion2D :=
  let t1' := applyD4Linear m2.sym (m1.tx, m1.ty)
  { sym := m1.sym.thenApply m2.sym
    tx  := t1'.1 + m2.tx
    ty  := t1'.2 + m2.ty }

/-- Constructive group inverse in `D_4 ⋉ ℤ²`. -/
def invRigidMotion (m : RigidMotion2D) : RigidMotion2D :=
  let sInv := m.sym.inv
  let tInv := applyD4Linear sInv (-m.tx, -m.ty)
  { sym := sInv
    tx  := tInv.1
    ty  := tInv.2 }

/-- Linear action of `D4Sym` respects `D4Sym.thenApply` (`0` axioms). -/
theorem applyD4Linear_thenApply (s1 s2 : D4Sym) (p : Int × Int) :
    applyD4Linear (s1.thenApply s2) p = applyD4Linear s2 (applyD4Linear s1 p) := by
  cases s1 <;> cases s2 <;>
    dsimp only [D4Sym.thenApply, applyD4Linear] <;>
    try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg] <;>
    try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg] <;>
    rfl

/-- Linear action of `D4Sym` is additive on `ℤ²` (`0` axioms). -/
theorem applyD4Linear_add (s : D4Sym) (x1 y1 x2 y2 : Int) :
    applyD4Linear s (x1 + x2, y1 + y2) =
      ((applyD4Linear s (x1, y1)).1 + (applyD4Linear s (x2, y2)).1,
       (applyD4Linear s (x1, y1)).2 + (applyD4Linear s (x2, y2)).2) := by
  cases s <;> dsimp only [applyD4Linear] <;>
    try rw [_root_.AxiomaticCircuits.shared_781_zi_neg_add] <;>
    try rw [_root_.AxiomaticCircuits.shared_781_zi_neg_add]

/-- Point action of `RigidMotion2D` is a faithful monoid/group action (`0` axioms). -/
theorem applyD4Point_comp (m1 m2 : RigidMotion2D) (p : Int × Int) :
    applyD4Point (compRigidMotion m1 m2) p = applyD4Point m2 (applyD4Point m1 p) := by
  unfold applyD4Point compRigidMotion
  dsimp only
  rw [applyD4Linear_thenApply, applyD4Linear_add]
  dsimp only
  rw [_root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
      _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc]

/-- **Genuinely Non-Thin Rigid-Motion Groupoid (`D4RigidMotionGroupoidUCat`)**:
    One-object delooping groupoid of `D_4 ⋉ ℤ²` with exact structural equality `m1 = m2` (`0` axioms). -/
def D4RigidMotionGroupoidUCat : UCategory.{0, 0} Unit where
  Hom         := fun _ _ => RigidMotion2D
  equiv       := fun m1 m2 => m1 = m2
  id          := fun _ => { sym := .rot0, tx := 0, ty := 0 }
  comp        := compRigidMotion
  equiv_refl  := fun _ => rfl
  equiv_symm  := fun h => h.symm
  equiv_trans := fun h1 h2 => h1.trans h2
  comp_congr  := fun h1 h2 => by rw [h1, h2]
  id_comp     := fun m => by
    unfold compRigidMotion
    cases m with
    | mk s tx ty =>
      have hZ : applyD4Linear s (0, 0) = (0, 0) := by
        cases s <;> rfl
      dsimp only
      rw [hZ]
      dsimp only
      have hSym : D4Sym.rot0.thenApply s = s := rfl
      rw [hSym, _root_.AxiomaticCircuits.shared_149_i_zero_add,
          _root_.AxiomaticCircuits.shared_149_i_zero_add]
  comp_id     := fun m => by
    unfold compRigidMotion
    cases m with
    | mk s tx ty =>
      have hSym : s.thenApply .rot0 = s := by cases s <;> rfl
      dsimp only [applyD4Linear]
      rw [hSym, _root_.AxiomaticCircuits.shared_68_ib_add_zero,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero]
  assoc       := fun m1 m2 m3 => by
    unfold compRigidMotion
    cases m1 with
    | mk s1 tx1 ty1 =>
      cases m2 with
      | mk s2 tx2 ty2 =>
        cases m3 with
        | mk s3 tx3 ty3 =>
          have hSym : (s1.thenApply s2).thenApply s3 = s1.thenApply (s2.thenApply s3) := by
            cases s1 <;> cases s2 <;> cases s3 <;> rfl
          dsimp only
          rw [hSym, applyD4Linear_add, ← applyD4Linear_thenApply]
          dsimp only
          rw [_root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
              _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc]

/-- Constructive groupoid isomorphism witness (`UIso`) for every `m : RigidMotion2D` (`0` axioms). -/
def rigidMotion_uIso (m : RigidMotion2D) : UIso D4RigidMotionGroupoidUCat () () where
  hom := m
  inv := invRigidMotion m
  hom_inv_id := by
    change compRigidMotion m (invRigidMotion m) = { sym := .rot0, tx := 0, ty := 0 }
    unfold compRigidMotion invRigidMotion
    cases m with
    | mk s tx ty =>
      have hSym : s.thenApply s.inv = .rot0 := by cases s <;> rfl
      have hAdd := applyD4Linear_add s.inv tx ty (-tx) (-ty)
      rw [_root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg] at hAdd
      have hZ : applyD4Linear s.inv (0, 0) = (0, 0) := by cases s <;> rfl
      rw [hZ] at hAdd
      have hx : (applyD4Linear s.inv (tx, ty)).1 + (applyD4Linear s.inv (-tx, -ty)).1 = 0 :=
        (congrArg Prod.fst hAdd).symm
      have hy : (applyD4Linear s.inv (tx, ty)).2 + (applyD4Linear s.inv (-tx, -ty)).2 = 0 :=
        (congrArg Prod.snd hAdd).symm
      dsimp only
      rw [hSym, hx, hy]
  inv_hom_id := by
    change compRigidMotion (invRigidMotion m) m = { sym := .rot0, tx := 0, ty := 0 }
    unfold compRigidMotion invRigidMotion
    cases m with
    | mk s tx ty =>
      have hSym : s.inv.thenApply s = .rot0 := by cases s <;> rfl
      have hLin : applyD4Linear s (applyD4Linear s.inv (-tx, -ty)) = (-tx, -ty) := by
        rw [← applyD4Linear_thenApply, hSym]; rfl
      dsimp only
      rw [hSym, hLin]
      dsimp only
      rw [_root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg]

/-- **Theorem TKP-SCAL32A (`d4RigidMotionGroupoidUCat_non_thin`)**:
    Constructive non-thinness of `D4RigidMotionGroupoidUCat`: identity `rot0@(0,0)` and
    `rot90@(0,0)` are strictly non-equivalent endomorphisms (`0` axioms). -/
theorem d4RigidMotionGroupoidUCat_non_thin :
    ∃ (m1 m2 : D4RigidMotionGroupoidUCat.Hom () ()),
      ¬ (D4RigidMotionGroupoidUCat.homSetoid () ()).equiv m1 m2 :=
  ⟨{ sym := .rot0, tx := 0, ty := 0 }, { sym := .rot90, tx := 0, ty := 0 }, fun h => nomatch h⟩

/-- **Theorem TKP-SCAL32B (`d4_isometry_preserves_boxDisjoint`)**:
    Every planar rigid motion `m ∈ D_4 ⋉ ℤ²` unconditionally preserves strict 2D box separation
    (`boxDisjoint b1 b2 → boxDisjoint (applyD4Box m b1) (applyD4Box m b2)`) (`0` axioms). -/
theorem d4_isometry_preserves_boxDisjoint (m : RigidMotion2D) (b1 b2 : Box2DUm)
    (hDisj : boxDisjoint b1 b2) :
    boxDisjoint (applyD4Box m b1) (applyD4Box m b2) := by
  have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
    cases h with | mk n => exact ⟨n, rfl⟩
  have hNegLt : ∀ {u v : Int}, u < v → -v < -u := fun {u v} h => by
    obtain ⟨n, hn⟩ := hElim h
    show Int.NonNeg ((-u) - ((-v) + 1))
    have hEq : (-u) - ((-v) + 1) = v - (u + 1) := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq (-u) ((-v) + 1),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_713_zi_neg_neg,
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-u) (v + -1),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-1) (-u),
          ← _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hn]
    exact Int.NonNeg.mk n
  have hAddLt : ∀ {u v t : Int}, u < v → u + t < v + t := fun {u v t} h => by
    obtain ⟨n, hn⟩ := hElim h
    show Int.NonNeg ((v + t) - ((u + t) + 1))
    have hEq : (v + t) - ((u + t) + 1) = v - (u + 1) := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq (v + t),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v t,
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc t (-u + -t) (-1),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-u) (-t),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc t (-t) (-u),
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          ← _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hn]
    exact Int.NonNeg.mk n
  cases m with
  | mk s tx ty =>
    unfold boxDisjoint applyD4Box
    cases s with
    | rot0 =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inl (hAddLt h)
      · exact Or.inr (Or.inl (hAddLt h))
      · exact Or.inr (Or.inr (Or.inl (hAddLt h)))
      · exact Or.inr (Or.inr (Or.inr (hAddLt h)))
    | rot90 =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl (hAddLt h)))
      · exact Or.inr (Or.inr (Or.inr (hAddLt h)))
      · exact Or.inr (Or.inl (hAddLt (hNegLt h)))
      · exact Or.inl (hAddLt (hNegLt h))
    | rot180 =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inr (Or.inl (hAddLt (hNegLt h)))
      · exact Or.inl (hAddLt (hNegLt h))
      · exact Or.inr (Or.inr (Or.inr (hAddLt (hNegLt h))))
      · exact Or.inr (Or.inr (Or.inl (hAddLt (hNegLt h))))
    | rot270 =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (hAddLt (hNegLt h))))
      · exact Or.inr (Or.inr (Or.inl (hAddLt (hNegLt h))))
      · exact Or.inl (hAddLt h)
      · exact Or.inr (Or.inl (hAddLt h))
    | flipX =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inr (Or.inl (hAddLt (hNegLt h)))
      · exact Or.inl (hAddLt (hNegLt h))
      · exact Or.inr (Or.inr (Or.inl (hAddLt h)))
      · exact Or.inr (Or.inr (Or.inr (hAddLt h)))
    | flipY =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inl (hAddLt h)
      · exact Or.inr (Or.inl (hAddLt h))
      · exact Or.inr (Or.inr (Or.inr (hAddLt (hNegLt h))))
      · exact Or.inr (Or.inr (Or.inl (hAddLt (hNegLt h))))
    | flipDiag =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl (hAddLt h)))
      · exact Or.inr (Or.inr (Or.inr (hAddLt h)))
      · exact Or.inl (hAddLt h)
      · exact Or.inr (Or.inl (hAddLt h))
    | flipAntiDiag =>
      dsimp only
      rcases hDisj with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (hAddLt (hNegLt h))))
      · exact Or.inr (Or.inr (Or.inl (hAddLt (hNegLt h))))
      · exact Or.inr (Or.inl (hAddLt (hNegLt h)))
      · exact Or.inl (hAddLt (hNegLt h))

/-- Arbitrary user component footprint defined in local coordinates as tagged pads `(netId, box)`. -/
structure ArbitraryFootprint where
  pads : List (Nat × Box2DUm)
deriving DecidableEq

/-- Place an `ArbitraryFootprint` at any rigid motion `m ∈ D_4 ⋉ ℤ²`. -/
def placeFootprint (m : RigidMotion2D) (fp : ArbitraryFootprint) : List (Nat × Box2DUm) :=
  fp.pads.map fun p => (p.1, applyD4Box m p.2)

/-- **Theorem TKP-SCAL32C (`d4_isometry_preserves_footprint_drc`)**:
    Certifying ANY arbitrary footprint `fp` ONCE in local coordinates certifies ALL placements
    `placeFootprint m fp` across the entire `D_4 ⋉ ℤ²` groupoid in $O(1)$ (`0` axioms). -/
theorem d4_isometry_preserves_footprint_drc (fp : ArbitraryFootprint)
    (hLocal : PairwiseDiffNetDisjoint fp.pads) (m : RigidMotion2D) :
    PairwiseDiffNetDisjoint (placeFootprint m fp) := by
  have hMemMap : ∀ (xs : List (Nat × Box2DUm)) (y : Nat × Box2DUm),
      y ∈ xs.map (fun p => (p.1, applyD4Box m p.2)) →
      ∃ x, x ∈ xs ∧ (x.1, applyD4Box m x.2) = y := by
    intro xs y hy
    induction xs with
    | nil => exact nomatch hy
    | cons hd tl ih =>
      cases hy with
      | head => exact ⟨hd, List.Mem.head _, rfl⟩
      | tail _ hyTl =>
        obtain ⟨x, hx, hxEq⟩ := ih hyTl
        exact ⟨x, List.Mem.tail _ hx, hxEq⟩
  intro a ha b hb hNe
  obtain ⟨a0, ha0, haEq⟩ := hMemMap fp.pads a ha
  obtain ⟨b0, hb0, hbEq⟩ := hMemMap fp.pads b hb
  rw [← haEq, ← hbEq] at hNe ⊢
  exact d4_isometry_preserves_boxDisjoint m a0.2 b0.2 (hLocal a0 ha0 b0 hb0 hNe)

/-- Bounding box of a single BGA ball at lattice index `(r, c)`. -/
def bgaBallBox (r c : Nat) (pitch padW : Int) : Box2DUm :=
  { x1 := Int.ofNat c * pitch
    y1 := Int.ofNat r * pitch
    x2 := Int.ofNat c * pitch + padW
    y2 := Int.ofNat r * pitch + padW }

/-- Row `r` of a `rows × cols` BGA ball array (columns `0 .. cRem - 1`). -/
def bgaRowPads (r cols : Nat) (pitch padW : Int) : Nat → List (Nat × Box2DUm)
  | 0     => []
  | c + 1 => (r * cols + c, bgaBallBox r c pitch padW) :: bgaRowPads r cols pitch padW c

/-- Recursive helper generating rows `0 .. rRem - 1` of a `rows × cols` BGA ball array. -/
def bgaGridPadsGo (cols : Nat) (pitch padW : Int) : Nat → List (Nat × Box2DUm)
  | 0     => []
  | r + 1 => bgaRowPads r cols pitch padW cols ++ bgaGridPadsGo cols pitch padW r

/-- Generate an arbitrary `rows × cols` BGA / QFN ball lattice with unique net ID `r * cols + c`
    at coordinate `(c * pitch, r * pitch)` and pad size `padW × padW`. -/
def bgaGridPads (rows cols : Nat) (pitch padW : Int) : List (Nat × Box2DUm) :=
  bgaGridPadsGo cols pitch padW rows

/-- **Theorem TKP-SCAL32D (`bga_lattice_quotient_o1_drc`)**:
    BGA / QFN Lattice Quotient $O(P^2) \to O(1)$ DRC Certification (`0` axioms):
    for **ALL `rows cols : Nat`** and **ALL `pitch padW cMin : Int`** satisfying `0 < padW`,
    `0 ≤ cMin`, and the **single inequality `padW + cMin ≤ pitch`**, EVERY pair of distinct balls
    in `bgaGridPads rows cols pitch padW` is separated by at least `cMin` (µm) along X or Y
    (collapsing `BGA-1024`'s `523,776` pairs to 1 inequality!). -/
theorem bga_lattice_quotient_o1_drc
    (rows cols : Nat) (pitch padW cMin : Int)
    (hPadPos : 0 < padW) (hCMin : 0 ≤ cMin) (hPitch : padW + cMin ≤ pitch) :
    ∀ a, a ∈ bgaGridPads rows cols pitch padW →
    ∀ b, b ∈ bgaGridPads rows cols pitch padW →
    a.1 ≠ b.1 → boxSeparatedBy cMin a.2 b.2 := by
  have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
    cases h with | mk n => exact ⟨n, rfl⟩
  have hSubAdd : ∀ u v w : Int, (w - v) + (v - u) = w - u := fun u v w => by
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w v,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq w u,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
        _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
        _root_.AxiomaticCircuits.shared_149_i_zero_add]
  have hLeTrans : ∀ {u v w : Int}, u ≤ v → v ≤ w → u ≤ w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - u)
    rw [← hSubAdd u v w, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hLtOfLt : ∀ {u v : Int}, u < v → u ≤ v := fun {u v} h => by
    obtain ⟨m, hm⟩ := hElim h
    show Int.NonNeg (v - u)
    have hEq : v - u = (v - (u + 1)) + 1 := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq v (u + 1),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v (-u + -1) 1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-u) (-1) 1,
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero,
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hm]
    exact Int.NonNeg.mk (m + 1)
  have hPitchNonneg : 0 ≤ pitch := by
    have hPadNN : 0 ≤ padW := hLtOfLt hPadPos
    have hSumNN : 0 ≤ padW + cMin := by
      obtain ⟨m, hm⟩ := hElim hPadNN
      obtain ⟨n, hn⟩ := hElim hCMin
      have hNeg0 : -(0 : Int) = 0 := rfl
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero] at hm hn
      show Int.NonNeg ((padW + cMin) - 0)
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero, hm, hn]
      exact Int.NonNeg.mk (m + n)
    exact hLeTrans hSumNN hPitch
  have hStepSep : ∀ {i j : Nat}, i < j →
      (Int.ofNat i * pitch + padW) + cMin ≤ Int.ofNat j * pitch := by
    intro i j hij
    have hSub : j - (i + 1) + (i + 1) = j := _root_.AxiomaticCircuits.nat_sub_add_cancel hij
    let d : Nat := j - (i + 1)
    have hjEq : Int.ofNat j = Int.ofNat i + 1 + Int.ofNat d := by
      have hNat : j = (i + 1) + d := by rw [Nat.add_comm]; exact hSub.symm
      rw [hNat]; rfl
    have hAddMul : ∀ x y z : Int, (x + y) * z = x * z + y * z := fun x y z => by
      rw [_root_.AxiomaticCircuits.shared_329_i_mul_comm (x + y) z,
          _root_.AxiomaticCircuits.shared_353_cwInt_mul_add,
          _root_.AxiomaticCircuits.shared_329_i_mul_comm z x,
          _root_.AxiomaticCircuits.shared_329_i_mul_comm z y]
    obtain ⟨g, hg⟩ := hElim hPitch
    obtain ⟨pN, hpN⟩ := hElim hPitchNonneg
    have hNeg0 : -(0 : Int) = 0 := rfl
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
        _root_.AxiomaticCircuits.shared_68_ib_add_zero] at hpN
    show Int.NonNeg (Int.ofNat j * pitch - ((Int.ofNat i * pitch + padW) + cMin))
    have hDiff : Int.ofNat j * pitch - ((Int.ofNat i * pitch + padW) + cMin) =
        (pitch - (padW + cMin)) + Int.ofNat d * pitch := by
      rw [hjEq, hAddMul (Int.ofNat i + 1) (Int.ofNat d) pitch,
          hAddMul (Int.ofNat i) 1 pitch, _root_.AxiomaticCircuits.shared_663_i_one_mul,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (Int.ofNat i * pitch) padW cMin,
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq,
          _root_.AxiomaticCircuits.shared_781_zi_neg_add (Int.ofNat i * pitch) (padW + cMin),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (Int.ofNat i * pitch) pitch (Int.ofNat d * pitch),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (Int.ofNat i * pitch),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (pitch + Int.ofNat d * pitch),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-(Int.ofNat i * pitch)) (-(padW + cMin)),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (Int.ofNat i * pitch) (-(Int.ofNat i * pitch)),
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-(padW + cMin)) (pitch + Int.ofNat d * pitch),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm pitch (Int.ofNat d * pitch),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (Int.ofNat d * pitch) pitch (-(padW + cMin)),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (Int.ofNat d * pitch),
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hDiff, hg, hpN]
    exact Int.NonNeg.mk (g + d * pN)
  have hMemRow : ∀ (r cRem : Nat) (x : Nat × Box2DUm),
      x ∈ bgaRowPads r cols pitch padW cRem →
      ∃ c, c < cRem ∧ x = (r * cols + c, bgaBallBox r c pitch padW) := by
    intro r cRem
    induction cRem with
    | zero => intro _ hx; exact nomatch hx
    | succ c0 ih =>
      intro x hx
      cases hx with
      | head => exact ⟨c0, Nat.le_refl (c0 + 1), rfl⟩
      | tail _ hxTl =>
        obtain ⟨c, hc, hxEq⟩ := ih x hxTl
        exact ⟨c, Nat.le_succ_of_le hc, hxEq⟩
  have hMemGrid : ∀ (rRem : Nat) (x : Nat × Box2DUm),
      x ∈ bgaGridPadsGo cols pitch padW rRem →
      ∃ r c, r < rRem ∧ c < cols ∧ x = (r * cols + c, bgaBallBox r c pitch padW) := by
    intro rRem
    induction rRem with
    | zero => intro _ hx; exact nomatch hx
    | succ r0 ih =>
      intro x hx
      cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hx with
      | inl hxRow =>
        obtain ⟨c, hc, hxEq⟩ := hMemRow r0 cols x hxRow
        exact ⟨r0, c, Nat.le_refl (r0 + 1), hc, hxEq⟩
      | inr hxRest =>
        obtain ⟨r, c, hr, hc, hxEq⟩ := ih x hxRest
        exact ⟨r, c, Nat.le_succ_of_le hr, hc, hxEq⟩
  intro a ha b hb hNe
  obtain ⟨r1, c1, _, _, haEq⟩ := hMemGrid rows a ha
  obtain ⟨r2, c2, _, _, hbEq⟩ := hMemGrid rows b hb
  rw [haEq, hbEq] at hNe ⊢
  dsimp only [bgaBallBox, boxSeparatedBy]
  cases Nat.lt_trichotomy c1 c2 with
  | inl hcLt => exact Or.inl (hStepSep hcLt)
  | inr hcRest =>
    cases hcRest with
    | inl hcEq =>
      cases Nat.lt_trichotomy r1 r2 with
      | inl hrLt => exact Or.inr (Or.inr (Or.inl (hStepSep hrLt)))
      | inr hrRest =>
        cases hrRest with
        | inl hrEq =>
          rw [hrEq, hcEq] at hNe
          exact False.elim (hNe rfl)
        | inr hrGt => exact Or.inr (Or.inr (Or.inr (hStepSep hrGt)))
    | inr hcGt => exact Or.inr (Or.inl (hStepSep hcGt))

/-- Rigid motions `m ∈ D_4 ⋉ ℤ²` preserve axis-aligned box containment (`0` axioms). -/
theorem d4_isometry_preserves_boxContained (m : RigidMotion2D) (inner outer : Box2DUm)
    (hCont : boxContained inner outer) :
    boxContained (applyD4Box m inner) (applyD4Box m outer) := by
  have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
    cases h with | mk n => exact ⟨n, rfl⟩
  have hNegLe : ∀ {u v : Int}, u ≤ v → -v ≤ -u := fun {u v} h => by
    obtain ⟨n, hn⟩ := hElim h
    show Int.NonNeg ((-u) - (-v))
    have hEq : (-u) - (-v) = v - u := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq (-u) (-v),
          _root_.AxiomaticCircuits.shared_713_zi_neg_neg,
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-u) v,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hn]
    exact Int.NonNeg.mk n
  have hAddLe : ∀ {u v t : Int}, u ≤ v → u + t ≤ v + t := fun {u v t} h => by
    obtain ⟨n, hn⟩ := hElim h
    show Int.NonNeg ((v + t) - (u + t))
    have hEq : (v + t) - (u + t) = v - u := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq (v + t) (u + t),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add u t,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v t (-u + -t),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-u) (-t),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc t (-t) (-u),
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hn]
    exact Int.NonNeg.mk n
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hCont
  cases m with
  | mk s tx ty =>
    unfold boxContained applyD4Box
    cases s <;> dsimp only
    · exact ⟨hAddLe hx1, hAddLe hx2, hAddLe hy1, hAddLe hy2⟩
    · exact ⟨hAddLe (hNegLe hy2), hAddLe (hNegLe hy1), hAddLe hx1, hAddLe hx2⟩
    · exact ⟨hAddLe (hNegLe hx2), hAddLe (hNegLe hx1), hAddLe (hNegLe hy2), hAddLe (hNegLe hy1)⟩
    · exact ⟨hAddLe hy1, hAddLe hy2, hAddLe (hNegLe hx2), hAddLe (hNegLe hx1)⟩
    · exact ⟨hAddLe (hNegLe hx2), hAddLe (hNegLe hx1), hAddLe hy1, hAddLe hy2⟩
    · exact ⟨hAddLe hx1, hAddLe hx2, hAddLe (hNegLe hy2), hAddLe (hNegLe hy1)⟩
    · exact ⟨hAddLe hy1, hAddLe hy2, hAddLe hx1, hAddLe hx2⟩
    · exact ⟨hAddLe (hNegLe hy2), hAddLe (hNegLe hy1), hAddLe (hNegLe hx2), hAddLe (hNegLe hx1)⟩

/-- **Theorem TKP-SCAL32E (`minkowski_hull_disjoint_implies_all_pads_disjoint`)**:
    Minkowski Hull Kan Extension (`0` axioms): given two arbitrary footprints `fp1, fp2` whose
    pads lie inside axis-aligned bounding hulls `H1, H2`, if `boxDisjoint H1 H2`, then EVERY
    pad in `fp1` is strictly disjoint from EVERY pad in `fp2` in $O(1)$. -/
theorem minkowski_hull_disjoint_implies_all_pads_disjoint
    (fp1 fp2 : ArbitraryFootprint) (H1 H2 : Box2DUm)
    (hIn1 : ∀ p, p ∈ fp1.pads → boxContained p.2 H1)
    (hIn2 : ∀ q, q ∈ fp2.pads → boxContained q.2 H2)
    (hHull : boxDisjoint H1 H2) :
    ∀ p, p ∈ fp1.pads → ∀ q, q ∈ fp2.pads → boxDisjoint p.2 q.2 := by
  have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
    cases h with | mk n => exact ⟨n, rfl⟩
  have hSubAdd : ∀ u v w : Int, (w - v) + (v - u) = w - u := fun u v w => by
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w v,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq w u,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
        _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
        _root_.AxiomaticCircuits.shared_149_i_zero_add]
  have hLeTrans : ∀ {u v w : Int}, u ≤ v → v ≤ w → u ≤ w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - u)
    rw [← hSubAdd u v w, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hBridge : ∀ {a b c d : Int}, a ≤ b → b < c → c ≤ d → a < d := fun {a b c d} h1 h2 h3 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    have hLt : a < c := by
      show Int.NonNeg (c - (a + 1))
      have hEq : c - (a + 1) = (c - (b + 1)) + (b - a) := by
        rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq c (b + 1),
            _root_.AxiomaticCircuits.shared_276_zi_sub_eq b a,
            _root_.AxiomaticCircuits.shared_781_zi_neg_add b 1,
            _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc c (-b + -1) (b + -a),
            _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-b) (-1) (b + -a),
            _root_.AxiomaticCircuits.shared_235_ib_add_comm (-1) (b + -a),
            ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-b) (b + -a) (-1),
            ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-b) b (-a),
            _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
            _root_.AxiomaticCircuits.shared_149_i_zero_add,
            ← _root_.AxiomaticCircuits.shared_781_zi_neg_add a 1,
            ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq c (a + 1)]
      rw [hEq, hn, hm]
      exact Int.NonNeg.mk (n + m)
    exact hLeTrans hLt h3
  intro p hp q hq
  obtain ⟨hpX1, hpX2, hpY1, hpY2⟩ := hIn1 p hp
  obtain ⟨hqX1, hqX2, hqY1, hqY2⟩ := hIn2 q hq
  rcases hHull with h | h | h | h
  · exact Or.inl (hBridge hpX2 h hqX1)
  · exact Or.inr (Or.inl (hBridge hqX2 h hpX1))
  · exact Or.inr (Or.inr (Or.inl (hBridge hpY2 h hqY1)))
  · exact Or.inr (Or.inr (Or.inr (hBridge hqY2 h hpY1)))

/-- **Corollary (`minkowski_hull_d4_placed_disjoint`)**:
    Combining `D_4 ⋉ ℤ²` containment preservation with Minkowski hull separation: if two locally
    contained footprints are placed by arbitrary rigid motions `m1, m2` whose transformed hulls are
    disjoint, every placed pad of `fp1` is strictly disjoint from every placed pad of `fp2` (`0` axioms). -/
theorem minkowski_hull_d4_placed_disjoint
    (fp1 fp2 : ArbitraryFootprint) (H1 H2 : Box2DUm)
    (m1 m2 : RigidMotion2D)
    (hIn1 : ∀ p, p ∈ fp1.pads → boxContained p.2 H1)
    (hIn2 : ∀ q, q ∈ fp2.pads → boxContained q.2 H2)
    (hHull : boxDisjoint (applyD4Box m1 H1) (applyD4Box m2 H2)) :
    ∀ p, p ∈ placeFootprint m1 fp1 → ∀ q, q ∈ placeFootprint m2 fp2 → boxDisjoint p.2 q.2 := by
  have hMemMap : ∀ (m : RigidMotion2D) (xs : List (Nat × Box2DUm)) (y : Nat × Box2DUm),
      y ∈ xs.map (fun p => (p.1, applyD4Box m p.2)) →
      ∃ x, x ∈ xs ∧ (x.1, applyD4Box m x.2) = y := by
    intro m xs y hy
    induction xs with
    | nil => exact nomatch hy
    | cons hd tl ih =>
      cases hy with
      | head => exact ⟨hd, List.Mem.head _, rfl⟩
      | tail _ hyTl =>
        obtain ⟨x, hx, hxEq⟩ := ih hyTl
        exact ⟨x, List.Mem.tail _ hx, hxEq⟩
  have hIn1' : ∀ p, p ∈ (ArbitraryFootprint.mk (placeFootprint m1 fp1)).pads →
      boxContained p.2 (applyD4Box m1 H1) := by
    intro p hp
    obtain ⟨p0, hp0, hpEq⟩ := hMemMap m1 fp1.pads p hp
    rw [← hpEq]
    exact d4_isometry_preserves_boxContained m1 p0.2 H1 (hIn1 p0 hp0)
  have hIn2' : ∀ q, q ∈ (ArbitraryFootprint.mk (placeFootprint m2 fp2)).pads →
      boxContained q.2 (applyD4Box m2 H2) := by
    intro q hq
    obtain ⟨q0, hq0, hqEq⟩ := hMemMap m2 fp2.pads q hq
    rw [← hqEq]
    exact d4_isometry_preserves_boxContained m2 q0.2 H2 (hIn2 q0 hq0)
  exact minkowski_hull_disjoint_implies_all_pads_disjoint
    ⟨placeFootprint m1 fp1⟩ ⟨placeFootprint m2 fp2⟩
    (applyD4Box m1 H1) (applyD4Box m2 H2) hIn1' hIn2' hHull


/-! ## Part 4 (TKP-SCAL33): Symmetry-Quotient / Equivariant Orbifold Collapse for $K$-Channel Arrays -/

/-- Morphism `K1 ⟶ K2` in the orbifold array category, appending `addedChannels` translated
    channel copies spanning `totalSpanX ≥ 0` micrometers along X (`K1 + addedChannels = K2`). -/
structure OrbifoldArrayHom (K1 K2 : Nat) where
  addedChannels : Nat
  hCount        : K1 + addedChannels = K2
  totalSpanX    : Int
  hSpanNonneg   : 0 ≤ totalSpanX

/-- Canonical uniform `K`-copy translated array morphism `0 ⟶ K` at stride `strideX ≥ 0`. -/
def uniformOrbifoldArrayHom (K : Nat) (strideX : Int) (hStride : 0 ≤ strideX) :
    OrbifoldArrayHom 0 K where
  addedChannels := K
  hCount        := Nat.zero_add K
  totalSpanX    := Int.ofNat K * strideX
  hSpanNonneg   := by
    have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
      cases h with | mk n => exact ⟨n, rfl⟩
    obtain ⟨n, hn⟩ := hElim hStride
    have hNeg0 : -(0 : Int) = 0 := rfl
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
        _root_.AxiomaticCircuits.shared_68_ib_add_zero] at hn
    show Int.NonNeg (Int.ofNat K * strideX - 0)
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
        _root_.AxiomaticCircuits.shared_68_ib_add_zero, hn]
    exact Int.NonNeg.mk (K * n)

/-- **Genuinely Non-Thin Orbifold Array Category (`OrbifoldArrayUCat`)**:
    Objects are channel multiplicities `K : Nat`; morphisms `K1 ⟶ K2` are translated array
    extensions equated by exact `(addedChannels, totalSpanX)` (`0` axioms). -/
def OrbifoldArrayUCat : UCategory.{0, 0} Nat where
  Hom         := OrbifoldArrayHom
  equiv       := fun f g => f.addedChannels = g.addedChannels ∧ f.totalSpanX = g.totalSpanX
  id          := fun K =>
    { addedChannels := 0
      hCount        := Nat.add_zero K
      totalSpanX    := 0
      hSpanNonneg   := Int.NonNeg.mk 0 }
  comp        := fun f g =>
    { addedChannels := f.addedChannels + g.addedChannels
      hCount        := by rw [← Nat.add_assoc, f.hCount, g.hCount]
      totalSpanX    := f.totalSpanX + g.totalSpanX
      hSpanNonneg   := by
        have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
          cases h with | mk n => exact ⟨n, rfl⟩
        obtain ⟨m, hm⟩ := hElim f.hSpanNonneg
        obtain ⟨n, hn⟩ := hElim g.hSpanNonneg
        have hNeg0 : -(0 : Int) = 0 := rfl
        rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
            _root_.AxiomaticCircuits.shared_68_ib_add_zero] at hm hn
        show Int.NonNeg ((f.totalSpanX + g.totalSpanX) - 0)
        rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
            _root_.AxiomaticCircuits.shared_68_ib_add_zero, hm, hn]
        exact Int.NonNeg.mk (m + n) }
  equiv_refl  := fun _ => ⟨rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  equiv_trans := fun ⟨h1, h2⟩ ⟨k1, k2⟩ => ⟨h1.trans k1, h2.trans k2⟩
  comp_congr  := fun ⟨h1, h2⟩ ⟨k1, k2⟩ =>
    ⟨by change _ + _ = _ + _; rw [h1, k1],
     by change _ + _ = _ + _; rw [h2, k2]⟩
  id_comp     := fun g =>
    ⟨Nat.zero_add g.addedChannels, _root_.AxiomaticCircuits.shared_149_i_zero_add g.totalSpanX⟩
  comp_id     := fun f =>
    ⟨Nat.add_zero f.addedChannels, _root_.AxiomaticCircuits.shared_68_ib_add_zero f.totalSpanX⟩
  assoc       := fun f g h =>
    ⟨Nat.add_assoc f.addedChannels g.addedChannels h.addedChannels,
     _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc f.totalSpanX g.totalSpanX h.totalSpanX⟩

/-- Non-thin channel-multiplicity functor `OrbifoldArrayUCat ⥤ AdditiveNatMonoidUCat` (`0` axioms). -/
def orbifoldChannelCountUFunctor : UFunctor OrbifoldArrayUCat AdditiveNatMonoidUCat where
  obj       := fun _ => ()
  map       := fun f => f.addedChannels
  map_congr := fun h => h.1
  map_id    := fun _ => rfl
  map_comp  := fun _ _ => rfl

/-- **Theorem TKP-SCAL33A (`orbifoldArrayUCat_non_thin`)**:
    Constructive non-thinness of `OrbifoldArrayUCat`: two 4-channel arrays with different
    channel strides (`5000 µm` vs `8000 µm`) are strictly non-equivalent in `homSetoid 0 4` (`0` axioms). -/
theorem orbifoldArrayUCat_non_thin :
    ∃ (K1 K2 : Nat) (f g : OrbifoldArrayUCat.Hom K1 K2),
      ¬ (OrbifoldArrayUCat.homSetoid K1 K2).equiv f g := by
  let f : OrbifoldArrayUCat.Hom 0 4 := uniformOrbifoldArrayHom 4 5000 (Int.NonNeg.mk 5000)
  let g : OrbifoldArrayUCat.Hom 0 4 := uniformOrbifoldArrayHom 4 8000 (Int.NonNeg.mk 8000)
  refine ⟨0, 4, f, g, fun ⟨_, hSpan⟩ => ?_⟩
  have hNatEq : (20000 : Nat) = 32000 := Int.ofNat.inj hSpan
  exact Nat.ne_of_lt (Nat.succ_le_succ (Nat.le_add_right 20000 11999)) hNatEq

/-- Translate a tagged copper primitive along X by `dx` micrometers. -/
def shiftPrimX (dx : Int) (p : Nat × Box2DUm) : Nat × Box2DUm :=
  (p.1, { x1 := p.2.x1 + dx, y1 := p.2.y1, x2 := p.2.x2 + dx, y2 := p.2.y2 })

/-- Replicate a prototype channel `proto` into `K` copies at X-offsets `k * strideX` (`k = 0..K-1`). -/
def replicateChannelArray (K : Nat) (strideX : Int) (proto : List (Nat × Box2DUm)) :
    List (Nat × Box2DUm) :=
  match K with
  | 0     => []
  | k + 1 => replicateChannelArray k strideX proto ++ proto.map (shiftPrimX (Int.ofNat k * strideX))

/-- **Theorem TKP-SCAL33B (`orbifold_k_array_o1_drc_certification`)**:
    Equivariant Orbifold $O(1)$ DRC Collapse (`0` axioms): given ONE internally pairwise
    diff-net disjoint prototype channel `proto` whose boxes all satisfy `0 ≤ b.x1 ≤ b.x2 ≤ W`,
    if `W < strideX`, then for **EVERY `K : Nat`** (`K = 4, 64, 10000, ...`), the replicated
    $K$-channel array `replicateChannelArray K strideX proto` is **globally pairwise diff-net
    disjoint** with $O(1)$ proof size independent of `K`. -/
theorem orbifold_k_array_o1_drc_certification
    (K : Nat) (W strideX : Int) (proto : List (Nat × Box2DUm))
    (hProtoDrc : PairwiseDiffNetDisjoint proto)
    (hProtoBounds : ∀ p, p ∈ proto → 0 ≤ p.2.x1 ∧ p.2.x1 ≤ p.2.x2 ∧ p.2.x2 ≤ W)
    (hStride : W < strideX) :
    PairwiseDiffNetDisjoint (replicateChannelArray K strideX proto) := by
  have hElim : ∀ {u : Int}, Int.NonNeg u → ∃ n : Nat, u = Int.ofNat n := fun {u} h => by
    cases h with | mk n => exact ⟨n, rfl⟩
  have hSubAdd : ∀ u v w : Int, (w - v) + (v - u) = w - u := fun u v w => by
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w v,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq w u,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
        _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
        _root_.AxiomaticCircuits.shared_149_i_zero_add]
  have hLeTrans : ∀ {u v w : Int}, u ≤ v → v ≤ w → u ≤ w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - u)
    rw [← hSubAdd u v w, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hLtOfLt : ∀ {u v : Int}, u < v → u ≤ v := fun {u v} h => by
    obtain ⟨m, hm⟩ := hElim h
    show Int.NonNeg (v - u)
    have hEq : v - u = (v - (u + 1)) + 1 := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq v (u + 1),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v (-u + -1) 1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-u) (-1) 1,
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero,
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hm]
    exact Int.NonNeg.mk (m + 1)
  have hAddLe : ∀ {u v t : Int}, u ≤ v → u + t ≤ v + t := fun {u v t} h => by
    obtain ⟨n, hn⟩ := hElim h
    show Int.NonNeg ((v + t) - (u + t))
    have hEq : (v + t) - (u + t) = v - u := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq (v + t) (u + t),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add u t,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v t (-u + -t),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-u) (-t),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc t (-t) (-u),
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hn]
    exact Int.NonNeg.mk n
  have hAddLt : ∀ {u v t : Int}, u < v → u + t < v + t := fun {u v t} h => by
    obtain ⟨n, hn⟩ := hElim h
    show Int.NonNeg ((v + t) - ((u + t) + 1))
    have hEq : (v + t) - ((u + t) + 1) = v - (u + 1) := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq (v + t),
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc v t,
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc t (-u + -t) (-1),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-u) (-t),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc t (-t) (-u),
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          ← _root_.AxiomaticCircuits.shared_781_zi_neg_add,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq]
    rw [hEq, hn]
    exact Int.NonNeg.mk n
  have hLtOfLeOfLt : ∀ {u v w : Int}, u ≤ v → v < w → u < w := fun {u v w} h1 h2 => by
    obtain ⟨m, hm⟩ := hElim h1
    obtain ⟨n, hn⟩ := hElim h2
    show Int.NonNeg (w - (u + 1))
    have hEq : w - (u + 1) = (w - (v + 1)) + (v - u) := by
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq w (v + 1),
          _root_.AxiomaticCircuits.shared_276_zi_sub_eq v u,
          _root_.AxiomaticCircuits.shared_781_zi_neg_add v 1,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc w (-v + -1) (v + -u),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) (-1) (v + -u),
          _root_.AxiomaticCircuits.shared_235_ib_add_comm (-1) (v + -u),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) (v + -u) (-1),
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-v) v (-u),
          _root_.AxiomaticCircuits.shared_723_i_add_left_neg,
          _root_.AxiomaticCircuits.shared_149_i_zero_add,
          ← _root_.AxiomaticCircuits.shared_781_zi_neg_add u 1,
          ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq w (u + 1)]
    rw [hEq, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hMemShiftMap : ∀ (dx : Int) (xs : List (Nat × Box2DUm)) (y : Nat × Box2DUm),
      y ∈ xs.map (shiftPrimX dx) → ∃ x, x ∈ xs ∧ shiftPrimX dx x = y := by
    intro dx xs y hy
    induction xs with
    | nil => exact nomatch hy
    | cons hd tl ih =>
      cases hy with
      | head => exact ⟨hd, List.Mem.head _, rfl⟩
      | tail _ hyTl =>
        obtain ⟨x, hx, hxEq⟩ := ih hyTl
        exact ⟨x, List.Mem.tail _ hx, hxEq⟩
  have hMemRep : ∀ (n : Nat) (y : Nat × Box2DUm),
      y ∈ replicateChannelArray n strideX proto →
      ∃ k p0, k < n ∧ p0 ∈ proto ∧ shiftPrimX (Int.ofNat k * strideX) p0 = y := by
    intro n
    induction n with
    | zero => intro _ hy; exact nomatch hy
    | succ n0 ih =>
      intro y hy
      cases _root_.AxiomaticCircuits.shared_691_p188_mem_append_or hy with
      | inl hyPrev =>
        obtain ⟨k, p0, hk, hp0, hyEq⟩ := ih y hyPrev
        exact ⟨k, p0, Nat.le_succ_of_le hk, hp0, hyEq⟩
      | inr hyNew =>
        obtain ⟨p0, hp0, hyEq⟩ := hMemShiftMap (Int.ofNat n0 * strideX) proto y hyNew
        exact ⟨n0, p0, Nat.le_refl (n0 + 1), hp0, hyEq⟩
  have hCrossTile : ∀ {k1 k2 : Nat} {a0 b0 : Nat × Box2DUm},
      a0 ∈ proto → b0 ∈ proto → k1 < k2 →
      (shiftPrimX (Int.ofNat k1 * strideX) a0).2.x2 <
      (shiftPrimX (Int.ofNat k2 * strideX) b0).2.x1 := by
    intro k1 k2 a0 b0 ha0 hb0 hkLt
    obtain ⟨ha0Lo, ha0WF, ha0Hi⟩ := hProtoBounds a0 ha0
    obtain ⟨hb0Lo, _, _⟩ := hProtoBounds b0 hb0
    have hStrideNonneg : 0 ≤ strideX :=
      hLeTrans ha0Lo (hLeTrans ha0WF (hLeTrans ha0Hi (hLtOfLt hStride)))
    have hSub : k2 - (k1 + 1) + (k1 + 1) = k2 := _root_.AxiomaticCircuits.nat_sub_add_cancel hkLt
    let d : Nat := k2 - (k1 + 1)
    have hk2Eq : Int.ofNat k2 = Int.ofNat k1 + 1 + Int.ofNat d := by
      have hNat : k2 = (k1 + 1) + d := by rw [Nat.add_comm]; exact hSub.symm
      rw [hNat]; rfl
    have hAddMul : ∀ x y z : Int, (x + y) * z = x * z + y * z := fun x y z => by
      rw [_root_.AxiomaticCircuits.shared_329_i_mul_comm (x + y) z,
          _root_.AxiomaticCircuits.shared_353_cwInt_mul_add,
          _root_.AxiomaticCircuits.shared_329_i_mul_comm z x,
          _root_.AxiomaticCircuits.shared_329_i_mul_comm z y]
    have hStep1 : a0.2.x2 + Int.ofNat k1 * strideX < strideX + Int.ofNat k1 * strideX :=
      hLtOfLeOfLt (hAddLe ha0Hi) (hAddLt hStride)
    have hStep2 : strideX + Int.ofNat k1 * strideX ≤ Int.ofNat k2 * strideX := by
      obtain ⟨sN, hsN⟩ := hElim hStrideNonneg
      have hNeg0 : -(0 : Int) = 0 := rfl
      rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq, hNeg0,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero] at hsN
      show Int.NonNeg (Int.ofNat k2 * strideX - (strideX + Int.ofNat k1 * strideX))
      have hEq : Int.ofNat k2 * strideX - (strideX + Int.ofNat k1 * strideX) =
          Int.ofNat d * strideX := by
        rw [hk2Eq, hAddMul (Int.ofNat k1 + 1) (Int.ofNat d) strideX,
            hAddMul (Int.ofNat k1) 1 strideX, _root_.AxiomaticCircuits.shared_663_i_one_mul,
            _root_.AxiomaticCircuits.shared_235_ib_add_comm (Int.ofNat k1 * strideX) strideX,
            _root_.AxiomaticCircuits.shared_276_zi_sub_eq,
            _root_.AxiomaticCircuits.shared_235_ib_add_comm (strideX + Int.ofNat k1 * strideX) (Int.ofNat d * strideX),
            _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
            _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
            _root_.AxiomaticCircuits.shared_68_ib_add_zero]
      rw [hEq, hsN]
      exact Int.NonNeg.mk (d * sN)
    have hStep3 : Int.ofNat k2 * strideX ≤ b0.2.x1 + Int.ofNat k2 * strideX := by
      have h := hAddLe (t := Int.ofNat k2 * strideX) hb0Lo
      rw [_root_.AxiomaticCircuits.shared_149_i_zero_add] at h
      exact h
    exact hLeTrans hStep1 (hLeTrans hStep2 hStep3)
  intro a ha b hb hNe
  obtain ⟨k1, a0, _, ha0, haEq⟩ := hMemRep K a ha
  obtain ⟨k2, b0, _, hb0, hbEq⟩ := hMemRep K b hb
  rw [← haEq, ← hbEq] at hNe ⊢
  cases Nat.lt_trichotomy k1 k2 with
  | inl hkLt => exact Or.inl (hCrossTile ha0 hb0 hkLt)
  | inr hkRest =>
    cases hkRest with
    | inl hkEq =>
      rw [hkEq]
      have hLocal := hProtoDrc a0 ha0 b0 hb0 hNe
      exact d4_isometry_preserves_boxDisjoint
        { sym := .rot0, tx := Int.ofNat k2 * strideX, ty := 0 } a0.2 b0.2 hLocal
        |> fun hD => by
          unfold applyD4Box at hD
          dsimp only at hD
          rw [_root_.AxiomaticCircuits.shared_68_ib_add_zero,
              _root_.AxiomaticCircuits.shared_68_ib_add_zero,
              _root_.AxiomaticCircuits.shared_68_ib_add_zero,
              _root_.AxiomaticCircuits.shared_68_ib_add_zero] at hD
          exact hD
    | inr hkGt => exact Or.inr (Or.inl (hCrossTile hb0 ha0 hkGt))

/-- Uniform list of `K` identical plane/phase resistances `r` over `[OrderedField F]`. -/
def uniformResList {F : Type u} [OrderedField F] : Nat → F → List F
  | 0,     _ => []
  | k + 1, r => r :: uniformResList k r

/-- **Theorem TKP-SCAL33C (`orbifold_k_phase_parallel_current_and_impedance`)**:
    Equivariant $K$-Phase Parallel Current Sharing, Joule Loss Collapse & Impedance Drop (`0` axioms):
    over arbitrary `[OrderedField F]`, for ANY `K ≥ 1`, total load `I_tot > 0`, per-phase rating
    `I_max`, and per-phase resistance `R_ph > 0`, if `I_tot / K ≤ I_max`, then letting
    `kF := smc_natCastField K`, `I_ph := I_tot / kF`, `R_eq := R_ph / kF`,
    `P_single := I_tot * I_tot * R_ph`, `P_ph := I_ph * I_ph * R_ph`, and `P_tot := kF * P_ph`:
    1. Per-phase current is positive, scales as `kF * I_ph = I_tot`, and total ampacity scales
       $K$-fold (`I_tot ≤ kF * I_max` and `0 < I_max`),
    2. Per-phase $I^2 R$ Joule loss drops by $K^2$ (`(kF * kF) * P_ph = P_single`),
    3. Total $K$-phase Joule loss drops by $K$ (`kF * P_tot = P_single`) and equals `I_tot² * R_eq`,
    4. Effective impedance equals `effectiveMultiPlaneRes (uniformResList K R_ph) = R_eq`,
       satisfies `0 < R_eq ∧ kF * R_eq = R_ph ∧ R_eq ≤ R_ph`, and strictly drops (`R_eq < R_ph`
       and `P_tot < P_single`) whenever `2 ≤ K`! -/
theorem orbifold_k_phase_parallel_current_and_impedance
    {F : Type u} [OrderedField F]
    (K : Nat) (hK : 1 ≤ K)
    (I_tot I_max R_ph : F)
    (hItot : (0 : F) < I_tot) (hRph : (0 : F) < R_ph)
    (hRating : I_tot / _root_.AxiomaticCircuits.smc_natCastField (F := F) K ≤ I_max) :
    let kF := _root_.AxiomaticCircuits.smc_natCastField (F := F) K
    let I_ph := I_tot / kF
    let R_eq := R_ph / kF
    let P_single := I_tot * I_tot * R_ph
    let P_ph := I_ph * I_ph * R_ph
    let P_tot := kF * P_ph
    ((0 : F) < I_ph ∧ kF * I_ph = I_tot ∧ I_tot ≤ kF * I_max ∧ (0 : F) < I_max) ∧
    ((kF * kF) * P_ph = P_single) ∧
    (kF * P_tot = P_single ∧ P_tot = I_tot * I_tot * R_eq) ∧
    (effectiveMultiPlaneRes (uniformResList K R_ph) = R_eq ∧
     (0 : F) < R_eq ∧ kF * R_eq = R_ph ∧ R_eq ≤ R_ph ∧
     (2 ≤ K → R_eq < R_ph ∧ P_tot < P_single)) := by
  intro kF I_ph R_eq P_single P_ph P_tot
  let cast : Nat → F := fun n => _root_.AxiomaticCircuits.smc_natCastField (F := F) n
  have hCastGe1 : ∀ n : Nat, 1 ≤ n → (1 : F) ≤ cast n := by
    intro n
    induction n with
    | zero => intro h; exact nomatch h
    | succ n0 ih =>
      intro _
      cases n0 with
      | zero =>
        change (1 : F) ≤ (0 : F) + 1
        rw [zero_add]
        exact le_refl 1
      | succ n1 =>
        have hPrev : (1 : F) ≤ cast (n1 + 1) := ih (Nat.succ_le_succ (Nat.zero_le n1))
        change (1 : F) ≤ cast (n1 + 1) + 1
        have hStep : cast (n1 + 1) + (0 : F) ≤ cast (n1 + 1) + 1 :=
          _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (cast (n1 + 1)))
            (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at hStep
        exact _root_.AxiomaticCircuits.hyst_le_trans hPrev hStep
  have hCastGt1 : ∀ n : Nat, 2 ≤ n → (1 : F) < cast n := by
    intro n hn
    cases n with
    | zero => exact nomatch hn
    | succ n0 =>
      have hn0 : 1 ≤ n0 := Nat.le_of_succ_le_succ hn
      have hGe1 : (1 : F) ≤ cast n0 := hCastGe1 n0 hn0
      change (1 : F) < cast n0 + 1
      have h1 : (1 : F) + 0 < (1 : F) + 1 := OrderedField.add_lt_add_left OrderedField.zero_lt_one 1
      rw [add_zero] at h1
      have h2 : (1 : F) + 1 ≤ cast n0 + 1 :=
        _root_.AxiomaticCircuits.hyst_add_le_add hGe1 (le_refl 1)
      exact _root_.AxiomaticCircuits.ord_lt_of_lt_of_le h1 h2
  have hKGe1 : (1 : F) ≤ kF := hCastGe1 K hK
  have hKPos : (0 : F) < kF :=
    _root_.AxiomaticCircuits.ord_lt_of_lt_of_le OrderedField.zero_lt_one hKGe1
  have hKNe : kF ≠ 0 := ne_of_gt hKPos
  have hInvKPos : (0 : F) < inv kF := inv_pos hKPos
  have hIphPos : (0 : F) < I_ph := by
    dsimp only [I_ph]; rw [div_eq_mul_inv]
    exact OrderedField.mul_pos hItot hInvKPos
  have hKIph : kF * I_ph = I_tot := by
    dsimp only [I_ph]
    rw [div_eq_mul_inv, mul_comm I_tot (inv kF), ← mul_assoc, mul_inv_cancel hKNe, one_mul]
  have hCapScale : I_tot ≤ kF * I_max := by
    have hMul := _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt hKPos) hRating
    change kF * I_ph ≤ kF * I_max at hMul
    rw [hKIph] at hMul
    exact hMul
  have hImaxPos : (0 : F) < I_max :=
    _root_.AxiomaticCircuits.ord_lt_of_lt_of_le hIphPos hRating
  have hK2Pph : (kF * kF) * P_ph = P_single := by
    dsimp only [P_ph, P_single]
    rw [← mul_assoc (kF * kF) (I_ph * I_ph) R_ph,
        mul_assoc kF kF (I_ph * I_ph),
        ← mul_assoc kF I_ph I_ph, hKIph,
        mul_comm I_tot I_ph, ← mul_assoc kF I_ph I_tot, hKIph]
  have hKPtot : kF * P_tot = P_single := by
    dsimp only [P_tot]
    rw [← mul_assoc kF kF P_ph, hK2Pph]
  have hReqPos : (0 : F) < R_eq := by
    dsimp only [R_eq]; rw [div_eq_mul_inv]
    exact OrderedField.mul_pos hRph hInvKPos
  have hKReq : kF * R_eq = R_ph := by
    dsimp only [R_eq]
    rw [div_eq_mul_inv, mul_comm R_ph (inv kF), ← mul_assoc, mul_inv_cancel hKNe, one_mul]
  have hPtotEq : P_tot = I_tot * I_tot * R_eq := by
    have hMulEq : kF * P_tot = kF * (I_tot * I_tot * R_eq) := by
      rw [hKPtot]
      dsimp only [P_single]
      rw [mul_comm kF (I_tot * I_tot * R_eq), mul_assoc (I_tot * I_tot) R_eq kF,
          mul_comm R_eq kF, hKReq]
    have hCancel := congrArg (fun x => inv kF * x) hMulEq
    dsimp only at hCancel
    rw [← mul_assoc, inv_mul_cancel hKNe, one_mul, ← mul_assoc, inv_mul_cancel hKNe, one_mul] at hCancel
    exact hCancel
  have hSumUniform : ∀ n : Nat, sumConductance (uniformResList n R_ph) = cast n * inv R_ph := by
    intro n
    induction n with
    | zero =>
      change (0 : F) = (0 : F) * inv R_ph
      rw [zero_mul]
    | succ n0 ih =>
      change inv R_ph + sumConductance (uniformResList n0 R_ph) = (cast n0 + 1) * inv R_ph
      rw [ih, NonOrderedField.right_distrib, one_mul, add_comm]
  have hEffEq : effectiveMultiPlaneRes (uniformResList K R_ph) = R_eq := by
    unfold effectiveMultiPlaneRes
    rw [hSumUniform K]
    change inv (kF * inv R_ph) = R_eq
    have hGPos : (0 : F) < kF * inv R_ph := OrderedField.mul_pos hKPos (inv_pos hRph)
    have hProd : (kF * inv R_ph) * R_eq = 1 := by
      dsimp only [R_eq]
      rw [div_eq_mul_inv, mul_assoc kF (inv R_ph) (R_ph * inv kF),
          ← mul_assoc (inv R_ph) R_ph (inv kF), inv_mul_cancel (ne_of_gt hRph),
          one_mul, mul_inv_cancel hKNe]
    have hInv := congrArg (fun x => inv (kF * inv R_ph) * x) hProd
    dsimp only at hInv
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hGPos), one_mul, mul_one] at hInv
    exact hInv.symm
  have hReqLe : R_eq ≤ R_ph := by
    have h := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hKGe1 (le_of_lt hReqPos)
    rw [one_mul, hKReq] at h
    exact h
  have hStrict2 : 2 ≤ K → R_eq < R_ph ∧ P_tot < P_single := by
    intro hK2
    have hKGt1 : (1 : F) < kF := hCastGt1 K hK2
    have hReqLt : R_eq < R_ph := by
      have h := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hKGt1 hReqPos
      rw [one_mul, hKReq] at h
      exact h
    have hPtotPos : (0 : F) < P_tot := by
      rw [hPtotEq]
      exact OrderedField.mul_pos (OrderedField.mul_pos hItot hItot) hReqPos
    have hPtotLt : P_tot < P_single := by
      have h := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hKGt1 hPtotPos
      rw [one_mul, hKPtot] at h
      exact h
    exact ⟨hReqLt, hPtotLt⟩
  exact ⟨⟨hIphPos, hKIph, hCapScale, hImaxPos⟩, hK2Pph, ⟨hKPtot, hPtotEq⟩,
         ⟨hEffEq, hReqPos, hKReq, hReqLe, hStrict2⟩⟩

end TurnkeyPcba

end AxiomaticCircuits
