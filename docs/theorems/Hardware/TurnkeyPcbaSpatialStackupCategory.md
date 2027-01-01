# `FieldLean.Hardware.TurnkeyPcbaSpatialStackupCategory`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean)
- **Verified Metrics:** `2,118` lines · `24` public theorems · `0` private theorems · `59` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Spatial Sheaf Excision, Grothendieck Stackup Fibration, $D_4 \ltimes \mathbb{Z}^2$ Groupoid & Orbifold Collapse (`TKP-SCAL30`–`TKP-SCAL33`) Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`, `0 warnings`, `0 maxHeartbeats` overrides, `0` thin `equiv`) genuinely **non-thin** categorical scaling theorems for…

## Public Zero-Axiom Theorems (`24`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L86`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L86) | `boxDisjoint_symm` | Symmetry of strict 2D box disjointness (`0` axioms). |
| [`L163`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L163) | `cuBoundaryTagSum_append` | Boundary tag sum distributes additively across list concatenation (`0` axioms). |
| [`L219`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L219) | `cuCobordismUCat_non_thin` | **Theorem TKP-SCAL30A (`cuCobordismUCat_non_thin`)**: Constructive non-thinness of `CuCobordismUCat`: two cobordisms spanning `0 → 1000` with distinct… |
| [`L238`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L238) | `spatial_sheaf_drc_excision` | **Theorem TKP-SCAL30B (`spatial_sheaf_drc_excision`)**: Constructive Spatial Sheaf Excision across a vertical cut `xCut` with collar half-width `hc ≥ 0` (`0`… |
| [`L364`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L364) | `mayer_vietoris_blind_lvs_gluing` | **Theorem TKP-SCAL30C (`mayer_vietoris_blind_lvs_gluing`)**: Constructive Mayer–Vietoris $H_0$ Tag-Blind LVS Pushout (`0` axioms). Given two 3D copper… |
| [`L439`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L439) | `balanced_spatial_tree_drc_excision` | **Theorem TKP-SCAL30D (`balanced_spatial_tree_drc_excision`)**: Divide-and-conquer hierarchical spatial-tree DRC gluing (`0` axioms): if every leaf of a… |
| [`L595`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L595) | `stackupFibrationUCat_non_thin` | **Theorem TKP-SCAL31A (`stackupFibrationUCat_non_thin`)**: Constructive non-thinness of `StackupFibrationUCat`: upgrading a 2-layer board to a 4-layer stackup… |
| [`L647`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L647) | `stackup_fibration_exact_layer_decoupling` | **Theorem TKP-SCAL31B (`stackup_fibration_exact_layer_decoupling`)**: Exact Grothendieck fibration decoupling (`0` axioms): assuming all primitives lie in… |
| [`L716`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L716) | `stackup_plane_insertion_preserves_drc_zero_recheck` | **Theorem TKP-SCAL31C (`stackup_plane_insertion_preserves_drc_zero_recheck`)**: $O(1)$ Stackup Plane-Insertion Pullback (`0` axioms): for ANY injective layer… |
| [`L795`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L795) | `stackup_monotone_via_lifting_preserves_spans` | **Theorem TKP-SCAL31E (`stackup_monotone_via_lifting_preserves_spans`)**: Under any monotone injective stackup embedding `emb : b.numLayers ↪ L2` (such as… |
| [`L860`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L860) | `multiPlane_rayleigh_parallel_conductance_drop` | **Theorem TKP-SCAL31D (`multiPlane_rayleigh_parallel_conductance_drop`)**: 3D Multi-Plane Rayleigh Parallel Conductance & Strict Impedance Drop (`0` axioms)… |
| [`L1120`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1120) | `applyD4Linear_thenApply` | Linear action of `D4Sym` respects `D4Sym.thenApply` (`0` axioms). |
| [`L1129`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1129) | `applyD4Linear_add` | Linear action of `D4Sym` is additive on `ℤ²` (`0` axioms). |
| [`L1138`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1138) | `applyD4Point_comp` | Point action of `RigidMotion2D` is a faithful monoid/group action (`0` axioms). |
| [`L1232`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1232) | `d4RigidMotionGroupoidUCat_non_thin` | **Theorem TKP-SCAL32A (`d4RigidMotionGroupoidUCat_non_thin`)**: Constructive non-thinness of `D4RigidMotionGroupoidUCat`: identity `rot0@(0,0)` and… |
| [`L1240`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1240) | `d4_isometry_preserves_boxDisjoint` | **Theorem TKP-SCAL32B (`d4_isometry_preserves_boxDisjoint`)**: Every planar rigid motion `m ∈ D_4 ⋉ ℤ²` unconditionally preserves strict 2D box separation… |
| [`L1349`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1349) | `d4_isometry_preserves_footprint_drc` | **Theorem TKP-SCAL32C (`d4_isometry_preserves_footprint_drc`)**: Certifying ANY arbitrary footprint `fp` ONCE in local coordinates certifies ALL placements… |
| [`L1398`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1398) | `bga_lattice_quotient_o1_drc` | **Theorem TKP-SCAL32D (`bga_lattice_quotient_o1_drc`)**: BGA / QFN Lattice Quotient $O(P^2) \to O(1)$ DRC Certification (`0` axioms): for… |
| [`L1535`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1535) | `d4_isometry_preserves_boxContained` | Rigid motions `m ∈ D_4 ⋉ ℤ²` preserve axis-aligned box containment (`0` axioms). |
| [`L1582`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1582) | `minkowski_hull_disjoint_implies_all_pads_disjoint` | **Theorem TKP-SCAL32E (`minkowski_hull_disjoint_implies_all_pads_disjoint`)**: Minkowski Hull Kan Extension (`0` axioms): given two arbitrary footprints… |
| [`L1638`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1638) | `minkowski_hull_d4_placed_disjoint` | **Corollary (`minkowski_hull_d4_placed_disjoint`)**: Combining `D_4 ⋉ ℤ²` containment preservation with Minkowski hull separation: if two locally contained… |
| [`L1754`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1754) | `orbifoldArrayUCat_non_thin` | **Theorem TKP-SCAL33A (`orbifoldArrayUCat_non_thin`)**: Constructive non-thinness of `OrbifoldArrayUCat`: two 4-channel arrays with different channel strides… |
| [`L1780`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1780) | `orbifold_k_array_o1_drc_certification` | **Theorem TKP-SCAL33B (`orbifold_k_array_o1_drc_certification`)**: Equivariant Orbifold $O(1)$ DRC Collapse (`0` axioms): given ONE internally pairwise… |
| [`L1976`](../../../FieldLean/Hardware/TurnkeyPcbaSpatialStackupCategory.lean#L1976) | `orbifold_k_phase_parallel_current_and_impedance` | **Theorem TKP-SCAL33C (`orbifold_k_phase_parallel_current_and_impedance`)**: Equivariant $K$-Phase Parallel Current Sharing, Joule Loss Collapse & Impedance… |
