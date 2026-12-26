# `FieldLean.Topology.KirchhoffMatrixTreeHomology`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Topology/KirchhoffMatrixTreeHomology.lean`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean)
- **Verified Metrics:** `7,499` lines · `84` public theorems · `145` private theorems · `114` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.CwKirchhoffHodge — All-Degree CW Chain-Homotopy/Subdivision Homology Invariance & General Finite-Graph Hodge / Kirchhoff Effective Resistance Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`) unification of general cellular algebraic topology and arbitrary-size finite network theory over any…

## Public Zero-Axiom Theorems (`84`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L172`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L172) | `VecEq.refl` | — |
| [`L175`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L175) | `VecEq.symm` | — |
| [`L178`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L178) | `VecEq.trans` | — |
| [`L203`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L203) | `IsLinearVecOp.map_sub` | — |
| [`L220`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L220) | `matVecOp_isLinear` | — |
| [`L338`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L338) | `zero_isCycleSucc` | — |
| [`L342`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L342) | `boundary_isCycleSucc` | — |
| [`L347`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L347) | `homologous0_refl` | — |
| [`L351`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L351) | `homologous0_symm` | — |
| [`L360`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L360) | `homologous0_trans` | — |
| [`L374`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L374) | `homologousSucc_refl` | — |
| [`L378`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L378) | `homologousSucc_symm` | — |
| [`L388`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L388) | `homologousSucc_trans` | — |
| [`L403`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L403) | `chainMap_preserves_cycleSucc` | — |
| [`L412`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L412) | `chainMap_respects_homologous0` | — |
| [`L422`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L422) | `chainMap_respects_homologousSucc` | — |
| [`L439`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L439) | `chainHomotopyEquiv_induces_homology_bijection` | **Theorem 4A (All-Degree CW Chain-Homotopy Homology Bijection without `Quot.sound`)**: Every `ChainHomotopyEquiv C D` induces an explicit Setoid isomorphism… |
| [`L488`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L488) | `chainEquivTower_induces_homology_bijection` | **Theorem 4B (Tower-of-Subdivisions Cellular Homology Invariance)**: Any finite tower `T : ChainEquivTower C D` of elementary CW subdivisions / chain-homotopy… |
| [`L858`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L858) | `rp2SubdividedTower_rat_homology_verified` | Concrete unconditional $\mathbb{RP}^2$ CW homology witness over `FieldLeanRat`: 1. Every 1-cycle in $C_1(\mathbb{RP}^2; \mathbb{Q})$ is homologous to $0$… |
| [`L897`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L897) | `extendVec_castSucc` | — |
| [`L904`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L904) | `extendVec_last` | — |
| [`L909`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L909) | `extendVec_eta` | — |
| [`L983`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L983) | `kronReduceMat_preserves_symPosDef` | — |
| [`L1055`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1055) | `kronSolve_spec_and_unique` | **Inductive Schur/Kron SPD Linear Solver Soundness & Uniqueness**: For ANY `n : Nat`, ANY symmetric positive-definite `A`, and ANY `b : Fin n → F`… |
| [`L1169`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1169) | `weightedEdgeEnergy_nonneg` | — |
| [`L1174`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1174) | `resistanceFlowEnergy_nonneg` | — |
| [`L1180`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1180) | `hodge_cut_cycle_weighted_orthog` | Exact $g$-weighted cut/cycle orthogonality and Pythagorean energy splitting on ANY `CircuitGraph V E`. |
| [`L1394`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1394) | `groundedLaplacian_isSymPosDef` | On ANY connected finite multigraph `G : CircuitGraph (n + 1) E` with `∀ e, 0 < g e`, the $n \times n$ reduced grounded Laplacian `groundedLaplacian G g` is… |
| [`L1475`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1475) | `finGraph_hodge_cut_cycle_orthogonal_decomposition` | **Theorem 4C (General Finite Connected Multigraph Weighted Hodge Decomposition & Uniqueness)**: For ANY connected multigraph `G : CircuitGraph (n + 1) E`… |
| [`L1574`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1574) | `extendMask_castSucc` | — |
| [`L1581`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1581) | `extendMask_last` | — |
| [`L1594`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1594) | `sumSubsets_congr` | — |
| [`L1604`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1604) | `sumSubsets_mul_left` | — |
| [`L1646`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1646) | `kirchhoff_maskPoly_deletion_contraction` | **Theorem 4D (Generic Boolean-Mask Shannon-Expansion Deletion–Contraction)**: For ANY boolean predicate `isTree : (Fin (E + 1) → Bool) → Bool` whose… |
| [`L1923`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1923) | `kirchhoff_universal_effective_resistance_and_thomson_rayleigh` | **Theorem 4E (Universal Kirchhoff Effective Resistance, Dirichlet Dual, Thomson & Rayleigh Laws)**: For ANY connected multigraph `G : CircuitGraph (n + 1) E`… |
| [`L2094`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2094) | `wheatstoneGraph_connected` | — |
| [`L2120`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2120) | `wheatstoneUnitCond_pos` | — |
| [`L2124`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2124) | `wheatstoneLaplacian_isSymPosDef` | Concrete `IsSymPosDef` witness on the $3 \times 3$ Wheatstone grounded Laplacian over `FieldLeanRat`. |
| [`L2130`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2130) | `demoWheatstoneMatVecOp_isLinear` | Concrete `IsLinearVecOp` witness on the $3 \times 3$ Wheatstone grounded Laplacian over `FieldLeanRat`. |
| [`L2157`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2157) | `wheatstone_kirchhoff_eight_trees_and_reff_pos` | Concrete Wheatstone bridge boolean-mask deletion–contraction & positivity witness: 1. Deletion–contraction splits the 8 masks into $4 + 1 \cdot 4 = 8$, and 2.… |
| [`L2203`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2203) | `matVecOp_isFLinear` | Concrete witness that every matrix operator `matVecOp A` is `F`-linear. |
| [`L2216`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2216) | `chainHomotopyEquiv_induces_full_homology_bijection` | **Strengthened Theorem 4A (Full Bidirectional Setoid Homology Bijection, `H5`)**: Includes cycle preservation, `Homologous0` & `HomologousSucc` Setoid… |
| [`L2253`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2253) | `chainEquivTower_induces_full_homology_bijection` | **Strengthened Theorem 4B (Full Bidirectional Tower Homology Bijection, `H5`)**: Includes cycle preservation, `Homologous0` & `HomologousSucc` Setoid… |
| [`L2318`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2318) | `IsRLinearVecOp.map_sub` | — |
| [`L2464`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2464) | `ringHomologous0_refl` | — |
| [`L2468`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2468) | `ringHomologous0_symm` | — |
| [`L2477`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2477) | `ringHomologous0_trans` | — |
| [`L2493`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2493) | `ringHomologousSucc_refl` | — |
| [`L2497`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2497) | `ringHomologousSucc_symm` | — |
| [`L2507`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2507) | `ringHomologousSucc_trans` | — |
| [`L2523`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2523) | `ringChainMap_preserves_cycleSucc` | — |
| [`L2533`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2533) | `ringChainMap_respects_homologous0` | — |
| [`L2544`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2544) | `ringChainMap_respects_homologousSucc` | — |
| [`L2556`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2556) | `ringChainHomotopyEquiv_induces_full_homology_bijection` | **Ring-Polymorphic Theorem 4A (All-Degree CW Chain-Homotopy Full Homology Bijection over `m177_CommRingCore R`)**. |
| [`L2610`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2610) | `ringChainEquivTower_induces_full_homology_bijection` | **Ring-Polymorphic Theorem 4B (Tower-of-Subdivisions Full Homology Bijection over `m177_CommRingCore R`)**. |
| [`L3451`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L3451) | `rp2SubdividedTower_int_torsion_and_h0_verified` | **Concrete `Int` $\mathbb{RP}^2$ Integral Homology & Order-2 Torsion Theorem (`H4`, `H8`)**: Over `cwIntCommRingCore` (characteristic 0, `2` NOT invertible)… |
| [`L4406`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4406) | `kirchhoff_graphTreePoly_deletion_contraction` | **True Graph-Theoretic Deletion–Contraction Theorem (`H2`)**: On the actual graph spanning-tree enumerator `isGraphSpanningTree G` with ZERO `hDel`/`hCon`… |
| [`L4438`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4438) | `wheatstoneGraph_isGraphSpanningTree_eq` | **Exact Graph-Verified Spanning-Tree Equivalence on the Wheatstone Bridge (`H3`)**: Proves by exhaustive kernel check over all `2^5 = 32` (and `2^4 = 16`)… |
| [`L4655`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4655) | `groundedLaplacian_isSymPosDef_of_posSubgraph` | **Strengthened Theorem 4B (`H7`)**: `groundedLaplacian G g` is symmetric positive definite under the weaker hypothesis `IsPosSubgraphConnectedToGround G g`… |
| [`L4681`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4681) | `twoTerminalEffectiveResistance_self` | `R_eff(G, g, u, u) = 0`. |
| [`L4688`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4688) | `twoTerminalEffectiveResistance_symm` | Symmetry: `R_eff(G, g, u, v) = R_eff(G, g, v, u)` for any `IsSymPosDef` grounded Laplacian. |
| [`L4723`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4723) | `twoTerminalEffectiveResistance_ground_eq` | Agreement with grounded `effectiveResistance` when `v = lastFin n`. |
| [`L4784`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4784) | `detMat_congr` | Entrywise congruence for `detMat`. |
| [`L4797`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4797) | `detMat_zero_mat` | Determinant of the zero matrix is `0` for `n ≥ 1`. |
| [`L4817`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4817) | `wheatstoneBoostedE0Cond_pos` | — |
| [`L4834`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4834) | `wheatstone_matrix_tree_exact_reff_and_rayleigh` | **Exact Wheatstone Matrix-Tree, Rational `R_eff = 1` & Rayleigh Monotonicity Theorem (`H1`, `H3`, `H8`)**: 1. **Matrix-Tree Identity**… |
| [`L5129`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5129) | `maskReachesAllGround_imp_le_maskEdgeCount` | Every edge-mask connecting all `n + 1` vertices to ground must contain at least `n` active edges. |
| [`L5211`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5211) | `isGraphSpanningTree_extend_true_loop` | A self-loop edge can never belong to any spanning tree of `G`. |
| [`L5243`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5243) | `kirchhoffTreePoly_one_vertex` | Spanning-tree polynomial of any 1-vertex graph (with arbitrary parallel self-loops) is `1`. |
| [`L5561`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5561) | `detMat_swapAdjCol` | Swapping adjacent columns `k` and `k + 1` negates `detMat`. |
| [`L5879`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5879) | `detMat_swapAdjRow` | Swapping adjacent rows `k` and `k + 1` negates `detMat`. |
| [`L6039`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6039) | `detMat_moveRowColFront` | Moving both row `p` and column `p` to `(0, 0)` preserves `detMat` exactly. |
| [`L6196`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6196) | `detMat_addRowToRow` | Adding row `p` to row `q` (`p ≠ q`) preserves `detMat`. |
| [`L6308`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6308) | `detMat_add_diag_at` | Rank-1 diagonal update at `(p, p)` splits linearly into `det B + w * det (B_{p,p})`. |
| [`L6427`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6427) | `detMat_expand_col0` | Cofactor expansion of `detMat` along column `0`. |
| [`L6519`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6519) | `detMat_transpose` | **Transpose invariance of `detMat`**: `detMat n Aᵀ = detMat n A`. |
| [`L6531`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6531) | `detMat_addColToCol` | Adding column `p` to column `q` (`p ≠ q`) preserves `detMat`. |
| [`L6539`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6539) | `detMat_addRowScaledToRow` | Adding `c` times row `p` to row `q` (`p ≠ q`) preserves `detMat`. |
| [`L6616`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6616) | `detMat_addColScaledToCol` | Adding `c` times column `p` to column `q` (`p ≠ q`) preserves `detMat`. |
| [`L6679`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6679) | `detMat_cramer_col` | **Cramer's Rule (single entry)**: if `matVecOp A x = e_s`, then `detMat (n + 1) A * x s = detMat n (subMatrix A s s)`. |
| [`L6807`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6807) | `detMat_pos_of_isSymPosDef` | **Determinant Positivity for SPD Matrices (Schur Complement Induction)**: For every symmetric positive-definite `n × n` matrix `A` over an ordered field `F`… |
| [`L6948`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6948) | `subMatrix_groundedLaplacian_eq_contractVertexToGround` | **Submatrix of `groundedLaplacian G g` at `(s, s)` equals `groundedLaplacian (G / s~gnd) g`.** |
| [`L7013`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L7013) | `kirchhoff_matrix_tree_det_groundedLaplacian` | **General-`(n, E)` Kirchhoff Matrix-Tree Theorem**: For EVERY finite circuit graph `G : CircuitGraph (n + 1) E` and conductance vector `g : Fin E → F` over… |
| [`L7454`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L7454) | `kirchhoff_effectiveResistance_eq_treePoly_ratio` | **General Two-Tree Effective-Resistance Theorem**: For any connected graph `G : CircuitGraph (m + 2) E`, strictly positive conductances `g`, and non-ground… |
