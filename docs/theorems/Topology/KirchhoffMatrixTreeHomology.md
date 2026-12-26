# `FieldLean.Topology.KirchhoffMatrixTreeHomology`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Topology/KirchhoffMatrixTreeHomology.lean`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean)
- **Verified Metrics:** `7,033` lines · `84` public theorems · `94` private theorems · `114` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/topology_kirchhoff_matrix_tree_and_cw_chain_homotopy.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.CwKirchhoffHodge — All-Degree CW Chain-Homotopy/Subdivision Homology Invariance & General Finite-Graph Hodge / Kirchhoff Effective Resistance Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`) unification of general cellular algebraic topology and arbitrary-size finite network theory over any…

## Public Zero-Axiom Theorems (`84`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L83`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L83) | `VecEq.refl` | — |
| [`L86`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L86) | `VecEq.symm` | — |
| [`L89`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L89) | `VecEq.trans` | — |
| [`L114`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L114) | `IsLinearVecOp.map_sub` | — |
| [`L131`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L131) | `matVecOp_isLinear` | — |
| [`L249`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L249) | `zero_isCycleSucc` | — |
| [`L253`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L253) | `boundary_isCycleSucc` | — |
| [`L258`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L258) | `homologous0_refl` | — |
| [`L262`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L262) | `homologous0_symm` | — |
| [`L271`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L271) | `homologous0_trans` | — |
| [`L285`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L285) | `homologousSucc_refl` | — |
| [`L289`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L289) | `homologousSucc_symm` | — |
| [`L299`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L299) | `homologousSucc_trans` | — |
| [`L314`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L314) | `chainMap_preserves_cycleSucc` | — |
| [`L323`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L323) | `chainMap_respects_homologous0` | — |
| [`L333`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L333) | `chainMap_respects_homologousSucc` | — |
| [`L350`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L350) | `chainHomotopyEquiv_induces_homology_bijection` | **Theorem 4A (All-Degree CW Chain-Homotopy Homology Bijection without `Quot.sound`)**: Every `ChainHomotopyEquiv C D` induces an explicit Setoid isomorphism… |
| [`L399`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L399) | `chainEquivTower_induces_homology_bijection` | **Theorem 4B (Tower-of-Subdivisions Cellular Homology Invariance)**: Any finite tower `T : ChainEquivTower C D` of elementary CW subdivisions / chain-homotopy… |
| [`L769`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L769) | `rp2SubdividedTower_rat_homology_verified` | Concrete unconditional $\mathbb{RP}^2$ CW homology witness over `FieldLeanRat`: 1. Every 1-cycle in $C_1(\mathbb{RP}^2; \mathbb{Q})$ is homologous to $0$… |
| [`L808`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L808) | `extendVec_castSucc` | — |
| [`L815`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L815) | `extendVec_last` | — |
| [`L820`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L820) | `extendVec_eta` | — |
| [`L894`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L894) | `kronReduceMat_preserves_symPosDef` | — |
| [`L966`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L966) | `kronSolve_spec_and_unique` | **Inductive Schur/Kron SPD Linear Solver Soundness & Uniqueness**: For ANY `n : Nat`, ANY symmetric positive-definite `A`, and ANY `b : Fin n → F`… |
| [`L1080`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1080) | `weightedEdgeEnergy_nonneg` | — |
| [`L1085`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1085) | `resistanceFlowEnergy_nonneg` | — |
| [`L1091`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1091) | `hodge_cut_cycle_weighted_orthog` | Exact $g$-weighted cut/cycle orthogonality and Pythagorean energy splitting on ANY `CircuitGraph V E`. |
| [`L1305`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1305) | `groundedLaplacian_isSymPosDef` | On ANY connected finite multigraph `G : CircuitGraph (n + 1) E` with `∀ e, 0 < g e`, the $n \times n$ reduced grounded Laplacian `groundedLaplacian G g` is… |
| [`L1356`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1356) | `finGraph_hodge_cut_cycle_orthogonal_decomposition` | **Theorem 4C (General Finite Connected Multigraph Weighted Hodge Decomposition & Uniqueness)**: For ANY connected multigraph `G : CircuitGraph (n + 1) E`… |
| [`L1455`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1455) | `extendMask_castSucc` | — |
| [`L1462`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1462) | `extendMask_last` | — |
| [`L1475`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1475) | `sumSubsets_congr` | — |
| [`L1485`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1485) | `sumSubsets_mul_left` | — |
| [`L1527`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1527) | `kirchhoff_maskPoly_deletion_contraction` | **Theorem 4D (Generic Boolean-Mask Shannon-Expansion Deletion–Contraction)**: For ANY boolean predicate `isTree : (Fin (E + 1) → Bool) → Bool` whose… |
| [`L1804`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1804) | `kirchhoff_universal_effective_resistance_and_thomson_rayleigh` | **Theorem 4E (Universal Kirchhoff Effective Resistance, Dirichlet Dual, Thomson & Rayleigh Laws)**: For ANY connected multigraph `G : CircuitGraph (n + 1) E`… |
| [`L1975`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L1975) | `wheatstoneGraph_connected` | — |
| [`L2001`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2001) | `wheatstoneUnitCond_pos` | — |
| [`L2005`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2005) | `wheatstoneLaplacian_isSymPosDef` | Concrete `IsSymPosDef` witness on the $3 \times 3$ Wheatstone grounded Laplacian over `FieldLeanRat`. |
| [`L2011`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2011) | `demoWheatstoneMatVecOp_isLinear` | Concrete `IsLinearVecOp` witness on the $3 \times 3$ Wheatstone grounded Laplacian over `FieldLeanRat`. |
| [`L2038`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2038) | `wheatstone_kirchhoff_eight_trees_and_reff_pos` | Concrete Wheatstone bridge boolean-mask deletion–contraction & positivity witness: 1. Deletion–contraction splits the 8 masks into $4 + 1 \cdot 4 = 8$, and 2.… |
| [`L2084`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2084) | `matVecOp_isFLinear` | Concrete witness that every matrix operator `matVecOp A` is `F`-linear. |
| [`L2097`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2097) | `chainHomotopyEquiv_induces_full_homology_bijection` | **Strengthened Theorem 4A (Full Bidirectional Setoid Homology Bijection, `H5`)**: Includes cycle preservation, `Homologous0` & `HomologousSucc` Setoid… |
| [`L2134`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2134) | `chainEquivTower_induces_full_homology_bijection` | **Strengthened Theorem 4B (Full Bidirectional Tower Homology Bijection, `H5`)**: Includes cycle preservation, `Homologous0` & `HomologousSucc` Setoid… |
| [`L2199`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2199) | `IsRLinearVecOp.map_sub` | — |
| [`L2332`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2332) | `ringHomologous0_refl` | — |
| [`L2336`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2336) | `ringHomologous0_symm` | — |
| [`L2345`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2345) | `ringHomologous0_trans` | — |
| [`L2361`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2361) | `ringHomologousSucc_refl` | — |
| [`L2365`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2365) | `ringHomologousSucc_symm` | — |
| [`L2375`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2375) | `ringHomologousSucc_trans` | — |
| [`L2391`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2391) | `ringChainMap_preserves_cycleSucc` | — |
| [`L2401`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2401) | `ringChainMap_respects_homologous0` | — |
| [`L2412`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2412) | `ringChainMap_respects_homologousSucc` | — |
| [`L2424`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2424) | `ringChainHomotopyEquiv_induces_full_homology_bijection` | **Ring-Polymorphic Theorem 4A (All-Degree CW Chain-Homotopy Full Homology Bijection over `m177_CommRingCore R`)**. |
| [`L2478`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2478) | `ringChainEquivTower_induces_full_homology_bijection` | **Ring-Polymorphic Theorem 4B (Tower-of-Subdivisions Full Homology Bijection over `m177_CommRingCore R`)**. |
| [`L2994`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L2994) | `rp2SubdividedTower_int_torsion_and_h0_verified` | **Concrete `Int` $\mathbb{RP}^2$ Integral Homology & Order-2 Torsion Theorem (`H4`, `H8`)**: Over `cwIntCommRingCore` (characteristic 0, `2` NOT invertible)… |
| [`L3940`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L3940) | `kirchhoff_graphTreePoly_deletion_contraction` | **True Graph-Theoretic Deletion–Contraction Theorem (`H2`)**: On the actual graph spanning-tree enumerator `isGraphSpanningTree G` with ZERO `hDel`/`hCon`… |
| [`L3972`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L3972) | `wheatstoneGraph_isGraphSpanningTree_eq` | **Exact Graph-Verified Spanning-Tree Equivalence on the Wheatstone Bridge (`H3`)**: Proves by exhaustive kernel check over all `2^5 = 32` (and `2^4 = 16`)… |
| [`L4189`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4189) | `groundedLaplacian_isSymPosDef_of_posSubgraph` | **Strengthened Theorem 4B (`H7`)**: `groundedLaplacian G g` is symmetric positive definite under the weaker hypothesis `IsPosSubgraphConnectedToGround G g`… |
| [`L4215`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4215) | `twoTerminalEffectiveResistance_self` | `R_eff(G, g, u, u) = 0`. |
| [`L4222`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4222) | `twoTerminalEffectiveResistance_symm` | Symmetry: `R_eff(G, g, u, v) = R_eff(G, g, v, u)` for any `IsSymPosDef` grounded Laplacian. |
| [`L4257`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4257) | `twoTerminalEffectiveResistance_ground_eq` | Agreement with grounded `effectiveResistance` when `v = lastFin n`. |
| [`L4318`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4318) | `detMat_congr` | Entrywise congruence for `detMat`. |
| [`L4331`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4331) | `detMat_zero_mat` | Determinant of the zero matrix is `0` for `n ≥ 1`. |
| [`L4351`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4351) | `wheatstoneBoostedE0Cond_pos` | — |
| [`L4368`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4368) | `wheatstone_matrix_tree_exact_reff_and_rayleigh` | **Exact Wheatstone Matrix-Tree, Rational `R_eff = 1` & Rayleigh Monotonicity Theorem (`H1`, `H3`, `H8`)**: 1. **Matrix-Tree Identity**… |
| [`L4663`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4663) | `maskReachesAllGround_imp_le_maskEdgeCount` | Every edge-mask connecting all `n + 1` vertices to ground must contain at least `n` active edges. |
| [`L4745`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4745) | `isGraphSpanningTree_extend_true_loop` | A self-loop edge can never belong to any spanning tree of `G`. |
| [`L4777`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L4777) | `kirchhoffTreePoly_one_vertex` | Spanning-tree polynomial of any 1-vertex graph (with arbitrary parallel self-loops) is `1`. |
| [`L5095`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5095) | `detMat_swapAdjCol` | Swapping adjacent columns `k` and `k + 1` negates `detMat`. |
| [`L5413`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5413) | `detMat_swapAdjRow` | Swapping adjacent rows `k` and `k + 1` negates `detMat`. |
| [`L5573`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5573) | `detMat_moveRowColFront` | Moving both row `p` and column `p` to `(0, 0)` preserves `detMat` exactly. |
| [`L5730`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5730) | `detMat_addRowToRow` | Adding row `p` to row `q` (`p ≠ q`) preserves `detMat`. |
| [`L5842`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5842) | `detMat_add_diag_at` | Rank-1 diagonal update at `(p, p)` splits linearly into `det B + w * det (B_{p,p})`. |
| [`L5961`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L5961) | `detMat_expand_col0` | Cofactor expansion of `detMat` along column `0`. |
| [`L6053`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6053) | `detMat_transpose` | **Transpose invariance of `detMat`**: `detMat n Aᵀ = detMat n A`. |
| [`L6065`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6065) | `detMat_addColToCol` | Adding column `p` to column `q` (`p ≠ q`) preserves `detMat`. |
| [`L6073`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6073) | `detMat_addRowScaledToRow` | Adding `c` times row `p` to row `q` (`p ≠ q`) preserves `detMat`. |
| [`L6150`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6150) | `detMat_addColScaledToCol` | Adding `c` times column `p` to column `q` (`p ≠ q`) preserves `detMat`. |
| [`L6213`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6213) | `detMat_cramer_col` | **Cramer's Rule (single entry)**: if `matVecOp A x = e_s`, then `detMat (n + 1) A * x s = detMat n (subMatrix A s s)`. |
| [`L6341`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6341) | `detMat_pos_of_isSymPosDef` | **Determinant Positivity for SPD Matrices (Schur Complement Induction)**: For every symmetric positive-definite `n × n` matrix `A` over an ordered field `F`… |
| [`L6482`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6482) | `subMatrix_groundedLaplacian_eq_contractVertexToGround` | **Submatrix of `groundedLaplacian G g` at `(s, s)` equals `groundedLaplacian (G / s~gnd) g`.** |
| [`L6547`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6547) | `kirchhoff_matrix_tree_det_groundedLaplacian` | **General-`(n, E)` Kirchhoff Matrix-Tree Theorem**: For EVERY finite circuit graph `G : CircuitGraph (n + 1) E` and conductance vector `g : Fin E → F` over… |
| [`L6988`](../../../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean#L6988) | `kirchhoff_effectiveResistance_eq_treePoly_ratio` | **General Two-Tree Effective-Resistance Theorem**: For any connected graph `G : CircuitGraph (m + 2) E`, strictly positive conductances `g`, and non-ground… |
