import FieldLean.Algebra.OrderedAndFiniteFields
import FieldLean.Analysis.RationalModel
import FieldLean.Algebra.SymmetricMonoidalCategory
import FieldLean.Algebra.MultivariatePolynomial

set_option autoImplicit false

/-!
# FieldLean.CwKirchhoffHodge — All-Degree CW Chain-Homotopy/Subdivision Homology Invariance & General Finite-Graph Hodge / Kirchhoff Effective Resistance

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`)
unification of general cellular algebraic topology and arbitrary-size finite network theory over
any `[OrderedField F]` and any commutative ring `m177_CommRingCore R`:

1. **All-Degree Cellular CW Chain Complexes, Chain-Homotopy Equivalence & Subdivision Towers**:
   - `ChainComplex F`, `ChainMap C D`, `ChainHomotopy f g`, `ChainHomotopyEquiv C D`, and
     `ChainEquivTower C D` (arbitrary finite towers of elementary cellular subdivisions).
   - Ring-polymorphic generalization `RingChainComplex CR` (`m177_CommRingCore R`) with
     `IsRLinearVecOp` (including `map_smul`) and `ringChainEquivTower_induces_full_homology_bijection`.
   - Quotient-free Setoid homology relations `Homologous0` and `HomologousSucc` (`0 Quot.sound`)
     in degree `0` and all positive degrees `k + 1`.
   - `chainHomotopyEquiv_induces_full_homology_bijection` and
     `chainEquivTower_induces_full_homology_bijection`: prove cycle preservation, bidirectional
     homology congruence, and round-trip Setoid homology bijections across all degrees `0` and `k + 1`
     (retaining the earlier `chainHomotopyEquiv_induces_homology_bijection` /
     `chainEquivTower_induces_homology_bijection` signatures for backward compatibility).
   - Concrete non-orientable 2-dimensional CW witness: minimal cellular $\mathbb{RP}^2$
     (`rp2CwChainComplex`, $\partial_2(f_0) = 2 e_0$) and edge-subdivided $\widetilde{\mathbb{RP}}^2$
     (`rp2SubdivChainComplex`) linked by `rp2SubdivHomotopyEquiv`, 1-step `rp2SubdividedTower`
     over `FieldLeanRat`, and genuine 2-step `Int` torsion-preserving round-trip tower
     `rp2IntRoundTripTower` (`rp2SubdividedTower_int_torsion_and_h0_verified`).

2. **Inductive Schur/Kron SPD Linear Solver, General Connected-Multigraph Hodge Decomposition,
   Kirchhoff Matrix-Tree Deletion–Contraction & Universal Thomson–Rayleigh Effective Resistance**:
   - `IsSymPosDef n A`, `kronReduceMat`, `kronSolve`: constructive $n \times n$ symmetric
     positive-definite Schur-complement / Kron-elimination solver (`kronSolve_spec_and_unique`).
   - `EdgePathToGround`, `IsConnectedToGround`, `IsPosSubgraphConnectedToGround`,
     `groundedLaplacian_isSymPosDef`, `groundedLaplacian_isSymPosDef_of_posSubgraph`, and
     `finGraph_hodge_cut_cycle_orthogonal_decomposition`: unique $g$-weighted orthogonal splitting
     $\omega = d^0 \phi + c$ ($\phi(\text{ref}) = 0$, $\partial_1(g \odot c) = 0$) with Pythagorean
     energy conservation on ANY connected finite multigraph `CircuitGraph (n + 1) E`.
   - `kirchhoff_maskPoly_deletion_contraction` (generic boolean-mask Shannon expansion),
     graph-theoretic `isGraphSpanningTree` & `kirchhoff_graphTreePoly_deletion_contraction`,
     constructive Laplace `detMat`, **Kirchhoff's Matrix-Tree Theorem**
     (`kirchhoff_matrix_tree_det_groundedLaplacian`), rational two-tree effective-resistance ratio
     (`kirchhoff_effectiveResistance_eq_treePoly_ratio`), and concrete 8-tree 5-edge Wheatstone bridge
     verification (`wheatstone_kirchhoff_eight_trees_and_reff_pos`,
     `wheatstone_matrix_tree_exact_reff_and_rayleigh`).
   - `kirchhoff_universal_effective_resistance_and_thomson_rayleigh` and gauge-invariant
     `twoTerminalEffectiveResistance`.
-/

namespace AxiomaticCircuits
namespace CwKirchhoffHodge

universe u

/-! ## Part 1: Ordered-Field & Finite-Sum Helpers (Zero `funext`, Zero Ring-Clone Helpers) -/

section OrderedFieldHelpers

variable {F : Type u} [OrderedField F]

private theorem ckh_ne_of_lt {a b : F} (h : a < b) : a ≠ b :=
  fun heq => OrderedField.lt_irrefl a (heq ▸ h)

private theorem ckh_add_left_comm (a b c : F) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private theorem ckh_mul_left_comm (a b c : F) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private theorem ckh_sq_add (a b : F) : sq (a + b) = sq a + (2 * (a * b) + sq b) := by
  unfold sq
  have h2 : (2 : F) * (a * b) = a * b + a * b := by
    change (1 + 1) * (a * b) = a * b + a * b
    rw [add_mul, one_mul]
  rw [h2, mul_add, add_mul, add_mul, mul_comm b a, add_assoc, add_assoc]

private theorem ckh_sq_zero : sq (0 : F) = 0 :=
  mul_zero 0

private theorem ckh_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  rcases OrderedField.lt_trichotomy x 0 with hlt | heq | hgt
  · have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ckh_ne_of_lt hlt)
    rw [h] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  · exact heq
  · have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hgt)
    rw [h] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)

private theorem ckh_mul_le_mul_of_nonneg_left {a b c : F}
    (hc : (0 : F) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  rcases (le_iff_lt_or_eq 0 c).mp hc with hcPos | hcZero
  · rcases (le_iff_lt_or_eq a b).mp hab with habLt | habEq
    · exact le_of_lt (mul_lt_mul_of_pos_left habLt hcPos)
    · rw [habEq]; exact le_refl _
  · rw [← hcZero, zero_mul, zero_mul]; exact le_refl 0

private theorem ckh_inv_le_inv_of_pos {a b : F}
    (ha : (0 : F) < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : (0 : F) < b := by
    rcases (le_iff_lt_or_eq a b).mp hab with hlt | heq
    · exact OrderedField.lt_trans ha hlt
    · rw [← heq]; exact ha
  rcases (le_iff_lt_or_eq a b).mp hab with hlt | heq
  · have h1 : a * (inv a * inv b) < b * (inv a * inv b) :=
      mul_lt_mul_of_pos_right hlt (OrderedField.mul_pos (inv_pos ha) (inv_pos hb))
    rw [← mul_assoc a (inv a) (inv b), mul_inv_cancel (ne_of_gt ha), one_mul,
        ckh_mul_left_comm b (inv a) (inv b), mul_inv_cancel (ne_of_gt hb), mul_one] at h1
    exact le_of_lt h1
  · rw [heq]; exact le_refl _

private theorem ckh_finSum_le :
    ∀ (n : Nat) (f g : Fin n → F),
      (∀ i : Fin n, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => le_refl 0
  | n + 1, f, g, hle =>
    hyst_add_le_add
      (ckh_finSum_le n (fun i => f (castSuccFin i)) (fun i => g (castSuccFin i))
        (fun i => hle (castSuccFin i)))
      (hle (lastFin n))

private theorem ckh_finSum_eq_zero_imp_all_zero :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ i : Fin n, (0 : F) ≤ f i) →
      finSum n f = 0 →
      ∀ i : Fin n, f i = 0
  | 0, _, _, _, i => nomatch i
  | n + 1, f, hnn, hsum, i => by
    have hInitNn : (0 : F) ≤ finSum n (fun k => f (castSuccFin k)) :=
      finSum_nonneg n (fun k => f (castSuccFin k)) (fun k => hnn (castSuccFin k))
    have hLastNn : (0 : F) ≤ f (lastFin n) := hnn (lastFin n)
    have hLastZero : f (lastFin n) = 0 := by
      rcases (le_iff_lt_or_eq 0 (f (lastFin n))).mp hLastNn with hPos | hEq
      · have hSumPos : (0 : F) < finSum n (fun k => f (castSuccFin k)) + f (lastFin n) :=
          add_pos_of_nonneg_of_pos hInitNn hPos
        change (0 : F) < finSum (n + 1) f at hSumPos
        rw [hsum] at hSumPos
        exact False.elim (OrderedField.lt_irrefl 0 hSumPos)
      · exact hEq.symm
    have hInitZero : finSum n (fun k => f (castSuccFin k)) = 0 := by
      change finSum n (fun k => f (castSuccFin k)) + f (lastFin n) = 0 at hsum
      rw [hLastZero, add_zero] at hsum
      exact hsum
    rcases lt_or_eq_of_lt_succ i.isLt with hlt | heq
    · have hiEq : i = castSuccFin ⟨i.val, hlt⟩ := fin_eq_of_val_eq rfl
      rw [hiEq]
      exact ckh_finSum_eq_zero_imp_all_zero n (fun k => f (castSuccFin k))
        (fun k => hnn (castSuccFin k)) hInitZero ⟨i.val, hlt⟩
    · have hiEq : i = lastFin n := fin_eq_of_val_eq heq
      rw [hiEq]; exact hLastZero

private theorem ckh_finSum_ite_right
    (n : Nat) (p : Fin n) (f : Fin n → F) :
    finSum n (fun v => if v = p then f v else 0) = f p :=
  (finSum_congr (fun v => by
    by_cases h : p = v
    · rw [if_pos h.symm, if_pos h]
    · have h' : v ≠ p := fun e => h e.symm
      rw [if_neg h', if_neg h])).trans (finSum_ite_eq n p f)

end OrderedFieldHelpers

/-! ## Part 2: Pointwise Vector Algebra & All-Degree Cellular CW Chain Homology (`0 Quot.sound`) -/

/-- Pointwise vector equality on `Fin n → F` (eliminates `funext`). -/
def VecEq {F : Type u} {n : Nat} (x y : Fin n → F) : Prop :=
  ∀ i : Fin n, x i = y i

theorem VecEq.refl {F : Type u} {n : Nat} (x : Fin n → F) : VecEq x x :=
  fun _ => rfl

theorem VecEq.symm {F : Type u} {n : Nat} {x y : Fin n → F} (h : VecEq x y) : VecEq y x :=
  fun i => (h i).symm

theorem VecEq.trans {F : Type u} {n : Nat} {x y z : Fin n → F}
    (h1 : VecEq x y) (h2 : VecEq y z) : VecEq x z :=
  fun i => (h1 i).trans (h2 i)

def vecZero {F : Type u} [OrderedField F] {n : Nat} : Fin n → F :=
  fun _ => 0

def vecAdd {F : Type u} [OrderedField F] {n : Nat} (x y : Fin n → F) : Fin n → F :=
  fun i => x i + y i

def vecNeg {F : Type u} [OrderedField F] {n : Nat} (x : Fin n → F) : Fin n → F :=
  fun i => -(x i)

def vecSub {F : Type u} [OrderedField F] {n : Nat} (x y : Fin n → F) : Fin n → F :=
  fun i => x i - y i

/-- Pointwise additive operator law between finite-dimensional chain spaces (`0 funext`);
    see `IsFLinearVecOp` for full `F`-linearity including `map_smul`. -/
structure IsLinearVecOp {F : Type u} [OrderedField F] {m n : Nat}
    (T : (Fin m → F) → (Fin n → F)) : Prop where
  congr    : ∀ {x y : Fin m → F}, VecEq x y → VecEq (T x) (T y)
  map_zero : VecEq (T vecZero) vecZero
  map_add  : ∀ x y : Fin m → F, VecEq (T (vecAdd x y)) (vecAdd (T x) (T y))
  map_neg  : ∀ x : Fin m → F, VecEq (T (vecNeg x)) (vecNeg (T x))

theorem IsLinearVecOp.map_sub {F : Type u} [OrderedField F] {m n : Nat}
    {T : (Fin m → F) → (Fin n → F)} (hT : IsLinearVecOp T)
    (x y : Fin m → F) : VecEq (T (vecSub x y)) (vecSub (T x) (T y)) := by
  intro i
  have hDecomp : VecEq (vecSub x y) (vecAdd x (vecNeg y)) :=
    fun j => sub_eq_add_neg (x j) (y j)
  calc T (vecSub x y) i
      = T (vecAdd x (vecNeg y)) i := hT.congr hDecomp i
    _ = T x i + T (vecNeg y) i := hT.map_add x (vecNeg y) i
    _ = T x i + (-(T y i)) := by rw [hT.map_neg y i]; rfl
    _ = vecSub (T x) (T y) i := (sub_eq_add_neg (T x i) (T y i)).symm

/-- Matrix-induced linear operator `(A x)_i = ∑_j A_{i,j} x_j`. -/
def matVecOp {F : Type u} [OrderedField F] {m n : Nat}
    (A : Fin n → Fin m → F) (x : Fin m → F) (i : Fin n) : F :=
  finSum m (fun j => A i j * x j)

theorem matVecOp_isLinear {F : Type u} [OrderedField F] {m n : Nat}
    (A : Fin n → Fin m → F) : IsLinearVecOp (matVecOp A) where
  congr := fun hxy i => finSum_congr (fun j => by rw [hxy j])
  map_zero := fun i => by
    unfold matVecOp vecZero
    calc finSum m (fun j => A i j * (0 : F))
        = finSum m (fun _ => (0 : F)) := finSum_congr (fun j => mul_zero (A i j))
      _ = 0 := finSum_zero m
  map_add := fun x y i => by
    unfold matVecOp vecAdd
    calc finSum m (fun j => A i j * (x j + y j))
        = finSum m (fun j => A i j * x j + A i j * y j) :=
            finSum_congr (fun j => mul_add (A i j) (x j) (y j))
      _ = finSum m (fun j => A i j * x j) + finSum m (fun j => A i j * y j) :=
            finSum_add m _ _
  map_neg := fun x i => by
    unfold matVecOp vecNeg
    calc finSum m (fun j => A i j * (-(x j)))
        = finSum m (fun j => -(A i j * x j)) :=
            finSum_congr (fun j => mul_neg (A i j) (x j))
      _ = -(finSum m (fun j => A i j * x j)) := finSum_neg m _

/-- All-degree $\mathbb{N}$-graded finite-dimensional cellular CW chain complex over `F`:
    $C_{k+2} \xrightarrow{d_{k+1}} C_{k+1} \xrightarrow{d_k} C_k$ with $d_k \circ d_{k+1} = 0$. -/
structure ChainComplex (F : Type u) [OrderedField F] where
  dim       : Nat → Nat
  d         : (k : Nat) → (Fin (dim (k + 1)) → F) → (Fin (dim k) → F)
  d_linear  : ∀ k : Nat, IsLinearVecOp (d k)
  d_sq_zero : ∀ (k : Nat) (x : Fin (dim (k + 2)) → F) (i : Fin (dim k)),
                d k (d (k + 1) x) i = 0

/-- All-degree cellular chain map $f_\bullet : C_\bullet \to D_\bullet$ commuting with boundary operators. -/
structure ChainMap {F : Type u} [OrderedField F] (C D : ChainComplex F) where
  f        : (k : Nat) → (Fin (C.dim k) → F) → (Fin (D.dim k) → F)
  f_linear : ∀ k : Nat, IsLinearVecOp (f k)
  comm     : ∀ (k : Nat) (x : Fin (C.dim (k + 1)) → F),
               VecEq (f k (C.d k x)) (D.d k (f (k + 1) x))

/-- Identity cellular chain map on `C`. -/
def ChainMap.id {F : Type u} [OrderedField F] (C : ChainComplex F) : ChainMap C C where
  f := fun _ x => x
  f_linear := fun _ =>
    { congr := fun h => h
      map_zero := fun _ => rfl
      map_add := fun _ _ _ => rfl
      map_neg := fun _ _ => rfl }
  comm := fun _ _ _ => rfl

/-- Composition `g ∘ f` of cellular chain maps. -/
def ChainMap.comp {F : Type u} [OrderedField F] {A B E : ChainComplex F}
    (g : ChainMap B E) (f : ChainMap A B) : ChainMap A E where
  f := fun k x => g.f k (f.f k x)
  f_linear := fun k =>
    { congr := fun h => (g.f_linear k).congr ((f.f_linear k).congr h)
      map_zero := ((g.f_linear k).congr (f.f_linear k).map_zero).trans (g.f_linear k).map_zero
      map_add := fun x y =>
        ((g.f_linear k).congr ((f.f_linear k).map_add x y)).trans
          ((g.f_linear k).map_add (f.f k x) (f.f k y))
      map_neg := fun x =>
        ((g.f_linear k).congr ((f.f_linear k).map_neg x)).trans
          ((g.f_linear k).map_neg (f.f k x)) }
  comm := fun k x =>
    ((g.f_linear k).congr (f.comm k x)).trans (g.comm k (f.f (k + 1) x))

/-- All-degree chain homotopy $s_k : C_k \to D_{k+1}$ between chain maps $f, g : C_\bullet \to D_\bullet$:
    - Degree $0$: $f_0(x) - g_0(x) = d^D_0(s_0(x))$,
    - Degree $k + 1$: $f_{k+1}(x) - g_{k+1}(x) = d^D_{k+1}(s_{k+1}(x)) + s_k(d^C_k(x))$. -/
structure ChainHomotopy {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (f g : ChainMap C D) where
  s         : (k : Nat) → (Fin (C.dim k) → F) → (Fin (D.dim (k + 1)) → F)
  s_congr   : ∀ (k : Nat) {x y : Fin (C.dim k) → F}, VecEq x y → VecEq (s k x) (s k y)
  s_zero    : ∀ (k : Nat), VecEq (s k vecZero) vecZero
  htpy_zero : ∀ (x : Fin (C.dim 0) → F),
                VecEq (vecSub (f.f 0 x) (g.f 0 x)) (D.d 0 (s 0 x))
  htpy_succ : ∀ (k : Nat) (x : Fin (C.dim (k + 1)) → F),
                VecEq (vecSub (f.f (k + 1) x) (g.f (k + 1) x))
                  (vecAdd (D.d (k + 1) (s (k + 1) x)) (s k (C.d k x)))

/-- Chain-homotopy equivalence $C_\bullet \simeq D_\bullet$ (models cellular homotopy equivalence
    and elementary CW cellular subdivision). -/
structure ChainHomotopyEquiv {F : Type u} [OrderedField F] (C D : ChainComplex F) where
  toMap      : ChainMap C D
  invMap     : ChainMap D C
  left_htpy  : ChainHomotopy (ChainMap.comp invMap toMap) (ChainMap.id C)
  right_htpy : ChainHomotopy (ChainMap.comp toMap invMap) (ChainMap.id D)

/-- Finite tower of elementary cellular subdivisions / chain-homotopy equivalences. -/
inductive ChainEquivTower {F : Type u} [OrderedField F] :
    ChainComplex F → ChainComplex F → Type u where
  | refl (C : ChainComplex F) : ChainEquivTower C C
  | step {A B E : ChainComplex F} (e : ChainHomotopyEquiv A B)
      (rest : ChainEquivTower B E) : ChainEquivTower A E

def ChainEquivTower.forwardMap {F : Type u} [OrderedField F] {C D : ChainComplex F} :
    ChainEquivTower C D → ChainMap C D
  | .refl C => ChainMap.id C
  | .step e rest => ChainMap.comp rest.forwardMap e.toMap

def ChainEquivTower.backwardMap {F : Type u} [OrderedField F] {C D : ChainComplex F} :
    ChainEquivTower C D → ChainMap D C
  | .refl C => ChainMap.id C
  | .step e rest => ChainMap.comp e.invMap rest.backwardMap

/-- Degree-`0` Setoid homology relation: $z_1 \sim_0 z_2 \iff \exists b \in C_1,\ z_1 - z_2 = \partial_1 b$. -/
def Homologous0 {F : Type u} [OrderedField F] (C : ChainComplex F)
    (z1 z2 : Fin (C.dim 0) → F) : Prop :=
  ∃ b : Fin (C.dim 1) → F, VecEq (vecSub z1 z2) (C.d 0 b)

/-- Degree-`(k + 1)` cycle predicate: $z \in \ker(\partial_{k+1})$. -/
def IsCycleSucc {F : Type u} [OrderedField F] (C : ChainComplex F) (k : Nat)
    (z : Fin (C.dim (k + 1)) → F) : Prop :=
  VecEq (C.d k z) vecZero

/-- Degree-`(k + 1)` Setoid homology relation: $z_1 \sim_{k+1} z_2 \iff \exists b \in C_{k+2},\ z_1 - z_2 = \partial_{k+2} b$. -/
def HomologousSucc {F : Type u} [OrderedField F] (C : ChainComplex F) (k : Nat)
    (z1 z2 : Fin (C.dim (k + 1)) → F) : Prop :=
  ∃ b : Fin (C.dim (k + 2)) → F, VecEq (vecSub z1 z2) (C.d (k + 1) b)

theorem zero_isCycleSucc {F : Type u} [OrderedField F] (C : ChainComplex F) (k : Nat) :
    IsCycleSucc C k vecZero :=
  (C.d_linear k).map_zero

theorem boundary_isCycleSucc {F : Type u} [OrderedField F] (C : ChainComplex F) (k : Nat)
    (b : Fin (C.dim (k + 2)) → F) :
    IsCycleSucc C k (C.d (k + 1) b) :=
  fun i => C.d_sq_zero k b i

theorem homologous0_refl {F : Type u} [OrderedField F] (C : ChainComplex F)
    (z : Fin (C.dim 0) → F) : Homologous0 C z z :=
  ⟨vecZero, fun i => (sub_self (z i)).trans ((C.d_linear 0).map_zero i).symm⟩

theorem homologous0_symm {F : Type u} [OrderedField F] (C : ChainComplex F)
    {z1 z2 : Fin (C.dim 0) → F} (h : Homologous0 C z1 z2) : Homologous0 C z2 z1 := by
  obtain ⟨b, hb⟩ := h
  refine ⟨vecNeg b, fun i => ?_⟩
  calc z2 i - z1 i
      = -(z1 i - z2 i) := (neg_sub (z1 i) (z2 i)).symm
    _ = -(C.d 0 b i) := congrArg Neg.neg (hb i)
    _ = C.d 0 (vecNeg b) i := ((C.d_linear 0).map_neg b i).symm

theorem homologous0_trans {F : Type u} [OrderedField F] (C : ChainComplex F)
    {z1 z2 z3 : Fin (C.dim 0) → F}
    (h12 : Homologous0 C z1 z2) (h23 : Homologous0 C z2 z3) : Homologous0 C z1 z3 := by
  obtain ⟨b1, hb1⟩ := h12
  obtain ⟨b2, hb2⟩ := h23
  refine ⟨vecAdd b1 b2, fun i => ?_⟩
  calc z1 i - z3 i
      = (z1 i - z2 i) + (z2 i - z3 i) := (sub_add_sub_cancel (z1 i) (z2 i) (z3 i)).symm
    _ = C.d 0 b1 i + C.d 0 b2 i := by
        have e1 : z1 i - z2 i = C.d 0 b1 i := hb1 i
        have e2 : z2 i - z3 i = C.d 0 b2 i := hb2 i
        rw [e1, e2]
    _ = C.d 0 (vecAdd b1 b2) i := ((C.d_linear 0).map_add b1 b2 i).symm

theorem homologousSucc_refl {F : Type u} [OrderedField F] (C : ChainComplex F) (k : Nat)
    (z : Fin (C.dim (k + 1)) → F) : HomologousSucc C k z z :=
  ⟨vecZero, fun i => (sub_self (z i)).trans ((C.d_linear (k + 1)).map_zero i).symm⟩

theorem homologousSucc_symm {F : Type u} [OrderedField F] (C : ChainComplex F) (k : Nat)
    {z1 z2 : Fin (C.dim (k + 1)) → F} (h : HomologousSucc C k z1 z2) :
    HomologousSucc C k z2 z1 := by
  obtain ⟨b, hb⟩ := h
  refine ⟨vecNeg b, fun i => ?_⟩
  calc z2 i - z1 i
      = -(z1 i - z2 i) := (neg_sub (z1 i) (z2 i)).symm
    _ = -(C.d (k + 1) b i) := congrArg Neg.neg (hb i)
    _ = C.d (k + 1) (vecNeg b) i := ((C.d_linear (k + 1)).map_neg b i).symm

theorem homologousSucc_trans {F : Type u} [OrderedField F] (C : ChainComplex F) (k : Nat)
    {z1 z2 z3 : Fin (C.dim (k + 1)) → F}
    (h12 : HomologousSucc C k z1 z2) (h23 : HomologousSucc C k z2 z3) :
    HomologousSucc C k z1 z3 := by
  obtain ⟨b1, hb1⟩ := h12
  obtain ⟨b2, hb2⟩ := h23
  refine ⟨vecAdd b1 b2, fun i => ?_⟩
  calc z1 i - z3 i
      = (z1 i - z2 i) + (z2 i - z3 i) := (sub_add_sub_cancel (z1 i) (z2 i) (z3 i)).symm
    _ = C.d (k + 1) b1 i + C.d (k + 1) b2 i := by
        have e1 : z1 i - z2 i = C.d (k + 1) b1 i := hb1 i
        have e2 : z2 i - z3 i = C.d (k + 1) b2 i := hb2 i
        rw [e1, e2]
    _ = C.d (k + 1) (vecAdd b1 b2) i := ((C.d_linear (k + 1)).map_add b1 b2 i).symm

theorem chainMap_preserves_cycleSucc {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (phi : ChainMap C D) (k : Nat) {z : Fin (C.dim (k + 1)) → F}
    (hz : IsCycleSucc C k z) : IsCycleSucc D k (phi.f (k + 1) z) := by
  intro i
  calc D.d k (phi.f (k + 1) z) i
      = phi.f k (C.d k z) i := (phi.comm k z i).symm
    _ = phi.f k vecZero i := (phi.f_linear k).congr hz i
    _ = 0 := (phi.f_linear k).map_zero i

theorem chainMap_respects_homologous0 {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (phi : ChainMap C D) {z1 z2 : Fin (C.dim 0) → F}
    (h : Homologous0 C z1 z2) : Homologous0 D (phi.f 0 z1) (phi.f 0 z2) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨phi.f 1 b, fun i => ?_⟩
  calc phi.f 0 z1 i - phi.f 0 z2 i
      = phi.f 0 (vecSub z1 z2) i := ((phi.f_linear 0).map_sub z1 z2 i).symm
    _ = phi.f 0 (C.d 0 b) i := (phi.f_linear 0).congr hb i
    _ = D.d 0 (phi.f 1 b) i := phi.comm 0 b i

theorem chainMap_respects_homologousSucc {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (phi : ChainMap C D) (k : Nat) {z1 z2 : Fin (C.dim (k + 1)) → F}
    (h : HomologousSucc C k z1 z2) :
    HomologousSucc D k (phi.f (k + 1) z1) (phi.f (k + 1) z2) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨phi.f (k + 2) b, fun i => ?_⟩
  calc phi.f (k + 1) z1 i - phi.f (k + 1) z2 i
      = phi.f (k + 1) (vecSub z1 z2) i := ((phi.f_linear (k + 1)).map_sub z1 z2 i).symm
    _ = phi.f (k + 1) (C.d (k + 1) b) i := (phi.f_linear (k + 1)).congr hb i
    _ = D.d (k + 1) (phi.f (k + 2) b) i := phi.comm (k + 1) b i

/-- **Theorem 4A (All-Degree CW Chain-Homotopy Homology Bijection without `Quot.sound`)**:
    Every `ChainHomotopyEquiv C D` induces an explicit Setoid isomorphism on cellular homology
    in degree `0` (`H_0`) and in EVERY positive degree `k + 1` (`H_{k+1}`):
    1. Cycle preservation in every degree `k + 1` in both directions,
    2. Well-definedness on homology equivalence classes in degrees `0` and `k + 1`, and
    3. Exact round-trip homology inverse laws `(inv ∘ fwd)(z) ∼ z` and `(fwd ∘ inv)(w) ∼ w`. -/
theorem chainHomotopyEquiv_induces_homology_bijection
    {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (e : ChainHomotopyEquiv C D) :
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z → IsCycleSucc D k (e.toMap.f (k + 1) z)) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w → IsCycleSucc C k (e.invMap.f (k + 1) w)) ∧
    (∀ (z1 z2 : Fin (C.dim 0) → F),
      Homologous0 C z1 z2 → Homologous0 D (e.toMap.f 0 z1) (e.toMap.f 0 z2)) ∧
    (∀ (k : Nat) (z1 z2 : Fin (C.dim (k + 1)) → F),
      HomologousSucc C k z1 z2 →
        HomologousSucc D k (e.toMap.f (k + 1) z1) (e.toMap.f (k + 1) z2)) ∧
    (∀ z : Fin (C.dim 0) → F,
      Homologous0 C (e.invMap.f 0 (e.toMap.f 0 z)) z) ∧
    (∀ w : Fin (D.dim 0) → F,
      Homologous0 D (e.toMap.f 0 (e.invMap.f 0 w)) w) ∧
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z →
        HomologousSucc C k (e.invMap.f (k + 1) (e.toMap.f (k + 1) z)) z) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w →
        HomologousSucc D k (e.toMap.f (k + 1) (e.invMap.f (k + 1) w)) w) := by
  refine ⟨fun k _ hz => chainMap_preserves_cycleSucc e.toMap k hz,
          fun k _ hw => chainMap_preserves_cycleSucc e.invMap k hw,
          fun _ _ h => chainMap_respects_homologous0 e.toMap h,
          fun k _ _ h => chainMap_respects_homologousSucc e.toMap k h,
          fun z => ⟨e.left_htpy.s 0 z, e.left_htpy.htpy_zero z⟩,
          fun w => ⟨e.right_htpy.s 0 w, e.right_htpy.htpy_zero w⟩,
          ?_, ?_⟩
  · intro k z hz
    refine ⟨e.left_htpy.s (k + 1) z, fun i => ?_⟩
    have hht := e.left_htpy.htpy_succ k z i
    have hsZero : e.left_htpy.s k (C.d k z) i = 0 :=
      (e.left_htpy.s_congr k hz i).trans (e.left_htpy.s_zero k i)
    dsimp only [ChainMap.comp, ChainMap.id, vecAdd] at hht
    rw [hsZero, add_zero] at hht
    exact hht
  · intro k w hw
    refine ⟨e.right_htpy.s (k + 1) w, fun i => ?_⟩
    have hht := e.right_htpy.htpy_succ k w i
    have hsZero : e.right_htpy.s k (D.d k w) i = 0 :=
      (e.right_htpy.s_congr k hw i).trans (e.right_htpy.s_zero k i)
    dsimp only [ChainMap.comp, ChainMap.id, vecAdd] at hht
    rw [hsZero, add_zero] at hht
    exact hht

/-- **Theorem 4B (Tower-of-Subdivisions Cellular Homology Invariance)**:
    Any finite tower `T : ChainEquivTower C D` of elementary CW subdivisions / chain-homotopy
    equivalences induces a Setoid homology bijection in degree `0` and all positive degrees `k + 1`. -/
theorem chainEquivTower_induces_homology_bijection
    {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (T : ChainEquivTower C D) :
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z → IsCycleSucc D k (T.forwardMap.f (k + 1) z)) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w → IsCycleSucc C k (T.backwardMap.f (k + 1) w)) ∧
    (∀ z : Fin (C.dim 0) → F,
      Homologous0 C (T.backwardMap.f 0 (T.forwardMap.f 0 z)) z) ∧
    (∀ w : Fin (D.dim 0) → F,
      Homologous0 D (T.forwardMap.f 0 (T.backwardMap.f 0 w)) w) ∧
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z →
        HomologousSucc C k (T.backwardMap.f (k + 1) (T.forwardMap.f (k + 1) z)) z) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w →
        HomologousSucc D k (T.forwardMap.f (k + 1) (T.backwardMap.f (k + 1) w)) w) := by
  induction T with
  | refl A =>
    exact ⟨fun _ _ hz => hz,
           fun _ _ hw => hw,
           fun z => homologous0_refl A z,
           fun w => homologous0_refl A w,
           fun k z _ => homologousSucc_refl A k z,
           fun k w _ => homologousSucc_refl A k w⟩
  | step e rest ih =>
    have he := chainHomotopyEquiv_induces_homology_bijection e
    refine ⟨fun k z hz => ih.1 k _ (he.1 k z hz),
            fun k w hw => he.2.1 k _ (ih.2.1 k w hw),
            fun z => ?_,
            fun w => ?_,
            fun k z hz => ?_,
            fun k w hw => ?_⟩
    · have hMid : Homologous0 _ (rest.backwardMap.f 0 (rest.forwardMap.f 0 (e.toMap.f 0 z)))
          (e.toMap.f 0 z) := ih.2.2.1 (e.toMap.f 0 z)
      have hPush := chainMap_respects_homologous0 e.invMap hMid
      exact homologous0_trans _ hPush (he.2.2.2.2.1 z)
    · have hMid : Homologous0 _ (e.toMap.f 0 (e.invMap.f 0 (rest.backwardMap.f 0 w)))
          (rest.backwardMap.f 0 w) := he.2.2.2.2.2.1 (rest.backwardMap.f 0 w)
      have hPush := chainMap_respects_homologous0 rest.forwardMap hMid
      exact homologous0_trans _ hPush (ih.2.2.2.1 w)
    · have hzB : IsCycleSucc _ k (e.toMap.f (k + 1) z) := he.1 k z hz
      have hMid := ih.2.2.2.2.1 k (e.toMap.f (k + 1) z) hzB
      have hPush := chainMap_respects_homologousSucc e.invMap k hMid
      exact homologousSucc_trans _ k hPush (he.2.2.2.2.2.2.1 k z hz)
    · have hwB : IsCycleSucc _ k (rest.backwardMap.f (k + 1) w) := ih.2.1 k w hw
      have hMid := he.2.2.2.2.2.2.2 k (rest.backwardMap.f (k + 1) w) hwB
      have hPush := chainMap_respects_homologousSucc rest.forwardMap k hMid
      exact homologousSucc_trans _ k hPush (ih.2.2.2.2.2 k w hw)

/-! ### Concrete Non-Orientable 2-Dimensional CW Witness: $\mathbb{RP}^2$ vs. Subdivided $\widetilde{\mathbb{RP}}^2$ -/

def rp2Dim : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ + 3 => 0

def rp2SubdivDim : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | _ + 3 => 0

/-- Minimal CW chain complex of the real projective plane $\mathbb{RP}^2$:
    $C_0 = F$ ($v_0$), $C_1 = F$ ($e_0$, $\partial_1(e_0) = 0$), $C_2 = F$ ($f_0$, $\partial_2(f_0) = 2 e_0$). -/
def rp2CwChainComplex (F : Type u) [OrderedField F] : ChainComplex F where
  dim := rp2Dim
  d := fun k =>
    match k with
    | 0 => fun _ _ => 0
    | 1 => fun x _ => 2 * x ⟨0, Nat.succ_pos 0⟩
    | _ + 2 => fun _ _ => 0
  d_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun _ _ => rfl
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => (add_zero (0 : F)).symm
        map_neg := fun _ _ => neg_zero.symm }
    | 1 =>
      { congr := fun h _ => by dsimp only; rw [h ⟨0, Nat.succ_pos 0⟩]
        map_zero := fun _ => mul_zero (2 : F)
        map_add := fun x y _ => mul_add (2 : F) (x ⟨0, Nat.succ_pos 0⟩) (y ⟨0, Nat.succ_pos 0⟩)
        map_neg := fun x _ => mul_neg (2 : F) (x ⟨0, Nat.succ_pos 0⟩) }
    | _ + 2 =>
      { congr := fun _ _ => rfl
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => (add_zero (0 : F)).symm
        map_neg := fun _ _ => neg_zero.symm }
  d_sq_zero := fun k _ _ =>
    match k with
    | 0 => rfl
    | 1 => mul_zero (2 : F)
    | _ + 2 => rfl

/-- Edge-subdivided CW chain complex $\widetilde{\mathbb{RP}}^2$ with 2 vertices $(v_0, v_1)$,
    2 directed 1-cells $(e_a : v_0 \to v_1,\ e_b : v_1 \to v_0)$, and 1 projective 2-cell $f_0$
    attached along $2(e_a + e_b)$. -/
def rp2SubdivChainComplex (F : Type u) [OrderedField F] : ChainComplex F where
  dim := rp2SubdivDim
  d := fun k =>
    match k with
    | 0 => fun b i =>
      let b0 := b ⟨0, Nat.succ_pos 1⟩
      let b1 := b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
      if i.val == 0 then b1 - b0 else b0 - b1
    | 1 => fun c _ => 2 * c ⟨0, Nat.succ_pos 0⟩
    | _ + 2 => fun _ _ => 0
  d_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun h i => by
          dsimp only
          rw [h ⟨0, Nat.succ_pos 1⟩, h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩]
        map_zero := fun i => by
          dsimp only [vecZero]
          cases (i.val == 0) <;> exact sub_zero (0 : F)
        map_add := fun x y i => by
          dsimp only [vecAdd]
          cases (i.val == 0) <;> exact (sub_add_sub_comm _ _ _ _).symm
        map_neg := fun x i => by
          dsimp only [vecNeg]
          cases (i.val == 0)
          · calc (-(x ⟨0, Nat.succ_pos 1⟩)) - (-(x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩))
                = (-(x ⟨0, Nat.succ_pos 1⟩)) + x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ := by
                    rw [sub_eq_add_neg, neg_neg]
              _ = -(x ⟨0, Nat.succ_pos 1⟩ - x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) := by
                    rw [neg_sub, sub_eq_add_neg, add_comm]
          · calc (-(x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) - (-(x ⟨0, Nat.succ_pos 1⟩))
                = (-(x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) + x ⟨0, Nat.succ_pos 1⟩ := by
                    rw [sub_eq_add_neg, neg_neg]
              _ = -(x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - x ⟨0, Nat.succ_pos 1⟩) := by
                    rw [neg_sub, sub_eq_add_neg, add_comm] }
    | 1 =>
      { congr := fun h _ => by dsimp only; rw [h ⟨0, Nat.succ_pos 0⟩]
        map_zero := fun _ => mul_zero (2 : F)
        map_add := fun x y _ => mul_add (2 : F) (x ⟨0, Nat.succ_pos 0⟩) (y ⟨0, Nat.succ_pos 0⟩)
        map_neg := fun x _ => mul_neg (2 : F) (x ⟨0, Nat.succ_pos 0⟩) }
    | _ + 2 =>
      { congr := fun _ _ => rfl
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => (add_zero (0 : F)).symm
        map_neg := fun _ _ => neg_zero.symm }
  d_sq_zero := fun k x i =>
    match k with
    | 0 => by
      dsimp only
      cases (i.val == 0) <;> exact sub_self (2 * x ⟨0, Nat.succ_pos 0⟩)
    | 1 => mul_zero (2 : F)
    | _ + 2 => rfl

/-- Subdivision chain map $\iota : C(\mathbb{RP}^2) \to C(\widetilde{\mathbb{RP}}^2)$. -/
def rp2SubdivMap (F : Type u) [OrderedField F] :
    ChainMap (rp2CwChainComplex F) (rp2SubdivChainComplex F) where
  f := fun k =>
    match k with
    | 0 => fun a i => if i.val == 0 then a ⟨0, Nat.succ_pos 0⟩ else 0
    | 1 => fun b _ => b ⟨0, Nat.succ_pos 0⟩
    | 2 => fun c _ => c ⟨0, Nat.succ_pos 0⟩
    | _ + 3 => fun _ i => nomatch i
  f_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun h i => by dsimp only; rw [h ⟨0, Nat.succ_pos 0⟩]
        map_zero := fun i => by dsimp only [vecZero]; cases (i.val == 0) <;> rfl
        map_add := fun _ _ i => by
          dsimp only [vecAdd]
          cases (i.val == 0)
          · exact (add_zero (0 : F)).symm
          · rfl
        map_neg := fun _ i => by
          dsimp only [vecNeg]
          cases (i.val == 0)
          · exact neg_zero.symm
          · rfl }
    | 1 =>
      { congr := fun h _ => h ⟨0, Nat.succ_pos 0⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl }
    | 2 =>
      { congr := fun h _ => h ⟨0, Nat.succ_pos 0⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl }
    | _ + 3 =>
      { congr := fun _ i => nomatch i
        map_zero := fun i => nomatch i
        map_add := fun _ _ i => nomatch i
        map_neg := fun _ i => nomatch i }
  comm := fun k x i =>
    match k with
    | 0 => by
      dsimp only [rp2CwChainComplex, rp2SubdivChainComplex]
      cases (i.val == 0) <;> exact (sub_self (x ⟨0, Nat.succ_pos 0⟩)).symm
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => nomatch i

/-- Cellular tree-edge collapse chain map $\pi : C(\widetilde{\mathbb{RP}}^2) \to C(\mathbb{RP}^2)$
    collapsing $e_a \mapsto 0$, $e_b \mapsto e_0$, and $v_0, v_1 \mapsto v_0$. -/
def rp2CollapseMap (F : Type u) [OrderedField F] :
    ChainMap (rp2SubdivChainComplex F) (rp2CwChainComplex F) where
  f := fun k =>
    match k with
    | 0 => fun a _ => a ⟨0, Nat.succ_pos 1⟩ + a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
    | 1 => fun b _ => b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
    | 2 => fun c _ => c ⟨0, Nat.succ_pos 0⟩
    | _ + 3 => fun _ i => nomatch i
  f_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun h _ => by
          dsimp only
          rw [h ⟨0, Nat.succ_pos 1⟩, h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩]
        map_zero := fun _ => add_zero (0 : F)
        map_add := fun _ _ _ => add_add_add_comm _ _ _ _
        map_neg := fun _ _ => (neg_add _ _).symm }
    | 1 =>
      { congr := fun h _ => h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl }
    | 2 =>
      { congr := fun h _ => h ⟨0, Nat.succ_pos 0⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl }
    | _ + 3 =>
      { congr := fun _ i => nomatch i
        map_zero := fun i => nomatch i
        map_add := fun _ _ i => nomatch i
        map_neg := fun _ i => nomatch i }
  comm := fun k x i =>
    match k with
    | 0 => by
      dsimp only [rp2CwChainComplex, rp2SubdivChainComplex]
      change (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - x ⟨0, Nat.succ_pos 1⟩) +
             (x ⟨0, Nat.succ_pos 1⟩ - x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) = 0
      rw [sub_add_sub_cancel, sub_self]
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => nomatch i

/-- Chain homotopy witnessing $\pi \circ \iota \simeq \text{id}_{C(\mathbb{RP}^2)}$ (strict equality $s = 0$). -/
def rp2LeftHomotopy (F : Type u) [OrderedField F] :
    ChainHomotopy (ChainMap.comp (rp2CollapseMap F) (rp2SubdivMap F))
      (ChainMap.id (rp2CwChainComplex F)) where
  s := fun _ _ _ => 0
  s_congr := fun _ {_ _} _ _ => rfl
  s_zero := fun _ _ => rfl
  htpy_zero := fun x i => by
    have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
      cases Nat.eq_zero_or_pos i.val with
      | inl h0 => exact h0
      | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
    rw [hi0]
    change (x ⟨0, Nat.succ_pos 0⟩ + 0) - x ⟨0, Nat.succ_pos 0⟩ = 0
    rw [add_zero, sub_self]
  htpy_succ := fun k x i =>
    match k with
    | 0 => by
      have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
        cases Nat.eq_zero_or_pos i.val with
        | inl h0 => exact h0
        | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
      rw [hi0]
      change x ⟨0, Nat.succ_pos 0⟩ - x ⟨0, Nat.succ_pos 0⟩ = 2 * (0 : F) + 0
      rw [sub_self, mul_zero, add_zero]
    | 1 => by
      have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
        cases Nat.eq_zero_or_pos i.val with
        | inl h0 => exact h0
        | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
      rw [hi0]
      change x ⟨0, Nat.succ_pos 0⟩ - x ⟨0, Nat.succ_pos 0⟩ = (0 : F) + 0
      rw [sub_self, add_zero]
    | _ + 2 => nomatch i

private theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, Nat.succ_pos 1⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)
    (i : Fin 2) : P i := by
  rcases lt_or_eq_of_lt_succ i.isLt with hlt | heq
  · rcases lt_or_eq_of_lt_succ hlt with hlt0 | heq0
    · exact False.elim (not_lt_zero hlt0)
    · have hi : i = ⟨0, Nat.succ_pos 1⟩ := fin_eq_of_val_eq heq0
      rw [hi]; exact h0
  · have hi : i = ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ := fin_eq_of_val_eq heq
    rw [hi]; exact h1

/-- Non-zero chain homotopy $s_0(a_0, a_1) = (-a_1, 0)$ witnessing
    $\iota \circ \pi \simeq \text{id}_{C(\widetilde{\mathbb{RP}}^2)}$. -/
def rp2RightHomotopy (F : Type u) [OrderedField F] :
    ChainHomotopy (ChainMap.comp (rp2SubdivMap F) (rp2CollapseMap F))
      (ChainMap.id (rp2SubdivChainComplex F)) where
  s := fun k =>
    match k with
    | 0 => fun a j =>
      if j.val == 0 then -(a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) else 0
    | _ + 1 => fun _ _ => 0
  s_congr := fun k {_ _} h j =>
    match k with
    | 0 => by
      dsimp only
      rw [h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩]
    | _ + 1 => rfl
  s_zero := fun k =>
    match k with
    | 0 => fun j => by
      dsimp only [vecZero]
      cases (j.val == 0)
      · rfl
      · exact neg_zero
    | _ + 1 => fun _ => rfl
  htpy_zero := fun a =>
    fin2_cases
      (by
        change (a ⟨0, Nat.succ_pos 1⟩ + a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) -
                 a ⟨0, Nat.succ_pos 1⟩ =
               (0 : F) - (-(a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩))
        rw [add_comm (a ⟨0, Nat.succ_pos 1⟩), add_sub_cancel, sub_eq_add_neg, zero_add, neg_neg])
      (by
        change (0 : F) - a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ =
               (-(a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) - 0
        rw [sub_eq_add_neg 0, zero_add, sub_zero])
  htpy_succ := fun k x =>
    match k with
    | 0 =>
      fin2_cases
        (by
          change x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - x ⟨0, Nat.succ_pos 1⟩ =
                 2 * (0 : F) + (-(x ⟨0, Nat.succ_pos 1⟩ - x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩))
          rw [mul_zero, zero_add, neg_sub])
        (by
          change x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ -
                   x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ =
                 2 * (0 : F) + 0
          rw [sub_self, mul_zero, add_zero])
    | 1 => fun i => by
      have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
        cases Nat.eq_zero_or_pos i.val with
        | inl h0 => exact h0
        | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
      rw [hi0]
      change x ⟨0, Nat.succ_pos 0⟩ - x ⟨0, Nat.succ_pos 0⟩ = (0 : F) + 0
      rw [sub_self, add_zero]
    | _ + 2 => fun i => nomatch i

/-- Explicit chain-homotopy equivalence $C(\mathbb{RP}^2) \simeq C(\widetilde{\mathbb{RP}}^2)$. -/
def rp2SubdivHomotopyEquiv (F : Type u) [OrderedField F] :
    ChainHomotopyEquiv (rp2CwChainComplex F) (rp2SubdivChainComplex F) where
  toMap      := rp2SubdivMap F
  invMap     := rp2CollapseMap F
  left_htpy  := rp2LeftHomotopy F
  right_htpy := rp2RightHomotopy F

/-- Concrete 1-step subdivision tower $C(\mathbb{RP}^2) \to C(\widetilde{\mathbb{RP}}^2)$
    (see `rp2IntRoundTripTower` below for the genuine 2-step round-trip tower over `Int`). -/
def rp2SubdividedTower (F : Type u) [OrderedField F] :
    ChainEquivTower (rp2CwChainComplex F) (rp2SubdivChainComplex F) :=
  ChainEquivTower.step (rp2SubdivHomotopyEquiv F)
    (ChainEquivTower.refl (rp2SubdivChainComplex F))

/-- Concrete unconditional $\mathbb{RP}^2$ CW homology witness over `FieldLeanRat`:
    1. Every 1-cycle in $C_1(\mathbb{RP}^2; \mathbb{Q})$ is homologous to $0$ ($H_1(\mathbb{RP}^2; \mathbb{Q}) = 0$
       via half-2-cell torsion killer $b = z / 2$),
    2. The only 2-cycle in $C_2(\mathbb{RP}^2; \mathbb{Q})$ is $0$ ($H_2(\mathbb{RP}^2; \mathbb{Q}) = 0$), and
    3. `rp2SubdividedTower FieldLeanRat` induces a verified Setoid homology bijection across all degrees. -/
theorem rp2SubdividedTower_rat_homology_verified :
    (∀ z : Fin ((rp2CwChainComplex FieldLeanRat).dim 1) → FieldLeanRat,
      HomologousSucc (rp2CwChainComplex FieldLeanRat) 0 z vecZero) ∧
    (∀ z : Fin ((rp2CwChainComplex FieldLeanRat).dim 2) → FieldLeanRat,
      IsCycleSucc (rp2CwChainComplex FieldLeanRat) 1 z → VecEq z vecZero) ∧
    (∀ (k : Nat) (w : Fin ((rp2SubdivChainComplex FieldLeanRat).dim (k + 1)) → FieldLeanRat),
      IsCycleSucc (rp2SubdivChainComplex FieldLeanRat) k w →
        HomologousSucc (rp2SubdivChainComplex FieldLeanRat) k
          ((rp2SubdividedTower FieldLeanRat).forwardMap.f (k + 1)
            ((rp2SubdividedTower FieldLeanRat).backwardMap.f (k + 1) w)) w) := by
  have hTower := chainEquivTower_induces_homology_bijection (rp2SubdividedTower FieldLeanRat)
  refine ⟨?_, ?_, hTower.2.2.2.2.2⟩
  · intro z
    refine ⟨fun _ => z ⟨0, Nat.succ_pos 0⟩ / 2, fun i => ?_⟩
    have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
      cases Nat.eq_zero_or_pos i.val with
      | inl h0 => exact h0
      | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
    rw [hi0]
    change z ⟨0, Nat.succ_pos 0⟩ - 0 = 2 * (z ⟨0, Nat.succ_pos 0⟩ / 2)
    rw [sub_zero, mul_div_cancel_left _ two_ne_zero]
  · intro z hz i
    have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
      cases Nat.eq_zero_or_pos i.val with
      | inl h0 => exact h0
      | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
    rw [hi0]
    have h2z : (2 : FieldLeanRat) * z ⟨0, Nat.succ_pos 0⟩ = 0 := hz ⟨0, Nat.succ_pos 0⟩
    have hmul : inv (2 : FieldLeanRat) * ((2 : FieldLeanRat) * z ⟨0, Nat.succ_pos 0⟩) =
        inv (2 : FieldLeanRat) * 0 := by rw [h2z]
    rw [← mul_assoc, inv_mul_cancel two_ne_zero, one_mul, mul_zero] at hmul
    exact hmul

/-! ## Part 3: Inductive Schur-Complement / Kron SPD Solver & General Connected-Graph Hodge Decomposition -/

/-- Extend `y : Fin n → F` by `lastVal` at `lastFin n : Fin (n + 1)`. -/
def extendVec {F : Type u} {n : Nat} (y : Fin n → F) (lastVal : F) (k : Fin (n + 1)) : F :=
  if h : k.val < n then y ⟨k.val, h⟩ else lastVal

theorem extendVec_castSucc {F : Type u} {n : Nat} (y : Fin n → F) (lastVal : F) (i : Fin n) :
    extendVec y lastVal (castSuccFin i) = y i := by
  unfold extendVec
  have hlt : (castSuccFin i).val < n := i.isLt
  rw [dif_pos hlt]
  exact congrArg y (fin_eq_of_val_eq rfl)

theorem extendVec_last {F : Type u} {n : Nat} (y : Fin n → F) (lastVal : F) :
    extendVec y lastVal (lastFin n) = lastVal := by
  unfold extendVec
  exact dif_neg (not_lt_self n)

theorem extendVec_eta {F : Type u} {n : Nat} (x : Fin (n + 1) → F) (k : Fin (n + 1)) :
    extendVec (fun i => x (castSuccFin i)) (x (lastFin n)) k = x k := by
  rcases lt_or_eq_of_lt_succ k.isLt with hlt | heq
  · have hk : k = castSuccFin ⟨k.val, hlt⟩ := fin_eq_of_val_eq rfl
    rw [hk, extendVec_castSucc]
  · have hk : k = lastFin n := fin_eq_of_val_eq heq
    rw [hk, extendVec_last]

/-- Matrix quadratic form $x^\top A x = \sum_{i < n} x_i \sum_{j < n} A_{i,j} x_j$. -/
def quadFormMat {F : Type u} [OrderedField F] (n : Nat)
    (A : Fin n → Fin n → F) (x : Fin n → F) : F :=
  finSum n (fun i => x i * matVecOp A x i)

/-- Symmetric strictly positive-definite $n \times n$ matrix predicate. -/
structure IsSymPosDef {F : Type u} [OrderedField F] (n : Nat)
    (A : Fin n → Fin n → F) : Prop where
  symm     : ∀ i j : Fin n, A i j = A j i
  quad_pos : ∀ x : Fin n → F, (∃ i : Fin n, x i ≠ 0) → (0 : F) < quadFormMat n A x

/-- Schur-complement / Kron reduction of an $(n + 1) \times (n + 1)$ matrix eliminating `lastFin n`. -/
def kronReduceMat {F : Type u} [OrderedField F] (n : Nat)
    (A : Fin (n + 1) → Fin (n + 1) → F) (i j : Fin n) : F :=
  let p := lastFin n
  A (castSuccFin i) (castSuccFin j) -
    (A (castSuccFin i) p * A p (castSuccFin j)) * inv (A p p)

/-- Kron-reduced right-hand side eliminating `lastFin n`. -/
def kronReduceRhs {F : Type u} [OrderedField F] (n : Nat)
    (A : Fin (n + 1) → Fin (n + 1) → F) (b : Fin (n + 1) → F) (i : Fin n) : F :=
  let p := lastFin n
  b (castSuccFin i) - (A (castSuccFin i) p * inv (A p p)) * b p

/-- Inductive Schur-complement / Kron-elimination linear solver for arbitrary `n : Nat`. -/
def kronSolve {F : Type u} [OrderedField F] :
    (n : Nat) → (Fin n → Fin n → F) → (Fin n → F) → (Fin n → F)
  | 0, _, _ => fun i => nomatch i
  | n + 1, A, b =>
    let p := lastFin n
    let y := kronSolve n (kronReduceMat n A) (kronReduceRhs n A b)
    let xp := (b p - finSum n (fun j => A p (castSuccFin j) * y j)) * inv (A p p)
    extendVec y xp

private theorem isSymPosDef_pivot_pos {F : Type u} [OrderedField F] {n : Nat}
    {A : Fin (n + 1) → Fin (n + 1) → F} (hA : IsSymPosDef (n + 1) A) :
    (0 : F) < A (lastFin n) (lastFin n) := by
  let p := lastFin n
  let ep : Fin (n + 1) → F := fun i => if i = p then 1 else 0
  have hep_nz : ∃ i : Fin (n + 1), ep i ≠ 0 :=
    ⟨p, by dsimp only [ep]; rw [if_pos rfl]; exact ne_of_gt OrderedField.zero_lt_one⟩
  have hq := hA.quad_pos ep hep_nz
  have hRow : ∀ i : Fin (n + 1), matVecOp A ep i = A i p := by
    intro i
    unfold matVecOp
    calc finSum (n + 1) (fun j => A i j * (if j = p then (1 : F) else 0))
        = finSum (n + 1) (fun j => if j = p then A i j else 0) :=
            finSum_congr (fun j => by
              by_cases hj : j = p
              · rw [if_pos hj, if_pos hj, mul_one]
              · rw [if_neg hj, if_neg hj, mul_zero])
      _ = A i p := ckh_finSum_ite_right (n + 1) p (fun j => A i j)
  have hQuadEq : quadFormMat (n + 1) A ep = A p p := by
    unfold quadFormMat
    calc finSum (n + 1) (fun i => ep i * matVecOp A ep i)
        = finSum (n + 1) (fun i => if i = p then A i p else 0) :=
            finSum_congr (fun i => by
              rw [hRow i]
              dsimp only [ep]
              by_cases hi : i = p
              · rw [if_pos hi, if_pos hi, one_mul]
              · rw [if_neg hi, if_neg hi, zero_mul])
      _ = A p p := ckh_finSum_ite_right (n + 1) p (fun i => A i p)
  rw [hQuadEq] at hq
  exact hq

theorem kronReduceMat_preserves_symPosDef {F : Type u} [OrderedField F] (n : Nat)
    {A : Fin (n + 1) → Fin (n + 1) → F} (hA : IsSymPosDef (n + 1) A) :
    IsSymPosDef n (kronReduceMat n A) := by
  let p := lastFin n
  have hAppPos : (0 : F) < A p p := isSymPosDef_pivot_pos hA
  have hAppNe : A p p ≠ 0 := ne_of_gt hAppPos
  refine ⟨?_, ?_⟩
  · intro i j
    unfold kronReduceMat
    dsimp only
    rw [hA.symm (castSuccFin i) (castSuccFin j),
        hA.symm (castSuccFin i) p,
        hA.symm p (castSuccFin j),
        mul_comm (A p (castSuccFin i)) (A (castSuccFin j) p)]
  · intro y ⟨i0, hy0⟩
    let s := finSum n (fun j => A p (castSuccFin j) * y j)
    let xp := -(s * inv (A p p))
    let x := extendVec y xp
    have hx_nz : ∃ k : Fin (n + 1), x k ≠ 0 :=
      ⟨castSuccFin i0, by dsimp only [x]; rw [extendVec_castSucc]; exact hy0⟩
    have hAx_p : matVecOp A x p = 0 := by
      unfold matVecOp
      change finSum n (fun j => A p (castSuccFin j) * x (castSuccFin j)) + A p p * x p = 0
      have hSumEq : finSum n (fun j => A p (castSuccFin j) * x (castSuccFin j)) = s :=
        finSum_congr (fun j => by dsimp only [x]; rw [extendVec_castSucc])
      rw [hSumEq]
      dsimp only [x, xp]
      rw [extendVec_last, mul_neg, ← mul_assoc (A p p) s (inv (A p p)),
          mul_comm (A p p) s, mul_assoc s (A p p) (inv (A p p)),
          mul_inv_cancel hAppNe, mul_one, add_neg_cancel]
    have hAx_i : ∀ i : Fin n, matVecOp A x (castSuccFin i) = matVecOp (kronReduceMat n A) y i := by
      intro i
      unfold matVecOp
      change finSum n (fun j => A (castSuccFin i) (castSuccFin j) * x (castSuccFin j)) +
               A (castSuccFin i) p * x p =
             finSum n (fun j => kronReduceMat n A i j * y j)
      have h1 : finSum n (fun j => A (castSuccFin i) (castSuccFin j) * x (castSuccFin j)) =
          finSum n (fun j => A (castSuccFin i) (castSuccFin j) * y j) :=
        finSum_congr (fun j => by dsimp only [x]; rw [extendVec_castSucc])
      have h2 : A (castSuccFin i) p * x p =
          -(finSum n (fun j => ((A (castSuccFin i) p * A p (castSuccFin j)) * inv (A p p)) * y j)) := by
        dsimp only [x, xp]
        rw [extendVec_last, mul_neg]
        apply congrArg Neg.neg
        calc A (castSuccFin i) p * (s * inv (A p p))
            = (A (castSuccFin i) p * inv (A p p)) * s := by
                rw [← mul_assoc, mul_comm (A (castSuccFin i) p) s,
                    mul_assoc s (A (castSuccFin i) p), mul_comm s]
          _ = finSum n (fun j => (A (castSuccFin i) p * inv (A p p)) * (A p (castSuccFin j) * y j)) :=
                mul_finSum n _ _
          _ = finSum n (fun j => ((A (castSuccFin i) p * A p (castSuccFin j)) * inv (A p p)) * y j) :=
                finSum_congr (fun j => by
                  rw [← mul_assoc (A (castSuccFin i) p * inv (A p p)),
                      mul_assoc (A (castSuccFin i) p) (inv (A p p)) (A p (castSuccFin j)),
                      mul_comm (inv (A p p)) (A p (castSuccFin j)),
                      ← mul_assoc (A (castSuccFin i) p)])
      rw [h1, h2, ← sub_eq_add_neg, ← finSum_sub]
      exact finSum_congr (fun j => (sub_mul _ _ (y j)).symm)
    have hQuadEq : quadFormMat (n + 1) A x = quadFormMat n (kronReduceMat n A) y := by
      unfold quadFormMat
      change finSum n (fun i => x (castSuccFin i) * matVecOp A x (castSuccFin i)) +
               x p * matVecOp A x p =
             finSum n (fun i => y i * matVecOp (kronReduceMat n A) y i)
      rw [hAx_p, mul_zero, add_zero]
      exact finSum_congr (fun i => by dsimp only [x]; rw [extendVec_castSucc, hAx_i i])
    have hPos := hA.quad_pos x hx_nz
    rw [hQuadEq] at hPos
    exact hPos

/-- **Inductive Schur/Kron SPD Linear Solver Soundness & Uniqueness**:
    For ANY `n : Nat`, ANY symmetric positive-definite `A`, and ANY `b : Fin n → F`,
    `kronSolve n A b` is the unique vector `x` solving `A x = b`. -/
theorem kronSolve_spec_and_unique {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (A : Fin n → Fin n → F), IsSymPosDef n A → ∀ (b : Fin n → F),
      VecEq (matVecOp A (kronSolve n A b)) b ∧
      ∀ z : Fin n → F, VecEq (matVecOp A z) b → VecEq z (kronSolve n A b)
  | 0, _, _, _ => ⟨(fun i => nomatch i), (fun _ _ i => nomatch i)⟩
  | n + 1, A, hA, b => by
    let p := lastFin n
    have hAppNe : A p p ≠ 0 := ne_of_gt (isSymPosDef_pivot_pos hA)
    have hKronSpd : IsSymPosDef n (kronReduceMat n A) := kronReduceMat_preserves_symPosDef n hA
    have ih := (kronSolve_spec_and_unique n (kronReduceMat n A) hKronSpd (kronReduceRhs n A b)).1
    let y := kronSolve n (kronReduceMat n A) (kronReduceRhs n A b)
    let s := finSum n (fun j => A p (castSuccFin j) * y j)
    let xp := (b p - s) * inv (A p p)
    have hSol : VecEq (matVecOp A (kronSolve (n + 1) A b)) b := by
      intro k
      change matVecOp A (extendVec y xp) k = b k
      rcases lt_or_eq_of_lt_succ k.isLt with hlt | heq
      · let i : Fin n := ⟨k.val, hlt⟩
        have hk : k = castSuccFin i := fin_eq_of_val_eq rfl
        rw [hk]
        unfold matVecOp
        change finSum n (fun j => A (castSuccFin i) (castSuccFin j) * extendVec y xp (castSuccFin j)) +
                 A (castSuccFin i) p * extendVec y xp p = b (castSuccFin i)
        have h1 : finSum n (fun j => A (castSuccFin i) (castSuccFin j) * extendVec y xp (castSuccFin j)) =
            finSum n (fun j => A (castSuccFin i) (castSuccFin j) * y j) :=
          finSum_congr (fun j => by rw [extendVec_castSucc])
        rw [h1, extendVec_last]
        have hXpSplit : A (castSuccFin i) p * xp =
            (A (castSuccFin i) p * inv (A p p)) * b p -
              finSum n (fun j => ((A (castSuccFin i) p * A p (castSuccFin j)) * inv (A p p)) * y j) := by
          dsimp only [xp]
          calc A (castSuccFin i) p * ((b p - s) * inv (A p p))
              = (A (castSuccFin i) p * inv (A p p)) * (b p - s) := by
                  rw [← mul_assoc, mul_comm (A (castSuccFin i) p) (b p - s),
                      mul_assoc (b p - s), mul_comm (b p - s)]
            _ = (A (castSuccFin i) p * inv (A p p)) * b p -
                  (A (castSuccFin i) p * inv (A p p)) * s := mul_sub _ (b p) s
            _ = (A (castSuccFin i) p * inv (A p p)) * b p -
                  finSum n (fun j => ((A (castSuccFin i) p * A p (castSuccFin j)) * inv (A p p)) * y j) := by
                  apply congrArg (fun t => (A (castSuccFin i) p * inv (A p p)) * b p - t)
                  rw [mul_finSum]
                  exact finSum_congr (fun j => by
                    rw [← mul_assoc (A (castSuccFin i) p * inv (A p p)),
                        mul_assoc (A (castSuccFin i) p) (inv (A p p)) (A p (castSuccFin j)),
                        mul_comm (inv (A p p)) (A p (castSuccFin j)),
                        ← mul_assoc (A (castSuccFin i) p)])
        rw [hXpSplit]
        have hRearr : ∀ (u c w : F), u + (c - w) = (u - w) + c := by
          intro u c w
          rw [sub_eq_add_neg c w, ← add_assoc u c (-w), add_comm u c,
              add_assoc c u (-w), ← sub_eq_add_neg u w, add_comm c (u - w)]
        rw [hRearr, ← finSum_sub]
        have hKronRow :
            finSum n (fun j => A (castSuccFin i) (castSuccFin j) * y j -
              ((A (castSuccFin i) p * A p (castSuccFin j)) * inv (A p p)) * y j) =
            matVecOp (kronReduceMat n A) y i :=
          finSum_congr (fun j => (sub_mul _ _ (y j)).symm)
        rw [hKronRow, ih i]
        unfold kronReduceRhs
        exact sub_add_cancel (b (castSuccFin i)) _
      · have hk : k = p := fin_eq_of_val_eq heq
        rw [hk]
        unfold matVecOp
        change finSum n (fun j => A p (castSuccFin j) * extendVec y xp (castSuccFin j)) +
                 A p p * extendVec y xp p = b p
        have h1 : finSum n (fun j => A p (castSuccFin j) * extendVec y xp (castSuccFin j)) = s :=
          finSum_congr (fun j => by rw [extendVec_castSucc])
        rw [h1, extendVec_last]
        dsimp only [xp]
        rw [← mul_assoc (A p p) (b p - s) (inv (A p p)),
            mul_comm (A p p) (b p - s),
            mul_assoc (b p - s) (A p p) (inv (A p p)),
            mul_inv_cancel hAppNe, mul_one, add_comm s (b p - s), sub_add_cancel]
    refine ⟨hSol, fun z hz i => ?_⟩
    let d := vecSub z (kronSolve (n + 1) A b)
    have hAdZero : VecEq (matVecOp A d) vecZero := by
      intro k
      calc matVecOp A d k
          = matVecOp A z k - matVecOp A (kronSolve (n + 1) A b) k :=
              (matVecOp_isLinear A).map_sub z (kronSolve (n + 1) A b) k
        _ = b k - b k := by rw [hz k, hSol k]
        _ = 0 := sub_self (b k)
    have hQuadZero : quadFormMat (n + 1) A d = 0 := by
      unfold quadFormMat
      calc finSum (n + 1) (fun k => d k * matVecOp A d k)
          = finSum (n + 1) (fun _ => (0 : F)) :=
              finSum_congr (fun k => by rw [hAdZero k]; exact mul_zero (d k))
        _ = 0 := finSum_zero (n + 1)
    rcases OrderedField.lt_trichotomy (d i) 0 with hlt | heq | hgt
    · have hPos := hA.quad_pos d ⟨i, ckh_ne_of_lt hlt⟩
      rw [hQuadZero] at hPos
      exact False.elim (OrderedField.lt_irrefl 0 hPos)
    · exact (sub_eq_zero_iff.mp heq)
    · have hPos := hA.quad_pos d ⟨i, ne_of_gt hgt⟩
      rw [hQuadZero] at hPos
      exact False.elim (OrderedField.lt_irrefl 0 hPos)

/-! ### General Connected Finite Multigraph Weighted Hodge & Grounded Laplacian Theory -/

/-- Conductance-weighted edge 1-cochain inner product $\langle u, w \rangle_g = \sum_e g_e u_e w_e$. -/
def weightedEdgeInner {F : Type u} [OrderedField F] {E : Nat}
    (g u w : Fin E → F) : F :=
  finSum E (fun e => g e * (u e * w e))

/-- Conductance-weighted Dirichlet / Ohm 1-cochain energy $\mathcal{E}_g(u) = \sum_e g_e u_e^2$. -/
def weightedEdgeEnergy {F : Type u} [OrderedField F] {E : Nat}
    (g u : Fin E → F) : F :=
  finSum E (fun e => g e * sq (u e))

/-- Resistance-weighted branch-current Joule energy $\mathcal{E}_R(g, j) = \sum_e g_e^{-1} j_e^2$. -/
def resistanceFlowEnergy {F : Type u} [OrderedField F] {E : Nat}
    (g j : Fin E → F) : F :=
  finSum E (fun e => inv (g e) * sq (j e))

theorem weightedEdgeEnergy_nonneg {F : Type u} [OrderedField F] {E : Nat}
    {g : Fin E → F} (hg : ∀ e : Fin E, (0 : F) < g e) (u : Fin E → F) :
    (0 : F) ≤ weightedEdgeEnergy g u :=
  finSum_nonneg E _ (fun e => mul_nonneg (le_of_lt (hg e)) (sq_nonneg (u e)))

theorem resistanceFlowEnergy_nonneg {F : Type u} [OrderedField F] {E : Nat}
    {g : Fin E → F} (hg : ∀ e : Fin E, (0 : F) < g e) (j : Fin E → F) :
    (0 : F) ≤ resistanceFlowEnergy g j :=
  finSum_nonneg E _ (fun e => mul_nonneg (le_of_lt (inv_pos (hg e))) (sq_nonneg (j e)))

/-- Exact $g$-weighted cut/cycle orthogonality and Pythagorean energy splitting on ANY `CircuitGraph V E`. -/
theorem hodge_cut_cycle_weighted_orthog {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (g : Fin E → F)
    (phi : Fin V → F) (c : Fin E → F)
    (hDivZero : ∀ v : Fin V, divergence G (fun e => g e * c e) v = 0) :
    weightedEdgeInner g (coboundary G phi) c = 0 ∧
    weightedEdgeEnergy g (fun e => coboundary G phi e + c e) =
      weightedEdgeEnergy g (coboundary G phi) + weightedEdgeEnergy g c := by
  have hOrth : weightedEdgeInner g (coboundary G phi) c = 0 := by
    calc weightedEdgeInner g (coboundary G phi) c
        = dot (coboundary G phi) (fun e => g e * c e) :=
            finSum_congr (fun e => by
              rw [← mul_assoc (g e) (coboundary G phi e) (c e),
                  mul_comm (g e) (coboundary G phi e),
                  mul_assoc (coboundary G phi e) (g e) (c e)])
      _ = dot phi (divergence G (fun e => g e * c e)) :=
            discrete_green_gauss G phi (fun e => g e * c e)
      _ = 0 := dot_zero_right phi _ hDivZero
  refine ⟨hOrth, ?_⟩
  unfold weightedEdgeEnergy
  calc finSum E (fun e => g e * sq (coboundary G phi e + c e))
      = finSum E (fun e =>
          (g e * sq (coboundary G phi e) + g e * sq (c e)) +
          2 * (g e * (coboundary G phi e * c e))) :=
          finSum_congr (fun e => by
            rw [ckh_sq_add, mul_add, mul_add,
                ckh_mul_left_comm (g e) 2 (coboundary G phi e * c e),
                add_comm (2 * (g e * (coboundary G phi e * c e))) (g e * sq (c e)),
                ← add_assoc])
    _ = finSum E (fun e => g e * sq (coboundary G phi e) + g e * sq (c e)) +
          finSum E (fun e => 2 * (g e * (coboundary G phi e * c e))) := finSum_add E _ _
    _ = (finSum E (fun e => g e * sq (coboundary G phi e)) +
          finSum E (fun e => g e * sq (c e))) +
          2 * weightedEdgeInner g (coboundary G phi) c := by
          rw [finSum_add, ← mul_finSum]; rfl
    _ = finSum E (fun e => g e * sq (coboundary G phi e)) +
          finSum E (fun e => g e * sq (c e)) := by
          rw [hOrth, mul_zero, add_zero]

/-- Undirected edge path from node `v` to reference ground `lastFin n` in `CircuitGraph (n + 1) E`. -/
inductive EdgePathToGround {n E : Nat} (G : CircuitGraph (n + 1) E) :
    Fin (n + 1) → Prop where
  | at_ground : EdgePathToGround G (lastFin n)
  | step_fwd (e : Fin E) (hNext : EdgePathToGround G (G.dst e)) : EdgePathToGround G (G.src e)
  | step_rev (e : Fin E) (hNext : EdgePathToGround G (G.src e)) : EdgePathToGround G (G.dst e)

/-- Connectedness of `G : CircuitGraph (n + 1) E`: every vertex reaches ground `lastFin n`. -/
def IsConnectedToGround {n E : Nat} (G : CircuitGraph (n + 1) E) : Prop :=
  ∀ v : Fin (n + 1), EdgePathToGround G v

private theorem connected_energy_pos_of_grounded_nonzero
    {F : Type u} [OrderedField F] {n E : Nat}
    {G : CircuitGraph (n + 1) E} {g : Fin E → F}
    (hg : ∀ e : Fin E, (0 : F) < g e)
    {phi : Fin (n + 1) → F} (hGround : phi (lastFin n) = 0) :
    ∀ {v : Fin (n + 1)}, EdgePathToGround G v → phi v ≠ 0 →
      (0 : F) < weightedEdgeEnergy g (coboundary G phi) := by
  intro v hPath
  induction hPath with
  | at_ground =>
    intro hne; exact False.elim (hne hGround)
  | step_fwd e _ ih =>
    intro hSrcNe
    rcases OrderedField.lt_trichotomy (phi (G.dst e)) 0 with hlt | heq | hgt
    · exact ih (ckh_ne_of_lt hlt)
    · have hEdgeNe : coboundary G phi e ≠ 0 := by
        unfold coboundary; rw [heq, sub_zero]; exact hSrcNe
      exact finSum_pos_of_pos_at E _
        (fun k => mul_nonneg (le_of_lt (hg k)) (sq_nonneg (coboundary G phi k)))
        e (OrderedField.mul_pos (hg e) (sq_pos_of_ne_zero hEdgeNe))
    · exact ih (ne_of_gt hgt)
  | step_rev e _ ih =>
    intro hDstNe
    rcases OrderedField.lt_trichotomy (phi (G.src e)) 0 with hlt | heq | hgt
    · exact ih (ckh_ne_of_lt hlt)
    · have hEdgeNe : coboundary G phi e ≠ 0 := by
        unfold coboundary; rw [heq]
        intro h0
        have hEqZero : phi (G.dst e) = 0 := (sub_eq_zero_iff.mp h0).symm
        exact hDstNe hEqZero
      exact finSum_pos_of_pos_at E _
        (fun k => mul_nonneg (le_of_lt (hg k)) (sq_nonneg (coboundary G phi k)))
        e (OrderedField.mul_pos (hg e) (sq_pos_of_ne_zero hEdgeNe))
    · exact ih (ne_of_gt hgt)

/-- Grounded unit node-potential basis vector at interior node `i : Fin n`. -/
def groundedBasisPot {F : Type u} [OrderedField F] {n : Nat} (i : Fin n) : Fin (n + 1) → F :=
  extendVec (fun j => if j = i then 1 else 0) 0

/-- $n \times n$ reduced grounded Laplacian $L_{G,g}(i, j) = \langle d^0 \varepsilon_i, d^0 \varepsilon_j \rangle_g$. -/
def groundedLaplacian {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (i j : Fin n) : F :=
  weightedEdgeInner g (coboundary G (groundedBasisPot i)) (coboundary G (groundedBasisPot j))

private theorem extendVec_zero_eq_linComb_basis {F : Type u} [OrderedField F] {n : Nat}
    (y : Fin n → F) (v : Fin (n + 1)) :
    extendVec y 0 v = finSum n (fun i => y i * groundedBasisPot i v) := by
  rcases lt_or_eq_of_lt_succ v.isLt with hlt | heq
  · let k : Fin n := ⟨v.val, hlt⟩
    have hv : v = castSuccFin k := fin_eq_of_val_eq rfl
    rw [hv, extendVec_castSucc]
    symm
    calc finSum n (fun i => y i * groundedBasisPot i (castSuccFin k))
        = finSum n (fun i => if i = k then y i else 0) :=
            finSum_congr (fun i => by
              unfold groundedBasisPot
              rw [extendVec_castSucc]
              by_cases hik : k = i
              · rw [if_pos hik, if_pos hik.symm, mul_one]
              · have hne : i ≠ k := fun h => hik h.symm
                rw [if_neg hik, if_neg hne, mul_zero])
      _ = y k := ckh_finSum_ite_right n k y
  · have hv : v = lastFin n := fin_eq_of_val_eq heq
    rw [hv, extendVec_last]
    symm
    calc finSum n (fun i => y i * groundedBasisPot i (lastFin n))
        = finSum n (fun _ => (0 : F)) :=
            finSum_congr (fun i => by
              unfold groundedBasisPot; rw [extendVec_last, mul_zero])
      _ = 0 := finSum_zero n

private theorem coboundary_extendVec_zero {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (y : Fin n → F) (e : Fin E) :
    coboundary G (extendVec y 0) e =
      finSum n (fun j => y j * coboundary G (groundedBasisPot j) e) := by
  unfold coboundary
  rw [extendVec_zero_eq_linComb_basis y (G.src e),
      extendVec_zero_eq_linComb_basis y (G.dst e),
      ← finSum_sub]
  exact finSum_congr (fun j => (mul_sub (y j) _ _).symm)

private theorem matVecOp_groundedLaplacian_eq_divergence {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (y : Fin n → F) (i : Fin n) :
    matVecOp (groundedLaplacian G g) y i =
      divergence G (fun e => g e * coboundary G (extendVec y 0) e) (castSuccFin i) := by
  calc matVecOp (groundedLaplacian G g) y i
      = finSum n (fun j =>
          finSum E (fun e =>
            g e * (coboundary G (groundedBasisPot i) e *
              (y j * coboundary G (groundedBasisPot j) e)))) := by
          unfold matVecOp groundedLaplacian weightedEdgeInner
          exact finSum_congr (fun j => by
            rw [finSum_mul_right (y j) E]
            exact finSum_congr (fun e => by
              rw [mul_assoc (g e), mul_assoc (coboundary G (groundedBasisPot i) e),
                  mul_comm (coboundary G (groundedBasisPot j) e) (y j)]))
    _ = finSum E (fun e =>
          finSum n (fun j =>
            g e * (coboundary G (groundedBasisPot i) e *
              (y j * coboundary G (groundedBasisPot j) e)))) := finSum_comm n E _
    _ = dot (coboundary G (groundedBasisPot i))
          (fun e => g e * coboundary G (extendVec y 0) e) := by
          unfold dot
          apply finSum_congr; intro e
          rw [← mul_finSum n (g e), ← mul_finSum n (coboundary G (groundedBasisPot i) e),
              ← coboundary_extendVec_zero G y e,
              ← mul_assoc (g e) (coboundary G (groundedBasisPot i) e),
              mul_comm (g e) (coboundary G (groundedBasisPot i) e),
              mul_assoc (coboundary G (groundedBasisPot i) e) (g e)]
    _ = dot (groundedBasisPot i)
          (divergence G (fun e => g e * coboundary G (extendVec y 0) e)) :=
          discrete_green_gauss G (groundedBasisPot i) _
    _ = divergence G (fun e => g e * coboundary G (extendVec y 0) e) (castSuccFin i) := by
          unfold dot groundedBasisPot
          change finSum n (fun k =>
                   extendVec (fun j => if j = i then (1 : F) else 0) 0 (castSuccFin k) *
                     divergence G (fun e => g e * coboundary G (extendVec y 0) e) (castSuccFin k)) +
                 extendVec (fun j => if j = i then (1 : F) else 0) 0 (lastFin n) *
                   divergence G (fun e => g e * coboundary G (extendVec y 0) e) (lastFin n) = _
          rw [extendVec_last, zero_mul, add_zero]
          calc finSum n (fun k =>
                extendVec (fun j => if j = i then (1 : F) else 0) 0 (castSuccFin k) *
                  divergence G (fun e => g e * coboundary G (extendVec y 0) e) (castSuccFin k))
              = finSum n (fun k =>
                  if k = i then
                    divergence G (fun e => g e * coboundary G (extendVec y 0) e) (castSuccFin k)
                  else 0) :=
                  finSum_congr (fun k => by
                    rw [extendVec_castSucc]
                    by_cases hk : k = i
                    · rw [if_pos hk, if_pos hk, one_mul]
                    · rw [if_neg hk, if_neg hk, zero_mul])
            _ = divergence G (fun e => g e * coboundary G (extendVec y 0) e) (castSuccFin i) :=
                  ckh_finSum_ite_right n i _

private theorem quadForm_groundedLaplacian_eq_energy {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (y : Fin n → F) :
    quadFormMat n (groundedLaplacian G g) y =
      weightedEdgeEnergy g (coboundary G (extendVec y 0)) := by
  unfold quadFormMat
  calc finSum n (fun i => y i * matVecOp (groundedLaplacian G g) y i)
      = dot (extendVec y 0)
          (divergence G (fun e => g e * coboundary G (extendVec y 0) e)) := by
          unfold dot
          change finSum n (fun i => y i * matVecOp (groundedLaplacian G g) y i) =
                 finSum n (fun i =>
                   extendVec y 0 (castSuccFin i) *
                     divergence G (fun e => g e * coboundary G (extendVec y 0) e) (castSuccFin i)) +
                 extendVec y 0 (lastFin n) *
                   divergence G (fun e => g e * coboundary G (extendVec y 0) e) (lastFin n)
          rw [extendVec_last, zero_mul, add_zero]
          exact finSum_congr (fun i => by
            rw [extendVec_castSucc, matVecOp_groundedLaplacian_eq_divergence])
    _ = dot (coboundary G (extendVec y 0))
          (fun e => g e * coboundary G (extendVec y 0) e) :=
          (discrete_green_gauss G (extendVec y 0) _).symm
    _ = weightedEdgeEnergy g (coboundary G (extendVec y 0)) :=
          finSum_congr (fun e => by
            unfold sq
            rw [← mul_assoc (coboundary G (extendVec y 0) e) (g e),
                mul_comm (coboundary G (extendVec y 0) e) (g e),
                mul_assoc (g e)])

/-- On ANY connected finite multigraph `G : CircuitGraph (n + 1) E` with `∀ e, 0 < g e`,
    the $n \times n$ reduced grounded Laplacian `groundedLaplacian G g` is symmetric positive-definite. -/
theorem groundedLaplacian_isSymPosDef {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (hConn : IsConnectedToGround G)
    (g : Fin E → F) (hg : ∀ e : Fin E, (0 : F) < g e) :
    IsSymPosDef n (groundedLaplacian G g) where
  symm := fun i j =>
    finSum_congr (fun e => by
      rw [mul_comm (coboundary G (groundedBasisPot i) e)
                   (coboundary G (groundedBasisPot j) e)])
  quad_pos := fun y ⟨i0, hy0⟩ => by
    rw [quadForm_groundedLaplacian_eq_energy]
    have hVal : extendVec y 0 (castSuccFin i0) ≠ 0 := by
      rw [extendVec_castSucc]; exact hy0
    exact connected_energy_pos_of_grounded_nonzero hg (extendVec_last y 0)
      (hConn (castSuccFin i0)) hVal

private theorem divergence_sub {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (j1 j2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => j1 e - j2 e) v = divergence G j1 v - divergence G j2 v := by
  unfold divergence
  rw [← finSum_sub]
  apply finSum_congr; intro e
  have h1 : (if G.src e = v then j1 e - j2 e else 0) =
      (if G.src e = v then j1 e else 0) - (if G.src e = v then j2 e else 0) := by
    by_cases hs : G.src e = v
    · rw [if_pos hs, if_pos hs, if_pos hs]
    · rw [if_neg hs, if_neg hs, if_neg hs, sub_zero]
  have h2 : (if G.dst e = v then j1 e - j2 e else 0) =
      (if G.dst e = v then j1 e else 0) - (if G.dst e = v then j2 e else 0) := by
    by_cases hd : G.dst e = v
    · rw [if_pos hd, if_pos hd, if_pos hd]
    · rw [if_neg hd, if_neg hd, if_neg hd, sub_zero]
  rw [h1, h2]
  -- (a - b) - (c - d) = (a - c) - (b - d)
  let a := if G.src e = v then j1 e else 0
  let b := if G.src e = v then j2 e else 0
  let c := if G.dst e = v then j1 e else 0
  let d := if G.dst e = v then j2 e else 0
  calc (a - b) - (c - d)
      = (a + (-b)) + ((-c) + d) := by
          rw [sub_eq_add_neg (a - b), sub_eq_add_neg a b,
              neg_sub c d, sub_eq_add_neg d c, add_comm d (-c)]
    _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
    _ = (a - c) - (b - d) := by
          rw [← sub_eq_add_neg a c, add_comm (-b) d, ← sub_eq_add_neg d b,
              ← neg_sub b d, ← sub_eq_add_neg (a - c) (b - d)]

private theorem divergence_zero_at_ground_of_interior_zero {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (j : Fin E → F)
    (hInt : ∀ i : Fin n, divergence G j (castSuccFin i) = 0) :
    ∀ v : Fin (n + 1), divergence G j v = 0 := by
  have hTot := finSum_divergence_zero G j
  change finSum n (fun i => divergence G j (castSuccFin i)) +
           divergence G j (lastFin n) = 0 at hTot
  have hInit0 : finSum n (fun i => divergence G j (castSuccFin i)) = 0 :=
    (finSum_congr hInt).trans (finSum_zero n)
  rw [hInit0, zero_add] at hTot
  intro v
  rcases lt_or_eq_of_lt_succ v.isLt with hlt | heq
  · have hv : v = castSuccFin ⟨v.val, hlt⟩ := fin_eq_of_val_eq rfl
    rw [hv]; exact hInt ⟨v.val, hlt⟩
  · have hv : v = lastFin n := fin_eq_of_val_eq heq
    rw [hv]; exact hTot

/-- Constructive grounded Hodge cut-potential solver via `kronSolve` on `groundedLaplacian G g`. -/
def solveHodgePotential {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g ω : Fin E → F) : Fin (n + 1) → F :=
  let rhs : Fin n → F := fun i => divergence G (fun e => g e * ω e) (castSuccFin i)
  extendVec (kronSolve n (groundedLaplacian G g) rhs) 0

/-- **Theorem 4C (General Finite Connected Multigraph Weighted Hodge Decomposition & Uniqueness)**:
    For ANY connected multigraph `G : CircuitGraph (n + 1) E`, positive conductances `∀ e, 0 < g e`,
    and ANY 1-cochain `ω : Fin E → F`:
    Let `phi := solveHodgePotential G g ω` and `c := fun e => ω e - coboundary G phi e`. Then:
    1. Exact 1-cochain decomposition: `∀ e, ω e = coboundary G phi e + c e`,
    2. Grounded gauge: `phi (lastFin n) = 0`,
    3. Harmonic KCL circulation at all `n + 1` nodes: `∀ v, divergence G (fun e => g e * c e) v = 0`,
    4. Weighted Hodge orthogonality: `weightedEdgeInner g (coboundary G phi) c = 0`,
    5. Exact Pythagorean energy conservation:
       `weightedEdgeEnergy g ω = weightedEdgeEnergy g (coboundary G phi) + weightedEdgeEnergy g c`,
    6. **Uniqueness**: Any grounded potential `phi'` and KCL circulation `c'` with `ω = d^0 phi' + c'`
       satisfies `VecEq phi' phi` and `VecEq c' c`. -/
theorem finGraph_hodge_cut_cycle_orthogonal_decomposition
    {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (hConn : IsConnectedToGround G)
    (g : Fin E → F) (hg : ∀ e : Fin E, (0 : F) < g e)
    (ω : Fin E → F) :
    let phi := solveHodgePotential G g ω
    let c : Fin E → F := fun e => ω e - coboundary G phi e
    (∀ e : Fin E, ω e = coboundary G phi e + c e) ∧
    phi (lastFin n) = 0 ∧
    (∀ v : Fin (n + 1), divergence G (fun e => g e * c e) v = 0) ∧
    weightedEdgeInner g (coboundary G phi) c = 0 ∧
    weightedEdgeEnergy g ω =
      weightedEdgeEnergy g (coboundary G phi) + weightedEdgeEnergy g c ∧
    (∀ (phi' : Fin (n + 1) → F) (c' : Fin E → F),
      phi' (lastFin n) = 0 →
      (∀ e : Fin E, ω e = coboundary G phi' e + c' e) →
      (∀ v : Fin (n + 1), divergence G (fun e => g e * c' e) v = 0) →
      VecEq phi' phi ∧ VecEq c' c) := by
  let rhs : Fin n → F := fun i => divergence G (fun e => g e * ω e) (castSuccFin i)
  have hSpd := groundedLaplacian_isSymPosDef G hConn g hg
  obtain ⟨hSol, hUniq⟩ := kronSolve_spec_and_unique n (groundedLaplacian G g) hSpd rhs
  let y := kronSolve n (groundedLaplacian G g) rhs
  let phi := extendVec y 0
  let c : Fin E → F := fun e => ω e - coboundary G phi e
  have hDecomp : ∀ e : Fin E, ω e = coboundary G phi e + c e := fun e => by
    dsimp only [c]; rw [add_comm, sub_add_cancel]
  have hGround : phi (lastFin n) = 0 := extendVec_last y 0
  have hDivC : ∀ v : Fin (n + 1), divergence G (fun e => g e * c e) v = 0 := by
    apply divergence_zero_at_ground_of_interior_zero G
    intro i
    have hPointSub : divergence G (fun e => g e * c e) (castSuccFin i) =
        divergence G (fun e => g e * ω e - g e * coboundary G phi e) (castSuccFin i) := by
      unfold divergence
      exact finSum_congr (fun e => by
        dsimp only [c]
        rw [mul_sub (g e) (ω e) (coboundary G phi e)])
    rw [hPointSub, divergence_sub,
        ← matVecOp_groundedLaplacian_eq_divergence G g y i,
        hSol i]
    exact sub_self (rhs i)
  obtain ⟨hOrth, hPythSum⟩ := hodge_cut_cycle_weighted_orthog G g phi c hDivC
  have hPyth : weightedEdgeEnergy g ω =
      weightedEdgeEnergy g (coboundary G phi) + weightedEdgeEnergy g c := by
    have hEnergyEq : weightedEdgeEnergy g ω =
        weightedEdgeEnergy g (fun e => coboundary G phi e + c e) :=
      finSum_congr (fun e => by dsimp only; rw [← hDecomp e])
    exact hEnergyEq.trans hPythSum
  refine ⟨hDecomp, hGround, hDivC, hOrth, hPyth, ?_⟩
  intro phi' c' hGround' hDecomp' hDivC'
  let y' : Fin n → F := fun i => phi' (castSuccFin i)
  have hPhiEta : ∀ v : Fin (n + 1), phi' v = extendVec y' 0 v := by
    intro v
    have h1 := extendVec_eta phi' v
    rw [hGround'] at h1
    exact h1.symm
  have hCobEq : ∀ e : Fin E, coboundary G phi' e = coboundary G (extendVec y' 0) e :=
    fun e => by unfold coboundary; rw [hPhiEta (G.src e), hPhiEta (G.dst e)]
  have hY'Sol : VecEq (matVecOp (groundedLaplacian G g) y') rhs := by
    intro i
    rw [matVecOp_groundedLaplacian_eq_divergence]
    have hCEq : ∀ e : Fin E, g e * c' e = g e * ω e - g e * coboundary G (extendVec y' 0) e := by
      intro e
      have hc' : c' e = ω e - coboundary G phi' e := by
        rw [hDecomp' e, add_comm, add_sub_cancel]
      rw [hc', hCobEq e, mul_sub]
    have hDivZeroI : divergence G (fun e => g e * ω e - g e * coboundary G (extendVec y' 0) e)
        (castSuccFin i) = 0 := by
      have hCong : divergence G (fun e => g e * ω e - g e * coboundary G (extendVec y' 0) e)
          (castSuccFin i) = divergence G (fun e => g e * c' e) (castSuccFin i) := by
        unfold divergence
        exact finSum_congr (fun e => by dsimp only; rw [hCEq e])
      rw [hCong]; exact hDivC' (castSuccFin i)
    rw [divergence_sub] at hDivZeroI
    exact (sub_eq_zero_iff.mp hDivZeroI).symm
  have hYEq : VecEq y' y := hUniq y' hY'Sol
  have hPhiEq : VecEq phi' (solveHodgePotential G g ω) := by
    intro v
    rw [hPhiEta v]
    dsimp only [solveHodgePotential]
    rcases lt_or_eq_of_lt_succ v.isLt with hlt | heq
    · have hv : v = castSuccFin ⟨v.val, hlt⟩ := fin_eq_of_val_eq rfl
      rw [hv, extendVec_castSucc, extendVec_castSucc]
      exact hYEq ⟨v.val, hlt⟩
    · have hv : v = lastFin n := fin_eq_of_val_eq heq
      rw [hv, extendVec_last, extendVec_last]
  refine ⟨hPhiEq, fun e => ?_⟩
  have hc' : c' e = ω e - coboundary G phi' e := by
    rw [hDecomp' e, add_comm, add_sub_cancel]
  rw [hc']
  change ω e - (phi' (G.src e) - phi' (G.dst e)) =
    ω e - (solveHodgePotential G g ω (G.src e) - solveHodgePotential G g ω (G.dst e))
  rw [hPhiEq (G.src e), hPhiEq (G.dst e)]

/-! ## Part 4: Kirchhoff Spanning-Tree Deletion–Contraction & Universal Thomson–Rayleigh Theorem -/

/-- Extend a boolean edge mask `m : Fin E → Bool` by `b : Bool` at `lastFin E`. -/
def extendMask {E : Nat} (m : Fin E → Bool) (b : Bool) (e : Fin (E + 1)) : Bool :=
  if h : e.val < E then m ⟨e.val, h⟩ else b

theorem extendMask_castSucc {E : Nat} (m : Fin E → Bool) (b : Bool) (i : Fin E) :
    extendMask m b (castSuccFin i) = m i := by
  unfold extendMask
  have hlt : (castSuccFin i).val < E := i.isLt
  rw [dif_pos hlt]
  exact congrArg m (fin_eq_of_val_eq rfl)

theorem extendMask_last {E : Nat} (m : Fin E → Bool) (b : Bool) :
    extendMask m b (lastFin E) = b := by
  unfold extendMask
  exact dif_neg (not_lt_self E)

/-- Exact structural sum over all $2^E$ boolean edge-subset masks `m : Fin E → Bool`. -/
def sumSubsets {F : Type u} [OrderedField F] :
    (E : Nat) → ((Fin E → Bool) → F) → F
  | 0, f => f (fun i => nomatch i)
  | E + 1, f =>
    sumSubsets E (fun m => f (extendMask m false)) +
    sumSubsets E (fun m => f (extendMask m true))

theorem sumSubsets_congr {F : Type u} [OrderedField F] :
    ∀ (E : Nat) {f1 f2 : (Fin E → Bool) → F},
      (∀ m : Fin E → Bool, f1 m = f2 m) →
      sumSubsets E f1 = sumSubsets E f2
  | 0, _, _, h => h (fun i => nomatch i)
  | E + 1, _, _, h => by
    unfold sumSubsets
    rw [sumSubsets_congr E (fun m => h (extendMask m false)),
        sumSubsets_congr E (fun m => h (extendMask m true))]

theorem sumSubsets_mul_left {F : Type u} [OrderedField F] (c : F) :
    ∀ (E : Nat) (f : (Fin E → Bool) → F),
      sumSubsets E (fun m => c * f m) = c * sumSubsets E f
  | 0, _ => rfl
  | E + 1, f => by
    unfold sumSubsets
    rw [sumSubsets_mul_left c E (fun m => f (extendMask m false)),
        sumSubsets_mul_left c E (fun m => f (extendMask m true)),
        ← mul_add]

/-- Monomial edge-conductance product $\prod_{e : m(e) = \text{true}} g(e)$ of a boolean mask. -/
def maskWeightProd {F : Type u} [OrderedField F] :
    (E : Nat) → (Fin E → F) → (Fin E → Bool) → F
  | 0, _, _ => 1
  | E + 1, g, m =>
    maskWeightProd E (fun i => g (castSuccFin i)) (fun i => m (castSuccFin i)) *
      (if m (lastFin E) then g (lastFin E) else 1)

private theorem maskWeightProd_congr_mask {F : Type u} [OrderedField F] :
    ∀ (E : Nat) (g : Fin E → F) {m1 m2 : Fin E → Bool},
      (∀ i : Fin E, m1 i = m2 i) →
      maskWeightProd E g m1 = maskWeightProd E g m2
  | 0, _, _, _, _ => rfl
  | E + 1, g, m1, m2, hm => by
    unfold maskWeightProd
    rw [maskWeightProd_congr_mask E (fun i => g (castSuccFin i))
          (fun i => hm (castSuccFin i)),
        hm (lastFin E)]

/-- Kirchhoff spanning-tree enumerator polynomial $\mathcal{T}(G; g) = \sum_{T} \prod_{e \in T} g_e$. -/
def kirchhoffTreePoly {F : Type u} [OrderedField F] (E : Nat)
    (isTree : (Fin E → Bool) → Bool) (g : Fin E → F) : F :=
  sumSubsets E (fun m => if isTree m then maskWeightProd E g m else 0)

/-- **Theorem 4D (Generic Boolean-Mask Shannon-Expansion Deletion–Contraction)**:
    For ANY boolean predicate `isTree : (Fin (E + 1) → Bool) → Bool` whose restriction at pivot
    edge `eLast := lastFin E` satisfies `hDel` and `hCon`,
    $$\mathcal{T}_{E+1}(\text{isTree}; g) =
      \mathcal{T}_E(\text{isTreeDel}; g_{\text{init}}) +
      g(e_{\text{last}}) \cdot \mathcal{T}_E(\text{isTreeCon}; g_{\text{init}}).$$
    See `kirchhoff_graphTreePoly_deletion_contraction` for the graph-theoretic version on
    `isGraphSpanningTree G` with zero `hDel`/`hCon` oracle hypotheses. -/
theorem kirchhoff_maskPoly_deletion_contraction
    {F : Type u} [OrderedField F] (E : Nat)
    (isTree : (Fin (E + 1) → Bool) → Bool)
    (isTreeDel isTreeCon : (Fin E → Bool) → Bool)
    (hDel : ∀ m : Fin E → Bool, isTree (extendMask m false) = isTreeDel m)
    (hCon : ∀ m : Fin E → Bool, isTree (extendMask m true) = isTreeCon m)
    (g : Fin (E + 1) → F) :
    let gInit : Fin E → F := fun i => g (castSuccFin i)
    kirchhoffTreePoly (E + 1) isTree g =
      kirchhoffTreePoly E isTreeDel gInit +
      g (lastFin E) * kirchhoffTreePoly E isTreeCon gInit := by
  let gInit : Fin E → F := fun i => g (castSuccFin i)
  have hFalse :
      sumSubsets E (fun m =>
        if isTree (extendMask m false) then maskWeightProd (E + 1) g (extendMask m false) else 0) =
      kirchhoffTreePoly E isTreeDel gInit :=
    sumSubsets_congr E (fun m => by
      rw [hDel m]
      have hProd : maskWeightProd (E + 1) g (extendMask m false) = maskWeightProd E gInit m := by
        change maskWeightProd E gInit (fun i => extendMask m false (castSuccFin i)) *
                 (if extendMask m false (lastFin E) then g (lastFin E) else 1) =
               maskWeightProd E gInit m
        rw [extendMask_last, if_neg Bool.false_ne_true, mul_one,
            maskWeightProd_congr_mask E gInit (fun i => extendMask_castSucc m false i)]
      rw [hProd])
  have hTrue :
      sumSubsets E (fun m =>
        if isTree (extendMask m true) then maskWeightProd (E + 1) g (extendMask m true) else 0) =
      g (lastFin E) * kirchhoffTreePoly E isTreeCon gInit := by
    unfold kirchhoffTreePoly
    rw [← sumSubsets_mul_left (g (lastFin E)) E]
    exact sumSubsets_congr E (fun m => by
      rw [hCon m]
      have hProd : maskWeightProd (E + 1) g (extendMask m true) =
          g (lastFin E) * maskWeightProd E gInit m := by
        change maskWeightProd E gInit (fun i => extendMask m true (castSuccFin i)) *
                 (if extendMask m true (lastFin E) then g (lastFin E) else 1) =
               g (lastFin E) * maskWeightProd E gInit m
        rw [extendMask_last, if_pos rfl,
            maskWeightProd_congr_mask E gInit (fun i => extendMask_castSucc m true i),
            mul_comm _ (g (lastFin E))]
      rw [hProd]
      cases isTreeCon m
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_zero]
      · rw [if_pos rfl, if_pos rfl])
  change sumSubsets E (fun m =>
           if isTree (extendMask m false) then maskWeightProd (E + 1) g (extendMask m false) else 0) +
         sumSubsets E (fun m =>
           if isTree (extendMask m true) then maskWeightProd (E + 1) g (extendMask m true) else 0) =
         kirchhoffTreePoly E isTreeDel gInit +
           g (lastFin E) * kirchhoffTreePoly E isTreeCon gInit
  rw [hFalse, hTrue]

/-! ### Universal Effective Resistance, Dirichlet Dual Principle, Thomson's Principle & Rayleigh Monotonicity -/

/-- Grounded node potential $\phi^\star$ for unit current injection at `castSuccFin s` and extraction at `lastFin n`. -/
def effectiveResistancePot {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (s : Fin n) : Fin (n + 1) → F :=
  let unitRhs : Fin n → F := fun i => if i = s then 1 else 0
  extendVec (kronSolve n (groundedLaplacian G g) unitRhs) 0

/-- Optimal Ohm–KCL unit-injection current flow $i^\star_e = g_e (\phi^\star(\text{src } e) - \phi^\star(\text{dst } e))$. -/
def effectiveResistanceFlow {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (s : Fin n) (e : Fin E) : F :=
  g e * coboundary G (effectiveResistancePot G g s) e

/-- Exact two-terminal effective resistance $R_{\text{eff}}(G, g, s) = \phi^\star(\text{castSuccFin } s)$
    between terminal `castSuccFin s` and reference ground `lastFin n`. -/
def effectiveResistance {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (s : Fin n) : F :=
  effectiveResistancePot G g s (castSuccFin s)

/-- Helper: KCL, energy identity, positivity, and Thomson's minimum-energy principle for a fixed `g`. -/
private theorem effectiveResistance_kcl_and_thomson
    {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (hConn : IsConnectedToGround G)
    (g : Fin E → F) (hg : ∀ e : Fin E, (0 : F) < g e)
    (s : Fin n) :
    let R_eff := effectiveResistance G g s
    let phiStar := effectiveResistancePot G g s
    let iStar := effectiveResistanceFlow G g s
    ((∀ i : Fin n, divergence G iStar (castSuccFin i) = (if i = s then 1 else 0)) ∧
     divergence G iStar (lastFin n) = -(1 : F) ∧
     weightedEdgeEnergy g (coboundary G phiStar) = R_eff ∧
     resistanceFlowEnergy g iStar = R_eff ∧
     (0 : F) < R_eff) ∧
    (∀ j : Fin E → F,
      (∀ i : Fin n, divergence G j (castSuccFin i) = (if i = s then 1 else 0)) →
        resistanceFlowEnergy g j = R_eff + resistanceFlowEnergy g (vecSub j iStar) ∧
        R_eff ≤ resistanceFlowEnergy g j ∧
        (resistanceFlowEnergy g j = R_eff ↔ VecEq j iStar)) := by
  let unitRhs : Fin n → F := fun i => if i = s then (1 : F) else 0
  have hSpd := groundedLaplacian_isSymPosDef G hConn g hg
  obtain ⟨hSol, _⟩ := kronSolve_spec_and_unique n (groundedLaplacian G g) hSpd unitRhs
  let yStar := kronSolve n (groundedLaplacian G g) unitRhs
  let phiStar := effectiveResistancePot G g s
  let iStar := effectiveResistanceFlow G g s
  let R_eff := effectiveResistance G g s
  have hDivInt : ∀ i : Fin n, divergence G iStar (castSuccFin i) = unitRhs i := by
    intro i
    change divergence G (fun e => g e * coboundary G (extendVec yStar 0) e) (castSuccFin i) = unitRhs i
    rw [← matVecOp_groundedLaplacian_eq_divergence G g yStar i]
    exact hSol i
  have hDivGround : divergence G iStar (lastFin n) = -(1 : F) := by
    have hTot := finSum_divergence_zero G iStar
    change finSum n (fun i => divergence G iStar (castSuccFin i)) +
             divergence G iStar (lastFin n) = 0 at hTot
    have hSum1 : finSum n (fun i => divergence G iStar (castSuccFin i)) = 1 :=
      (finSum_congr hDivInt).trans (ckh_finSum_ite_right n s (fun _ => (1 : F)))
    rw [hSum1] at hTot
    exact eq_neg_of_add_eq_zero hTot
  have hDotDiv : ∀ η : Fin (n + 1) → F,
      dot η (divergence G iStar) = η (castSuccFin s) - η (lastFin n) := by
    intro η
    unfold dot
    change finSum n (fun i => η (castSuccFin i) * divergence G iStar (castSuccFin i)) +
             η (lastFin n) * divergence G iStar (lastFin n) = _
    have h1 : finSum n (fun i => η (castSuccFin i) * divergence G iStar (castSuccFin i)) =
        η (castSuccFin s) :=
      (finSum_congr (fun i => by
        rw [hDivInt i]
        dsimp only [unitRhs]
        by_cases hi : i = s
        · rw [if_pos hi, if_pos hi, mul_one]
        · rw [if_neg hi, if_neg hi, mul_zero])).trans
          (ckh_finSum_ite_right n s (fun i => η (castSuccFin i)))
    rw [h1, hDivGround, mul_neg, mul_one, ← sub_eq_add_neg]
  have hEnergyEqReff : weightedEdgeEnergy g (coboundary G phiStar) = R_eff := by
    calc weightedEdgeEnergy g (coboundary G phiStar)
        = dot (coboundary G phiStar) iStar :=
            finSum_congr (fun e => by
              dsimp only [iStar, effectiveResistanceFlow]
              unfold sq
              rw [ckh_mul_left_comm (g e) (coboundary G phiStar e) (coboundary G phiStar e)])
      _ = dot phiStar (divergence G iStar) := discrete_green_gauss G phiStar iStar
      _ = phiStar (castSuccFin s) - phiStar (lastFin n) := hDotDiv phiStar
      _ = R_eff := by
            dsimp only [phiStar, effectiveResistancePot, R_eff, effectiveResistance]
            rw [extendVec_last, sub_zero]
  have hResEnergyStar : resistanceFlowEnergy g iStar = R_eff := by
    rw [← hEnergyEqReff]
    unfold resistanceFlowEnergy weightedEdgeEnergy
    apply finSum_congr; intro e
    have hgNe : g e ≠ 0 := ne_of_gt (hg e)
    dsimp only [iStar, effectiveResistanceFlow]
    unfold sq
    calc inv (g e) * ((g e * coboundary G phiStar e) * (g e * coboundary G phiStar e))
        = (inv (g e) * g e) * (g e * (coboundary G phiStar e * coboundary G phiStar e)) := by
            rw [mul_mul_mul_comm (g e) (coboundary G phiStar e) (g e) (coboundary G phiStar e),
                ← mul_assoc (inv (g e)), ← mul_assoc (inv (g e)) (g e) (g e),
                mul_assoc (inv (g e) * g e) (g e)]
      _ = g e * (coboundary G phiStar e * coboundary G phiStar e) := by
            rw [inv_mul_cancel hgNe, one_mul]
  have hReffPos : (0 : F) < R_eff := by
    have hNonneg : (0 : F) ≤ R_eff := by
      rw [← hEnergyEqReff]; exact weightedEdgeEnergy_nonneg hg _
    rcases (le_iff_lt_or_eq 0 R_eff).mp hNonneg with hPos | hZero
    · exact hPos
    · have hEn0 : weightedEdgeEnergy g (coboundary G phiStar) = 0 := hEnergyEqReff.trans hZero.symm
      have hAll0 := ckh_finSum_eq_zero_imp_all_zero E
        (fun e => g e * sq (coboundary G phiStar e))
        (fun e => mul_nonneg (le_of_lt (hg e)) (sq_nonneg _)) hEn0
      have hiStar0 : ∀ e : Fin E, iStar e = 0 := by
        intro e
        have hge0 : g e * sq (coboundary G phiStar e) = 0 := hAll0 e
        have hsq0 : sq (coboundary G phiStar e) = 0 := by
          have hm : inv (g e) * (g e * sq (coboundary G phiStar e)) = inv (g e) * 0 := by rw [hge0]
          rw [← mul_assoc, inv_mul_cancel (ne_of_gt (hg e)), one_mul, mul_zero] at hm
          exact hm
        dsimp only [iStar, effectiveResistanceFlow]
        rw [ckh_eq_zero_of_sq_eq_zero hsq0, mul_zero]
      have hDivS0 : divergence G iStar (castSuccFin s) = 0 := by
        unfold divergence
        calc finSum E (fun e =>
              (if G.src e = castSuccFin s then iStar e else 0) -
              (if G.dst e = castSuccFin s then iStar e else 0))
            = finSum E (fun _ => (0 : F)) :=
                finSum_congr (fun e => by
                  rw [hiStar0 e]
                  by_cases h1 : G.src e = castSuccFin s <;>
                    by_cases h2 : G.dst e = castSuccFin s
                  · rw [if_pos h1, if_pos h2, sub_self]
                  · rw [if_pos h1, if_neg h2, sub_zero]
                  · rw [if_neg h1, if_pos h2, sub_zero]
                  · rw [if_neg h1, if_neg h2, sub_zero])
          _ = 0 := finSum_zero E
      have hDivS1 : divergence G iStar (castSuccFin s) = 1 := by
        rw [hDivInt s]; dsimp only [unitRhs]; rw [if_pos rfl]
      exact False.elim (ne_of_gt OrderedField.zero_lt_one (hDivS1.symm.trans hDivS0))
  refine ⟨⟨hDivInt, hDivGround, hEnergyEqReff, hResEnergyStar, hReffPos⟩, ?_⟩
  intro j hjInt
  let δ := vecSub j iStar
  have hδDiv : ∀ v : Fin (n + 1), divergence G δ v = 0 :=
    divergence_zero_at_ground_of_interior_zero G δ (fun i => by
      change divergence G (fun e => j e - iStar e) (castSuccFin i) = 0
      rw [divergence_sub, hjInt i, hDivInt i]
      exact sub_self _)
  have hCross0 : finSum E (fun e => inv (g e) * (iStar e * δ e)) = 0 := by
    calc finSum E (fun e => inv (g e) * (iStar e * δ e))
        = dot (coboundary G phiStar) δ :=
            finSum_congr (fun e => by
              dsimp only [iStar, effectiveResistanceFlow]
              rw [← mul_assoc (inv (g e)), ← mul_assoc (inv (g e)) (g e),
                  inv_mul_cancel (ne_of_gt (hg e)), one_mul])
      _ = dot phiStar (divergence G δ) := discrete_green_gauss G phiStar δ
      _ = 0 := dot_zero_right phiStar _ hδDiv
  have hGap : resistanceFlowEnergy g j = R_eff + resistanceFlowEnergy g δ := by
    rw [← hResEnergyStar]
    unfold resistanceFlowEnergy
    calc finSum E (fun e => inv (g e) * sq (j e))
        = finSum E (fun e =>
            (inv (g e) * sq (iStar e) + inv (g e) * sq (δ e)) +
            2 * (inv (g e) * (iStar e * δ e))) :=
            finSum_congr (fun e => by
              have hjDecomp : j e = iStar e + δ e := by
                dsimp only [δ, vecSub]; rw [add_comm, sub_add_cancel]
              rw [hjDecomp, ckh_sq_add, mul_add, mul_add,
                  ckh_mul_left_comm (inv (g e)) 2 (iStar e * δ e),
                  add_comm (2 * (inv (g e) * (iStar e * δ e))) (inv (g e) * sq (δ e)),
                  ← add_assoc])
      _ = (finSum E (fun e => inv (g e) * sq (iStar e)) +
            finSum E (fun e => inv (g e) * sq (δ e))) +
            2 * finSum E (fun e => inv (g e) * (iStar e * δ e)) := by
            rw [finSum_add, finSum_add, ← mul_finSum]
      _ = finSum E (fun e => inv (g e) * sq (iStar e)) +
            finSum E (fun e => inv (g e) * sq (δ e)) := by
            rw [hCross0, mul_zero, add_zero]
  have hLe : R_eff ≤ resistanceFlowEnergy g j := by
    rw [hGap]
    have h0 : R_eff + 0 ≤ R_eff + resistanceFlowEnergy g δ :=
      hyst_add_le_add (le_refl R_eff) (resistanceFlowEnergy_nonneg hg δ)
    rw [add_zero] at h0
    exact h0
  refine ⟨hGap, hLe, ?_⟩
  refine Iff.intro (fun hEq => ?_) (fun hVec => ?_)
  · have hδEn0 : resistanceFlowEnergy g δ = 0 := by
      have h1 : R_eff + resistanceFlowEnergy g δ = R_eff + 0 := by
        rw [← hGap, hEq, add_zero]
      exact add_left_cancel h1
    have hAll0 := ckh_finSum_eq_zero_imp_all_zero E
      (fun e => inv (g e) * sq (δ e))
      (fun e => mul_nonneg (le_of_lt (inv_pos (hg e))) (sq_nonneg (δ e))) hδEn0
    intro e
    have hge : inv (g e) * sq (δ e) = 0 := hAll0 e
    have hsq0 : sq (δ e) = 0 := by
      have hm : g e * (inv (g e) * sq (δ e)) = g e * 0 := by rw [hge]
      rw [← mul_assoc, mul_inv_cancel (ne_of_gt (hg e)), one_mul, mul_zero] at hm
      exact hm
    exact sub_eq_zero_iff.mp (ckh_eq_zero_of_sq_eq_zero hsq0)
  · rw [hGap]
    have h0 : resistanceFlowEnergy g δ = 0 := by
      unfold resistanceFlowEnergy
      calc finSum E (fun e => inv (g e) * sq (δ e))
          = finSum E (fun _ => (0 : F)) :=
              finSum_congr (fun e => by
                have hd0 : δ e = 0 := sub_eq_zero_iff.mpr (hVec e)
                rw [hd0, ckh_sq_zero, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, add_zero]

/-- **Theorem 4E (Universal Kirchhoff Effective Resistance, Dirichlet Dual, Thomson & Rayleigh Laws)**:
    For ANY connected multigraph `G : CircuitGraph (n + 1) E`, positive conductances `∀ e, 0 < g e`,
    and terminal `s : Fin n`, let `R_eff := effectiveResistance G g s`, `phiStar := effectiveResistancePot G g s`,
    and `iStar := effectiveResistanceFlow G g s`. Then:
    1. **KCL & Strict Positivity**: `iStar` injects unit current at `castSuccFin s` (`0` at other interior nodes,
       `-1` at `lastFin n`), `weightedEdgeEnergy g (coboundary G phiStar) = R_eff`,
       `resistanceFlowEnergy g iStar = R_eff`, and `(0 : F) < R_eff`;
    2. **Dirichlet Dual Potential Variational Principle**: For ANY potential `ψ : Fin (n + 1) → F` with
       `ψ (castSuccFin s) - ψ (lastFin n) = 1`,
       `weightedEdgeEnergy g (coboundary G ψ) = inv R_eff + weightedEdgeEnergy g (coboundary G (fun v => ψ v - inv R_eff * phiStar v))`
       and `inv R_eff ≤ weightedEdgeEnergy g (coboundary G ψ)`;
    3. **Thomson's Minimum-Energy Principle**: For ANY unit-`s`-to-ground KCL flow `j : Fin E → F`
       (`∀ i : Fin n, divergence G j (castSuccFin i) = if i = s then 1 else 0`),
       `resistanceFlowEnergy g j = R_eff + resistanceFlowEnergy g (vecSub j iStar)`
       and `R_eff ≤ resistanceFlowEnergy g j` (with equality iff `VecEq j iStar`);
    4. **Rayleigh's Monotonicity Law**: For ANY `g' : Fin E → F` with `∀ e, g e ≤ g' e`,
       `effectiveResistance G g' s ≤ effectiveResistance G g s`. -/
theorem kirchhoff_universal_effective_resistance_and_thomson_rayleigh
    {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (hConn : IsConnectedToGround G)
    (g : Fin E → F) (hg : ∀ e : Fin E, (0 : F) < g e)
    (s : Fin n) :
    let R_eff := effectiveResistance G g s
    let phiStar := effectiveResistancePot G g s
    let iStar := effectiveResistanceFlow G g s
    ((∀ i : Fin n, divergence G iStar (castSuccFin i) = (if i = s then 1 else 0)) ∧
     divergence G iStar (lastFin n) = -(1 : F) ∧
     weightedEdgeEnergy g (coboundary G phiStar) = R_eff ∧
     resistanceFlowEnergy g iStar = R_eff ∧
     (0 : F) < R_eff) ∧
    (∀ ψ : Fin (n + 1) → F,
      ψ (castSuccFin s) - ψ (lastFin n) = 1 →
        weightedEdgeEnergy g (coboundary G ψ) =
          inv R_eff +
            weightedEdgeEnergy g (coboundary G (fun v => ψ v - inv R_eff * phiStar v)) ∧
        inv R_eff ≤ weightedEdgeEnergy g (coboundary G ψ)) ∧
    (∀ j : Fin E → F,
      (∀ i : Fin n, divergence G j (castSuccFin i) = (if i = s then 1 else 0)) →
        resistanceFlowEnergy g j = R_eff + resistanceFlowEnergy g (vecSub j iStar) ∧
        R_eff ≤ resistanceFlowEnergy g j ∧
        (resistanceFlowEnergy g j = R_eff ↔ VecEq j iStar)) ∧
    (∀ g' : Fin E → F,
      (∀ e : Fin E, g e ≤ g' e) →
        effectiveResistance G g' s ≤ R_eff) := by
  obtain ⟨⟨hDivInt, hDivGround, hEnergyEqReff, hResEnergyStar, hReffPos⟩, hThomson⟩ :=
    effectiveResistance_kcl_and_thomson G hConn g hg s
  let phiStar := effectiveResistancePot G g s
  let iStar := effectiveResistanceFlow G g s
  let R_eff := effectiveResistance G g s
  have hReffNe : R_eff ≠ 0 := ne_of_gt hReffPos
  refine ⟨⟨hDivInt, hDivGround, hEnergyEqReff, hResEnergyStar, hReffPos⟩, ?_, hThomson, ?_⟩
  · intro ψ hDrop
    let phiHat : Fin (n + 1) → F := fun v => inv R_eff * phiStar v
    let η : Fin (n + 1) → F := fun v => ψ v - phiHat v
    have hCobHat : ∀ e : Fin E, coboundary G phiHat e = inv R_eff * coboundary G phiStar e :=
      fun e => (mul_sub (inv R_eff) (phiStar (G.src e)) (phiStar (G.dst e))).symm
    have hHatEn : weightedEdgeEnergy g (coboundary G phiHat) = inv R_eff := by
      calc weightedEdgeEnergy g (coboundary G phiHat)
          = finSum E (fun e => sq (inv R_eff) * (g e * sq (coboundary G phiStar e))) :=
              finSum_congr (fun e => by
                rw [hCobHat e]
                unfold sq
                rw [mul_mul_mul_comm (inv R_eff) (coboundary G phiStar e)
                      (inv R_eff) (coboundary G phiStar e),
                    ckh_mul_left_comm (g e)])
        _ = sq (inv R_eff) * weightedEdgeEnergy g (coboundary G phiStar) :=
              (mul_finSum E (sq (inv R_eff)) _).symm
        _ = inv R_eff := by
              rw [hEnergyEqReff]
              unfold sq
              rw [mul_assoc (inv R_eff) (inv R_eff) R_eff,
                  inv_mul_cancel hReffNe, mul_one]
    have hDotEta : dot η (divergence G iStar) = 0 := by
      unfold dot
      change finSum n (fun i => η (castSuccFin i) * divergence G iStar (castSuccFin i)) +
               η (lastFin n) * divergence G iStar (lastFin n) = 0
      have h1 : finSum n (fun i => η (castSuccFin i) * divergence G iStar (castSuccFin i)) =
          η (castSuccFin s) :=
        (finSum_congr (fun i => by
          rw [hDivInt i]
          by_cases hi : i = s
          · rw [if_pos hi, if_pos hi, mul_one]
          · rw [if_neg hi, if_neg hi, mul_zero])).trans
            (ckh_finSum_ite_right n s (fun i => η (castSuccFin i)))
      rw [h1, hDivGround, mul_neg, mul_one, ← sub_eq_add_neg]
      dsimp only [η, phiHat]
      have hLast0 : phiStar (lastFin n) = 0 :=
        extendVec_last (kronSolve n (groundedLaplacian G g) (fun i => if i = s then (1 : F) else 0)) 0
      have hS : phiStar (castSuccFin s) = R_eff := rfl
      rw [hLast0, mul_zero, sub_zero, hS, inv_mul_cancel hReffNe]
      calc (ψ (castSuccFin s) - 1) - ψ (lastFin n)
          = (ψ (castSuccFin s) - ψ (lastFin n)) - 1 := by
              rw [sub_eq_add_neg (ψ (castSuccFin s)) 1,
                  sub_eq_add_neg _ (ψ (lastFin n)),
                  add_assoc, add_comm (-(1 : F)) (-(ψ (lastFin n))),
                  ← add_assoc, ← sub_eq_add_neg (ψ (castSuccFin s)),
                  ← sub_eq_add_neg]
        _ = 1 - 1 := by rw [hDrop]
        _ = 0 := sub_self 1
    have hCross0 : weightedEdgeInner g (coboundary G phiHat) (coboundary G η) = 0 := by
      calc weightedEdgeInner g (coboundary G phiHat) (coboundary G η)
          = inv R_eff * dot (coboundary G η) iStar := by
              unfold weightedEdgeInner dot
              rw [mul_finSum E (inv R_eff)]
              exact finSum_congr (fun e => by
                rw [hCobHat e]
                dsimp only [iStar, effectiveResistanceFlow]
                rw [← mul_assoc (g e) (inv R_eff * coboundary G phiStar e),
                    ← mul_assoc (g e) (inv R_eff),
                    mul_comm (g e) (inv R_eff),
                    mul_assoc (inv R_eff), mul_assoc (inv R_eff),
                    mul_comm (g e * coboundary G phiStar e) (coboundary G η e)])
        _ = inv R_eff * dot η (divergence G iStar) := by
              rw [discrete_green_gauss G η iStar]
        _ = 0 := by rw [hDotEta, mul_zero]
    have hDirGap :
        weightedEdgeEnergy g (coboundary G ψ) =
          inv R_eff + weightedEdgeEnergy g (coboundary G η) := by
      rw [← hHatEn]
      unfold weightedEdgeEnergy
      calc finSum E (fun e => g e * sq (coboundary G ψ e))
          = finSum E (fun e =>
              (g e * sq (coboundary G phiHat e) + g e * sq (coboundary G η e)) +
              2 * (g e * (coboundary G phiHat e * coboundary G η e))) :=
              finSum_congr (fun e => by
                have hCobDecomp : coboundary G ψ e = coboundary G phiHat e + coboundary G η e := by
                  unfold coboundary
                  dsimp only [η]
                  calc ψ (G.src e) - ψ (G.dst e)
                      = (phiHat (G.src e) + (ψ (G.src e) - phiHat (G.src e))) -
                        (phiHat (G.dst e) + (ψ (G.dst e) - phiHat (G.dst e))) := by
                          rw [add_comm (phiHat (G.src e)), sub_add_cancel,
                              add_comm (phiHat (G.dst e)), sub_add_cancel]
                    _ = (phiHat (G.src e) - phiHat (G.dst e)) +
                        ((ψ (G.src e) - phiHat (G.src e)) - (ψ (G.dst e) - phiHat (G.dst e))) :=
                          (sub_add_sub_comm _ _ _ _).symm
                rw [hCobDecomp, ckh_sq_add, mul_add, mul_add,
                    ckh_mul_left_comm (g e) 2 (coboundary G phiHat e * coboundary G η e),
                    add_comm (2 * (g e * (coboundary G phiHat e * coboundary G η e)))
                      (g e * sq (coboundary G η e)),
                    ← add_assoc])
        _ = (finSum E (fun e => g e * sq (coboundary G phiHat e)) +
              finSum E (fun e => g e * sq (coboundary G η e))) +
              2 * weightedEdgeInner g (coboundary G phiHat) (coboundary G η) := by
              rw [finSum_add, finSum_add, ← mul_finSum]; rfl
        _ = finSum E (fun e => g e * sq (coboundary G phiHat e)) +
              finSum E (fun e => g e * sq (coboundary G η e)) := by
              rw [hCross0, mul_zero, add_zero]
    have hDirLe : inv R_eff ≤ weightedEdgeEnergy g (coboundary G ψ) := by
      rw [hDirGap]
      have h0 : inv R_eff + 0 ≤ inv R_eff + weightedEdgeEnergy g (coboundary G η) :=
        hyst_add_le_add (le_refl (inv R_eff)) (weightedEdgeEnergy_nonneg hg _)
      rw [add_zero] at h0
      exact h0
    exact ⟨hDirGap, hDirLe⟩
  · intro g' hgLe
    have hg'Pos : ∀ e : Fin E, (0 : F) < g' e := fun e => by
      rcases (le_iff_lt_or_eq (g e) (g' e)).mp (hgLe e) with hlt | heq
      · exact OrderedField.lt_trans (hg e) hlt
      · rw [← heq]; exact hg e
    have hThomsonG' := (effectiveResistance_kcl_and_thomson G hConn g' hg'Pos s).2 iStar hDivInt
    have hFlowMono : resistanceFlowEnergy g' iStar ≤ resistanceFlowEnergy g iStar :=
      ckh_finSum_le E _ _ (fun e => by
        rw [mul_comm (inv (g' e)) (sq (iStar e)), mul_comm (inv (g e)) (sq (iStar e))]
        exact ckh_mul_le_mul_of_nonneg_left (sq_nonneg (iStar e))
          (ckh_inv_le_inv_of_pos (hg e) (hgLe e)))
    rw [hResEnergyStar] at hFlowMono
    exact hyst_le_trans hThomsonG'.2.1 hFlowMono

/-! ## Part 5: Concrete 5-Edge Wheatstone Bridge Witness (Hodge, SPD Laplacian & 8-Tree Kirchhoff) -/

/-- Concrete 4-node, 5-edge Wheatstone bridge multigraph (`V = 4`, `E = 5`):
    - $e_0 = (0 \to 1)$, $e_1 = (0 \to 2)$, $e_2 = (1 \to 3)$, $e_3 = (2 \to 3)$,
    - $e_4 = (1 \to 2)$ (bridge crossbar at `lastFin 4`). -/
def wheatstoneGraph : CircuitGraph 4 5 where
  src := fun e =>
    if e.val == 0 then ⟨0, by decide⟩
    else if e.val == 1 then ⟨0, by decide⟩
    else if e.val == 2 then ⟨1, by decide⟩
    else if e.val == 3 then ⟨2, by decide⟩
    else ⟨1, by decide⟩
  dst := fun e =>
    if e.val == 0 then ⟨1, by decide⟩
    else if e.val == 1 then ⟨2, by decide⟩
    else if e.val == 2 then ⟨3, by decide⟩
    else if e.val == 3 then ⟨3, by decide⟩
    else ⟨2, by decide⟩

theorem wheatstoneGraph_connected : IsConnectedToGround wheatstoneGraph := by
  intro v
  have h3 : EdgePathToGround wheatstoneGraph ⟨3, by decide⟩ := EdgePathToGround.at_ground
  have h1 : EdgePathToGround wheatstoneGraph ⟨1, by decide⟩ :=
    EdgePathToGround.step_fwd (G := wheatstoneGraph) ⟨2, by decide⟩ h3
  have h2 : EdgePathToGround wheatstoneGraph ⟨2, by decide⟩ :=
    EdgePathToGround.step_fwd (G := wheatstoneGraph) ⟨3, by decide⟩ h3
  have h0 : EdgePathToGround wheatstoneGraph ⟨0, by decide⟩ :=
    EdgePathToGround.step_fwd (G := wheatstoneGraph) ⟨0, by decide⟩ h1
  rcases lt_or_eq_of_lt_succ v.isLt with hlt3 | heq3
  · rcases lt_or_eq_of_lt_succ hlt3 with hlt2 | heq2
    · rcases lt_or_eq_of_lt_succ hlt2 with hlt1 | heq1
      · rcases lt_or_eq_of_lt_succ hlt1 with hlt0 | heq0
        · exact False.elim (not_lt_zero hlt0)
        · have hv : v = ⟨0, by decide⟩ := fin_eq_of_val_eq heq0
          rw [hv]; exact h0
      · have hv : v = ⟨1, by decide⟩ := fin_eq_of_val_eq heq1
        rw [hv]; exact h1
    · have hv : v = ⟨2, by decide⟩ := fin_eq_of_val_eq heq2
      rw [hv]; exact h2
  · have hv : v = ⟨3, by decide⟩ := fin_eq_of_val_eq heq3
    rw [hv]; exact h3

def wheatstoneUnitCond : Fin 5 → FieldLeanRat :=
  fun _ => 1

theorem wheatstoneUnitCond_pos : ∀ e : Fin 5, (0 : FieldLeanRat) < wheatstoneUnitCond e :=
  fun _ => OrderedField.zero_lt_one

/-- Concrete `IsSymPosDef` witness on the $3 \times 3$ Wheatstone grounded Laplacian over `FieldLeanRat`. -/
theorem wheatstoneLaplacian_isSymPosDef :
    IsSymPosDef 3 (groundedLaplacian wheatstoneGraph wheatstoneUnitCond) :=
  groundedLaplacian_isSymPosDef wheatstoneGraph wheatstoneGraph_connected
    wheatstoneUnitCond wheatstoneUnitCond_pos

/-- Concrete `IsLinearVecOp` witness on the $3 \times 3$ Wheatstone grounded Laplacian over `FieldLeanRat`. -/
theorem demoWheatstoneMatVecOp_isLinear :
    IsLinearVecOp (matVecOp (groundedLaplacian wheatstoneGraph wheatstoneUnitCond)) :=
  matVecOp_isLinear (groundedLaplacian wheatstoneGraph wheatstoneUnitCond)

/-- Spanning trees of $G \setminus e_4$ (the 4-cycle $\{e_0, e_1, e_2, e_3\}$: any 3 of the 4 edges). -/
def wheatstoneIsTreeDel (m : Fin 4 → Bool) : Bool :=
  let c0 := if m ⟨0, by decide⟩ then 1 else 0
  let c1 := if m ⟨1, by decide⟩ then 1 else 0
  let c2 := if m ⟨2, by decide⟩ then 1 else 0
  let c3 := if m ⟨3, by decide⟩ then 1 else 0
  (c0 + c1 + c2 + c3) == 3

/-- Spanning trees of $G / e_4$ (1 edge from $\{e_0, e_1\}$ and 1 edge from $\{e_2, e_3\}$). -/
def wheatstoneIsTreeCon (m : Fin 4 → Bool) : Bool :=
  (m ⟨0, by decide⟩ != m ⟨1, by decide⟩) &&
  (m ⟨2, by decide⟩ != m ⟨3, by decide⟩)

/-- Full 5-edge Wheatstone bridge spanning-tree indicator predicate. -/
def wheatstoneIsTree (m : Fin 5 → Bool) : Bool :=
  let mInit : Fin 4 → Bool := fun i => m (castSuccFin i)
  if m (lastFin 4) then wheatstoneIsTreeCon mInit else wheatstoneIsTreeDel mInit

/-- Concrete Wheatstone bridge boolean-mask deletion–contraction & positivity witness:
    1. Deletion–contraction splits the 8 masks into $4 + 1 \cdot 4 = 8$, and
    2. `effectiveResistance wheatstoneGraph wheatstoneUnitCond ⟨0, _⟩ > 0`.
    See `wheatstone_matrix_tree_exact_reff_and_rayleigh` for graph-verified spanning trees,
    exact `detMat = 8`, `R_eff = 1`, and Rayleigh monotonicity. -/
theorem wheatstone_kirchhoff_eight_trees_and_reff_pos :
    kirchhoffTreePoly 4 wheatstoneIsTreeDel (fun _ => (1 : FieldLeanRat)) =
      FieldLeanRat.mkRat 4 1 (Nat.succ_pos 0) ∧
    kirchhoffTreePoly 4 wheatstoneIsTreeCon (fun _ => (1 : FieldLeanRat)) =
      FieldLeanRat.mkRat 4 1 (Nat.succ_pos 0) ∧
    kirchhoffTreePoly 5 wheatstoneIsTree wheatstoneUnitCond =
      FieldLeanRat.mkRat 8 1 (Nat.succ_pos 0) ∧
    (0 : FieldLeanRat) <
      effectiveResistance wheatstoneGraph wheatstoneUnitCond ⟨0, Nat.succ_pos 2⟩ := by
  have hDC := kirchhoff_maskPoly_deletion_contraction 4
    wheatstoneIsTree wheatstoneIsTreeDel wheatstoneIsTreeCon
    (fun m => by
      unfold wheatstoneIsTree
      rw [extendMask_last, if_neg Bool.false_ne_true]
      rfl)
    (fun m => by
      unfold wheatstoneIsTree
      rw [extendMask_last, if_pos rfl]
      rfl)
    wheatstoneUnitCond
  have hDel4 : kirchhoffTreePoly 4 wheatstoneIsTreeDel (fun _ => (1 : FieldLeanRat)) =
      FieldLeanRat.mkRat 4 1 (Nat.succ_pos 0) := rfl
  have hCon4 : kirchhoffTreePoly 4 wheatstoneIsTreeCon (fun _ => (1 : FieldLeanRat)) =
      FieldLeanRat.mkRat 4 1 (Nat.succ_pos 0) := rfl
  have hTot8 : kirchhoffTreePoly 5 wheatstoneIsTree wheatstoneUnitCond =
      FieldLeanRat.mkRat 8 1 (Nat.succ_pos 0) := by
    dsimp only [wheatstoneUnitCond] at hDC
    rw [hDC, hDel4, hCon4]; rfl
  have hReff := (kirchhoff_universal_effective_resistance_and_thomson_rayleigh
    wheatstoneGraph wheatstoneGraph_connected
    wheatstoneUnitCond wheatstoneUnitCond_pos ⟨0, Nat.succ_pos 2⟩).1.2.2.2.2
  exact ⟨hDel4, hCon4, hTot8, hReff⟩

/-! ## Part 6: Full `F`-Linear / `R`-Linear CW Chain Homotopy, Bidirectional Setoid Congruence & 2-Step `Int` $\mathbb{RP}^2$ Torsion Tower (`H4`, `H5`, `H6`, `H8`) -/

/-- Scalar multiplication on `Fin n → F`. -/
def vecSmul {F : Type u} [OrderedField F] {n : Nat} (c : F) (x : Fin n → F) : Fin n → F :=
  fun i => c * x i

/-- Full `F`-linear operator law between finite-dimensional chain spaces (`0 funext`),
    extending `IsLinearVecOp` with scalar homogeneity `map_smul`. -/
structure IsFLinearVecOp {F : Type u} [OrderedField F] {m n : Nat}
    (T : (Fin m → F) → (Fin n → F)) extends IsLinearVecOp T : Prop where
  map_smul : ∀ (c : F) (x : Fin m → F), VecEq (T (vecSmul c x)) (vecSmul c (T x))

/-- Concrete witness that every matrix operator `matVecOp A` is `F`-linear. -/
theorem matVecOp_isFLinear {F : Type u} [OrderedField F] {m n : Nat}
    (A : Fin n → Fin m → F) : IsFLinearVecOp (matVecOp A) where
  toIsLinearVecOp := matVecOp_isLinear A
  map_smul := fun c x i => by
    unfold matVecOp vecSmul
    calc finSum m (fun j => A i j * (c * x j))
        = finSum m (fun j => c * (A i j * x j)) :=
            finSum_congr (fun j => ckh_mul_left_comm (A i j) c (x j))
      _ = c * finSum m (fun j => A i j * x j) := (mul_finSum m c _).symm

/-- **Strengthened Theorem 4A (Full Bidirectional Setoid Homology Bijection, `H5`)**:
    Includes cycle preservation, `Homologous0` & `HomologousSucc` Setoid congruence in
    BOTH directions (`e.toMap` AND `e.invMap`), and round-trip homology inverse laws. -/
theorem chainHomotopyEquiv_induces_full_homology_bijection
    {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (e : ChainHomotopyEquiv C D) :
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z → IsCycleSucc D k (e.toMap.f (k + 1) z)) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w → IsCycleSucc C k (e.invMap.f (k + 1) w)) ∧
    (∀ (z1 z2 : Fin (C.dim 0) → F),
      Homologous0 C z1 z2 → Homologous0 D (e.toMap.f 0 z1) (e.toMap.f 0 z2)) ∧
    (∀ (w1 w2 : Fin (D.dim 0) → F),
      Homologous0 D w1 w2 → Homologous0 C (e.invMap.f 0 w1) (e.invMap.f 0 w2)) ∧
    (∀ (k : Nat) (z1 z2 : Fin (C.dim (k + 1)) → F),
      HomologousSucc C k z1 z2 →
        HomologousSucc D k (e.toMap.f (k + 1) z1) (e.toMap.f (k + 1) z2)) ∧
    (∀ (k : Nat) (w1 w2 : Fin (D.dim (k + 1)) → F),
      HomologousSucc D k w1 w2 →
        HomologousSucc C k (e.invMap.f (k + 1) w1) (e.invMap.f (k + 1) w2)) ∧
    (∀ z : Fin (C.dim 0) → F,
      Homologous0 C (e.invMap.f 0 (e.toMap.f 0 z)) z) ∧
    (∀ w : Fin (D.dim 0) → F,
      Homologous0 D (e.toMap.f 0 (e.invMap.f 0 w)) w) ∧
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z →
        HomologousSucc C k (e.invMap.f (k + 1) (e.toMap.f (k + 1) z)) z) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w →
        HomologousSucc D k (e.toMap.f (k + 1) (e.invMap.f (k + 1) w)) w) := by
  have hb := chainHomotopyEquiv_induces_homology_bijection e
  exact ⟨hb.1, hb.2.1, hb.2.2.1,
         fun _ _ h => chainMap_respects_homologous0 e.invMap h,
         hb.2.2.2.1,
         fun k _ _ h => chainMap_respects_homologousSucc e.invMap k h,
         hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩

/-- **Strengthened Theorem 4B (Full Bidirectional Tower Homology Bijection, `H5`)**:
    Includes cycle preservation, `Homologous0` & `HomologousSucc` Setoid congruence for
    BOTH `T.forwardMap` AND `T.backwardMap`, and round-trip homology inverse laws. -/
theorem chainEquivTower_induces_full_homology_bijection
    {F : Type u} [OrderedField F] {C D : ChainComplex F}
    (T : ChainEquivTower C D) :
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z → IsCycleSucc D k (T.forwardMap.f (k + 1) z)) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w → IsCycleSucc C k (T.backwardMap.f (k + 1) w)) ∧
    (∀ (z1 z2 : Fin (C.dim 0) → F),
      Homologous0 C z1 z2 → Homologous0 D (T.forwardMap.f 0 z1) (T.forwardMap.f 0 z2)) ∧
    (∀ (w1 w2 : Fin (D.dim 0) → F),
      Homologous0 D w1 w2 → Homologous0 C (T.backwardMap.f 0 w1) (T.backwardMap.f 0 w2)) ∧
    (∀ (k : Nat) (z1 z2 : Fin (C.dim (k + 1)) → F),
      HomologousSucc C k z1 z2 →
        HomologousSucc D k (T.forwardMap.f (k + 1) z1) (T.forwardMap.f (k + 1) z2)) ∧
    (∀ (k : Nat) (w1 w2 : Fin (D.dim (k + 1)) → F),
      HomologousSucc D k w1 w2 →
        HomologousSucc C k (T.backwardMap.f (k + 1) w1) (T.backwardMap.f (k + 1) w2)) ∧
    (∀ z : Fin (C.dim 0) → F,
      Homologous0 C (T.backwardMap.f 0 (T.forwardMap.f 0 z)) z) ∧
    (∀ w : Fin (D.dim 0) → F,
      Homologous0 D (T.forwardMap.f 0 (T.backwardMap.f 0 w)) w) ∧
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → F),
      IsCycleSucc C k z →
        HomologousSucc C k (T.backwardMap.f (k + 1) (T.forwardMap.f (k + 1) z)) z) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → F),
      IsCycleSucc D k w →
        HomologousSucc D k (T.forwardMap.f (k + 1) (T.backwardMap.f (k + 1) w)) w) := by
  have hb := chainEquivTower_induces_homology_bijection T
  exact ⟨hb.1, hb.2.1,
         fun _ _ h => chainMap_respects_homologous0 T.forwardMap h,
         fun _ _ h => chainMap_respects_homologous0 T.backwardMap h,
         fun k _ _ h => chainMap_respects_homologousSucc T.forwardMap k h,
         fun k _ _ h => chainMap_respects_homologousSucc T.backwardMap k h,
         hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩

/-! ### Ring-Polymorphic CW Chain Complexes over `m177_CommRingCore R` (`H4`, `H6`) -/

def ringVecZero {R : Type u} (CR : m177_CommRingCore R) {n : Nat} : Fin n → R :=
  fun _ => CR.zero

def ringVecAdd {R : Type u} (CR : m177_CommRingCore R) {n : Nat}
    (x y : Fin n → R) : Fin n → R :=
  fun i => CR.add (x i) (y i)

def ringVecNeg {R : Type u} (CR : m177_CommRingCore R) {n : Nat}
    (x : Fin n → R) : Fin n → R :=
  fun i => CR.neg (x i)

def ringVecSub {R : Type u} (CR : m177_CommRingCore R) {n : Nat}
    (x y : Fin n → R) : Fin n → R :=
  fun i => CR.sub (x i) (y i)

def ringVecSmul {R : Type u} (CR : m177_CommRingCore R) {n : Nat}
    (c : R) (x : Fin n → R) : Fin n → R :=
  fun i => CR.mul c (x i)

/-- Full `R`-linear operator law over any commutative ring `CR : m177_CommRingCore R` (`0 funext`). -/
structure IsRLinearVecOp {R : Type u} (CR : m177_CommRingCore R) {m n : Nat}
    (T : (Fin m → R) → (Fin n → R)) : Prop where
  congr    : ∀ {x y : Fin m → R}, VecEq x y → VecEq (T x) (T y)
  map_zero : VecEq (T (ringVecZero CR)) (ringVecZero CR)
  map_add  : ∀ x y : Fin m → R, VecEq (T (ringVecAdd CR x y)) (ringVecAdd CR (T x) (T y))
  map_neg  : ∀ x : Fin m → R, VecEq (T (ringVecNeg CR x)) (ringVecNeg CR (T x))
  map_smul : ∀ (c : R) (x : Fin m → R), VecEq (T (ringVecSmul CR c x)) (ringVecSmul CR c (T x))

theorem IsRLinearVecOp.map_sub {R : Type u} {CR : m177_CommRingCore R} {m n : Nat}
    {T : (Fin m → R) → (Fin n → R)} (hT : IsRLinearVecOp CR T)
    (x y : Fin m → R) : VecEq (T (ringVecSub CR x y)) (ringVecSub CR (T x) (T y)) := by
  intro i
  have hDecomp : VecEq (ringVecSub CR x y) (ringVecAdd CR x (ringVecNeg CR y)) :=
    fun j => CR.sub_def (x j) (y j)
  calc T (ringVecSub CR x y) i
      = T (ringVecAdd CR x (ringVecNeg CR y)) i := hT.congr hDecomp i
    _ = CR.add (T x i) (T (ringVecNeg CR y) i) := hT.map_add x (ringVecNeg CR y) i
    _ = CR.add (T x i) (CR.neg (T y i)) := by rw [hT.map_neg y i]; rfl
    _ = CR.sub (T x i) (T y i) := (CR.sub_def (T x i) (T y i)).symm

/-- All-degree $\mathbb{N}$-graded CW chain complex over ANY commutative ring `CR : m177_CommRingCore R`. -/
structure RingChainComplex {R : Type u} (CR : m177_CommRingCore R) where
  dim       : Nat → Nat
  d         : (k : Nat) → (Fin (dim (k + 1)) → R) → (Fin (dim k) → R)
  d_linear  : ∀ k : Nat, IsRLinearVecOp CR (d k)
  d_sq_zero : ∀ (k : Nat) (x : Fin (dim (k + 2)) → R) (i : Fin (dim k)),
                d k (d (k + 1) x) i = CR.zero

structure RingChainMap {R : Type u} (CR : m177_CommRingCore R)
    (C D : RingChainComplex CR) where
  f        : (k : Nat) → (Fin (C.dim k) → R) → (Fin (D.dim k) → R)
  f_linear : ∀ k : Nat, IsRLinearVecOp CR (f k)
  comm     : ∀ (k : Nat) (x : Fin (C.dim (k + 1)) → R),
               VecEq (f k (C.d k x)) (D.d k (f (k + 1) x))

def RingChainMap.id {R : Type u} (CR : m177_CommRingCore R)
    (C : RingChainComplex CR) : RingChainMap CR C C where
  f := fun _ x => x
  f_linear := fun _ =>
    { congr := fun h => h
      map_zero := fun _ => rfl
      map_add := fun _ _ _ => rfl
      map_neg := fun _ _ => rfl
      map_smul := fun _ _ _ => rfl }
  comm := fun _ _ _ => rfl

def RingChainMap.comp {R : Type u} (CR : m177_CommRingCore R)
    {A B E : RingChainComplex CR}
    (g : RingChainMap CR B E) (f : RingChainMap CR A B) : RingChainMap CR A E where
  f := fun k x => g.f k (f.f k x)
  f_linear := fun k =>
    { congr := fun h => (g.f_linear k).congr ((f.f_linear k).congr h)
      map_zero := ((g.f_linear k).congr (f.f_linear k).map_zero).trans (g.f_linear k).map_zero
      map_add := fun x y =>
        ((g.f_linear k).congr ((f.f_linear k).map_add x y)).trans
          ((g.f_linear k).map_add (f.f k x) (f.f k y))
      map_neg := fun x =>
        ((g.f_linear k).congr ((f.f_linear k).map_neg x)).trans
          ((g.f_linear k).map_neg (f.f k x))
      map_smul := fun c x =>
        ((g.f_linear k).congr ((f.f_linear k).map_smul c x)).trans
          ((g.f_linear k).map_smul c (f.f k x)) }
  comm := fun k x =>
    ((g.f_linear k).congr (f.comm k x)).trans (g.comm k (f.f (k + 1) x))

structure RingChainHomotopy {R : Type u} (CR : m177_CommRingCore R)
    {C D : RingChainComplex CR} (f g : RingChainMap CR C D) where
  s         : (k : Nat) → (Fin (C.dim k) → R) → (Fin (D.dim (k + 1)) → R)
  s_congr   : ∀ (k : Nat) {x y : Fin (C.dim k) → R}, VecEq x y → VecEq (s k x) (s k y)
  s_zero    : ∀ (k : Nat), VecEq (s k (ringVecZero CR)) (ringVecZero CR)
  htpy_zero : ∀ (x : Fin (C.dim 0) → R),
                VecEq (ringVecSub CR (f.f 0 x) (g.f 0 x)) (D.d 0 (s 0 x))
  htpy_succ : ∀ (k : Nat) (x : Fin (C.dim (k + 1)) → R),
                VecEq (ringVecSub CR (f.f (k + 1) x) (g.f (k + 1) x))
                  (ringVecAdd CR (D.d (k + 1) (s (k + 1) x)) (s k (C.d k x)))

structure RingChainHomotopyEquiv {R : Type u} (CR : m177_CommRingCore R)
    (C D : RingChainComplex CR) where
  toMap      : RingChainMap CR C D
  invMap     : RingChainMap CR D C
  left_htpy  : RingChainHomotopy CR (RingChainMap.comp CR invMap toMap) (RingChainMap.id CR C)
  right_htpy : RingChainHomotopy CR (RingChainMap.comp CR toMap invMap) (RingChainMap.id CR D)

def RingChainHomotopyEquiv.symm {R : Type u} {CR : m177_CommRingCore R}
    {C D : RingChainComplex CR} (e : RingChainHomotopyEquiv CR C D) :
    RingChainHomotopyEquiv CR D C where
  toMap      := e.invMap
  invMap     := e.toMap
  left_htpy  := e.right_htpy
  right_htpy := e.left_htpy

inductive RingChainEquivTower {R : Type u} (CR : m177_CommRingCore R) :
    RingChainComplex CR → RingChainComplex CR → Type u where
  | refl (C : RingChainComplex CR) : RingChainEquivTower CR C C
  | step {A B E : RingChainComplex CR} (e : RingChainHomotopyEquiv CR A B)
      (rest : RingChainEquivTower CR B E) : RingChainEquivTower CR A E

def RingChainEquivTower.forwardMap {R : Type u} {CR : m177_CommRingCore R}
    {C D : RingChainComplex CR} : RingChainEquivTower CR C D → RingChainMap CR C D
  | .refl C => RingChainMap.id CR C
  | .step e rest => RingChainMap.comp CR rest.forwardMap e.toMap

def RingChainEquivTower.backwardMap {R : Type u} {CR : m177_CommRingCore R}
    {C D : RingChainComplex CR} : RingChainEquivTower CR C D → RingChainMap CR D C
  | .refl C => RingChainMap.id CR C
  | .step e rest => RingChainMap.comp CR e.invMap rest.backwardMap

def RingHomologous0 {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR)
    (z1 z2 : Fin (C.dim 0) → R) : Prop :=
  ∃ b : Fin (C.dim 1) → R, VecEq (ringVecSub CR z1 z2) (C.d 0 b)

def RingIsCycleSucc {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR) (k : Nat)
    (z : Fin (C.dim (k + 1)) → R) : Prop :=
  VecEq (C.d k z) (ringVecZero CR)

def RingHomologousSucc {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR) (k : Nat)
    (z1 z2 : Fin (C.dim (k + 1)) → R) : Prop :=
  ∃ b : Fin (C.dim (k + 2)) → R, VecEq (ringVecSub CR z1 z2) (C.d (k + 1) b)

private theorem ckh_cr_sub_self {R : Type u} (CR : m177_CommRingCore R) (a : R) :
    CR.sub a a = CR.zero :=
  (CR.sub_def a a).trans (CR.add_neg_cancel a)

private theorem ckh_cr_neg_sub {R : Type u} (CR : m177_CommRingCore R) (a b : R) :
    CR.sub b a = CR.neg (CR.sub a b) := by
  have hZero : CR.add (CR.sub b a) (CR.sub a b) = CR.zero := by
    calc CR.add (CR.sub b a) (CR.sub a b)
        = CR.add (CR.add b (CR.neg a)) (CR.add a (CR.neg b)) := by
            rw [CR.sub_def b a, CR.sub_def a b]
      _ = CR.add b (CR.add (CR.neg a) (CR.add a (CR.neg b))) := CR.add_assoc _ _ _
      _ = CR.add b (CR.add (CR.add (CR.neg a) a) (CR.neg b)) := by rw [← CR.add_assoc (CR.neg a)]
      _ = CR.add b (CR.add CR.zero (CR.neg b)) := by rw [CR.neg_add_cancel a]
      _ = CR.add b (CR.neg b) := by rw [CR.zero_add]
      _ = CR.zero := CR.add_neg_cancel b
  calc CR.sub b a
      = CR.add (CR.sub b a) CR.zero := (CR.add_zero _).symm
    _ = CR.add (CR.sub b a) (CR.add (CR.sub a b) (CR.neg (CR.sub a b))) := by
          rw [CR.add_neg_cancel]
    _ = CR.add (CR.add (CR.sub b a) (CR.sub a b)) (CR.neg (CR.sub a b)) :=
          (CR.add_assoc _ _ _).symm
    _ = CR.add CR.zero (CR.neg (CR.sub a b)) := by rw [hZero]
    _ = CR.neg (CR.sub a b) := CR.zero_add _

private theorem ckh_cr_sub_add_sub {R : Type u} (CR : m177_CommRingCore R) (a b c : R) :
    CR.add (CR.sub a b) (CR.sub b c) = CR.sub a c := by
  calc CR.add (CR.sub a b) (CR.sub b c)
      = CR.add (CR.add a (CR.neg b)) (CR.add b (CR.neg c)) := by
          rw [CR.sub_def a b, CR.sub_def b c]
    _ = CR.add a (CR.add (CR.neg b) (CR.add b (CR.neg c))) := CR.add_assoc _ _ _
    _ = CR.add a (CR.add (CR.add (CR.neg b) b) (CR.neg c)) := by rw [← CR.add_assoc (CR.neg b)]
    _ = CR.add a (CR.add CR.zero (CR.neg c)) := by rw [CR.neg_add_cancel b]
    _ = CR.add a (CR.neg c) := by rw [CR.zero_add]
    _ = CR.sub a c := (CR.sub_def a c).symm

theorem ringHomologous0_refl {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR)
    (z : Fin (C.dim 0) → R) : RingHomologous0 CR C z z :=
  ⟨ringVecZero CR, fun i => (ckh_cr_sub_self CR (z i)).trans ((C.d_linear 0).map_zero i).symm⟩

theorem ringHomologous0_symm {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR)
    {z1 z2 : Fin (C.dim 0) → R} (h : RingHomologous0 CR C z1 z2) : RingHomologous0 CR C z2 z1 := by
  obtain ⟨b, hb⟩ := h
  refine ⟨ringVecNeg CR b, fun i => ?_⟩
  calc CR.sub (z2 i) (z1 i)
      = CR.neg (CR.sub (z1 i) (z2 i)) := ckh_cr_neg_sub CR (z1 i) (z2 i)
    _ = CR.neg (C.d 0 b i) := congrArg CR.neg (hb i)
    _ = C.d 0 (ringVecNeg CR b) i := ((C.d_linear 0).map_neg b i).symm

theorem ringHomologous0_trans {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR)
    {z1 z2 z3 : Fin (C.dim 0) → R}
    (h12 : RingHomologous0 CR C z1 z2) (h23 : RingHomologous0 CR C z2 z3) :
    RingHomologous0 CR C z1 z3 := by
  obtain ⟨b1, hb1⟩ := h12
  obtain ⟨b2, hb2⟩ := h23
  refine ⟨ringVecAdd CR b1 b2, fun i => ?_⟩
  calc CR.sub (z1 i) (z3 i)
      = CR.add (CR.sub (z1 i) (z2 i)) (CR.sub (z2 i) (z3 i)) :=
          (ckh_cr_sub_add_sub CR (z1 i) (z2 i) (z3 i)).symm
    _ = CR.add (C.d 0 b1 i) (C.d 0 b2 i) := by
          have e1 : CR.sub (z1 i) (z2 i) = C.d 0 b1 i := hb1 i
          have e2 : CR.sub (z2 i) (z3 i) = C.d 0 b2 i := hb2 i
          rw [e1, e2]
    _ = C.d 0 (ringVecAdd CR b1 b2) i := ((C.d_linear 0).map_add b1 b2 i).symm

theorem ringHomologousSucc_refl {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR)
    (k : Nat) (z : Fin (C.dim (k + 1)) → R) : RingHomologousSucc CR C k z z :=
  ⟨ringVecZero CR, fun i => (ckh_cr_sub_self CR (z i)).trans ((C.d_linear (k + 1)).map_zero i).symm⟩

theorem ringHomologousSucc_symm {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR)
    (k : Nat) {z1 z2 : Fin (C.dim (k + 1)) → R} (h : RingHomologousSucc CR C k z1 z2) :
    RingHomologousSucc CR C k z2 z1 := by
  obtain ⟨b, hb⟩ := h
  refine ⟨ringVecNeg CR b, fun i => ?_⟩
  calc CR.sub (z2 i) (z1 i)
      = CR.neg (CR.sub (z1 i) (z2 i)) := ckh_cr_neg_sub CR (z1 i) (z2 i)
    _ = CR.neg (C.d (k + 1) b i) := congrArg CR.neg (hb i)
    _ = C.d (k + 1) (ringVecNeg CR b) i := ((C.d_linear (k + 1)).map_neg b i).symm

theorem ringHomologousSucc_trans {R : Type u} (CR : m177_CommRingCore R) (C : RingChainComplex CR)
    (k : Nat) {z1 z2 z3 : Fin (C.dim (k + 1)) → R}
    (h12 : RingHomologousSucc CR C k z1 z2) (h23 : RingHomologousSucc CR C k z2 z3) :
    RingHomologousSucc CR C k z1 z3 := by
  obtain ⟨b1, hb1⟩ := h12
  obtain ⟨b2, hb2⟩ := h23
  refine ⟨ringVecAdd CR b1 b2, fun i => ?_⟩
  calc CR.sub (z1 i) (z3 i)
      = CR.add (CR.sub (z1 i) (z2 i)) (CR.sub (z2 i) (z3 i)) :=
          (ckh_cr_sub_add_sub CR (z1 i) (z2 i) (z3 i)).symm
    _ = CR.add (C.d (k + 1) b1 i) (C.d (k + 1) b2 i) := by
          have e1 : CR.sub (z1 i) (z2 i) = C.d (k + 1) b1 i := hb1 i
          have e2 : CR.sub (z2 i) (z3 i) = C.d (k + 1) b2 i := hb2 i
          rw [e1, e2]
    _ = C.d (k + 1) (ringVecAdd CR b1 b2) i := ((C.d_linear (k + 1)).map_add b1 b2 i).symm

theorem ringChainMap_preserves_cycleSucc {R : Type u} {CR : m177_CommRingCore R}
    {C D : RingChainComplex CR} (phi : RingChainMap CR C D) (k : Nat)
    {z : Fin (C.dim (k + 1)) → R} (hz : RingIsCycleSucc CR C k z) :
    RingIsCycleSucc CR D k (phi.f (k + 1) z) := by
  intro i
  calc D.d k (phi.f (k + 1) z) i
      = phi.f k (C.d k z) i := (phi.comm k z i).symm
    _ = phi.f k (ringVecZero CR) i := (phi.f_linear k).congr hz i
    _ = CR.zero := (phi.f_linear k).map_zero i

theorem ringChainMap_respects_homologous0 {R : Type u} {CR : m177_CommRingCore R}
    {C D : RingChainComplex CR} (phi : RingChainMap CR C D)
    {z1 z2 : Fin (C.dim 0) → R} (h : RingHomologous0 CR C z1 z2) :
    RingHomologous0 CR D (phi.f 0 z1) (phi.f 0 z2) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨phi.f 1 b, fun i => ?_⟩
  calc CR.sub (phi.f 0 z1 i) (phi.f 0 z2 i)
      = phi.f 0 (ringVecSub CR z1 z2) i := ((phi.f_linear 0).map_sub z1 z2 i).symm
    _ = phi.f 0 (C.d 0 b) i := (phi.f_linear 0).congr hb i
    _ = D.d 0 (phi.f 1 b) i := phi.comm 0 b i

theorem ringChainMap_respects_homologousSucc {R : Type u} {CR : m177_CommRingCore R}
    {C D : RingChainComplex CR} (phi : RingChainMap CR C D) (k : Nat)
    {z1 z2 : Fin (C.dim (k + 1)) → R} (h : RingHomologousSucc CR C k z1 z2) :
    RingHomologousSucc CR D k (phi.f (k + 1) z1) (phi.f (k + 1) z2) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨phi.f (k + 2) b, fun i => ?_⟩
  calc CR.sub (phi.f (k + 1) z1 i) (phi.f (k + 1) z2 i)
      = phi.f (k + 1) (ringVecSub CR z1 z2) i := ((phi.f_linear (k + 1)).map_sub z1 z2 i).symm
    _ = phi.f (k + 1) (C.d (k + 1) b) i := (phi.f_linear (k + 1)).congr hb i
    _ = D.d (k + 1) (phi.f (k + 2) b) i := phi.comm (k + 1) b i

/-- **Ring-Polymorphic Theorem 4A (All-Degree CW Chain-Homotopy Full Homology Bijection over `m177_CommRingCore R`)**. -/
theorem ringChainHomotopyEquiv_induces_full_homology_bijection
    {R : Type u} {CR : m177_CommRingCore R} {C D : RingChainComplex CR}
    (e : RingChainHomotopyEquiv CR C D) :
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → R),
      RingIsCycleSucc CR C k z → RingIsCycleSucc CR D k (e.toMap.f (k + 1) z)) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → R),
      RingIsCycleSucc CR D k w → RingIsCycleSucc CR C k (e.invMap.f (k + 1) w)) ∧
    (∀ (z1 z2 : Fin (C.dim 0) → R),
      RingHomologous0 CR C z1 z2 → RingHomologous0 CR D (e.toMap.f 0 z1) (e.toMap.f 0 z2)) ∧
    (∀ (w1 w2 : Fin (D.dim 0) → R),
      RingHomologous0 CR D w1 w2 → RingHomologous0 CR C (e.invMap.f 0 w1) (e.invMap.f 0 w2)) ∧
    (∀ (k : Nat) (z1 z2 : Fin (C.dim (k + 1)) → R),
      RingHomologousSucc CR C k z1 z2 →
        RingHomologousSucc CR D k (e.toMap.f (k + 1) z1) (e.toMap.f (k + 1) z2)) ∧
    (∀ (k : Nat) (w1 w2 : Fin (D.dim (k + 1)) → R),
      RingHomologousSucc CR D k w1 w2 →
        RingHomologousSucc CR C k (e.invMap.f (k + 1) w1) (e.invMap.f (k + 1) w2)) ∧
    (∀ z : Fin (C.dim 0) → R,
      RingHomologous0 CR C (e.invMap.f 0 (e.toMap.f 0 z)) z) ∧
    (∀ w : Fin (D.dim 0) → R,
      RingHomologous0 CR D (e.toMap.f 0 (e.invMap.f 0 w)) w) ∧
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → R),
      RingIsCycleSucc CR C k z →
        RingHomologousSucc CR C k (e.invMap.f (k + 1) (e.toMap.f (k + 1) z)) z) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → R),
      RingIsCycleSucc CR D k w →
        RingHomologousSucc CR D k (e.toMap.f (k + 1) (e.invMap.f (k + 1) w)) w) := by
  refine ⟨fun k _ hz => ringChainMap_preserves_cycleSucc e.toMap k hz,
          fun k _ hw => ringChainMap_preserves_cycleSucc e.invMap k hw,
          fun _ _ h => ringChainMap_respects_homologous0 e.toMap h,
          fun _ _ h => ringChainMap_respects_homologous0 e.invMap h,
          fun k _ _ h => ringChainMap_respects_homologousSucc e.toMap k h,
          fun k _ _ h => ringChainMap_respects_homologousSucc e.invMap k h,
          fun z => ⟨e.left_htpy.s 0 z, e.left_htpy.htpy_zero z⟩,
          fun w => ⟨e.right_htpy.s 0 w, e.right_htpy.htpy_zero w⟩,
          ?_, ?_⟩
  · intro k z hz
    refine ⟨e.left_htpy.s (k + 1) z, fun i => ?_⟩
    have hht := e.left_htpy.htpy_succ k z i
    have hsZero : e.left_htpy.s k (C.d k z) i = CR.zero :=
      (e.left_htpy.s_congr k hz i).trans (e.left_htpy.s_zero k i)
    dsimp only [RingChainMap.comp, RingChainMap.id, ringVecAdd] at hht
    rw [hsZero, CR.add_zero] at hht
    exact hht
  · intro k w hw
    refine ⟨e.right_htpy.s (k + 1) w, fun i => ?_⟩
    have hht := e.right_htpy.htpy_succ k w i
    have hsZero : e.right_htpy.s k (D.d k w) i = CR.zero :=
      (e.right_htpy.s_congr k hw i).trans (e.right_htpy.s_zero k i)
    dsimp only [RingChainMap.comp, RingChainMap.id, ringVecAdd] at hht
    rw [hsZero, CR.add_zero] at hht
    exact hht

/-- **Ring-Polymorphic Theorem 4B (Tower-of-Subdivisions Full Homology Bijection over `m177_CommRingCore R`)**. -/
theorem ringChainEquivTower_induces_full_homology_bijection
    {R : Type u} {CR : m177_CommRingCore R} {C D : RingChainComplex CR}
    (T : RingChainEquivTower CR C D) :
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → R),
      RingIsCycleSucc CR C k z → RingIsCycleSucc CR D k (T.forwardMap.f (k + 1) z)) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → R),
      RingIsCycleSucc CR D k w → RingIsCycleSucc CR C k (T.backwardMap.f (k + 1) w)) ∧
    (∀ (z1 z2 : Fin (C.dim 0) → R),
      RingHomologous0 CR C z1 z2 → RingHomologous0 CR D (T.forwardMap.f 0 z1) (T.forwardMap.f 0 z2)) ∧
    (∀ (w1 w2 : Fin (D.dim 0) → R),
      RingHomologous0 CR D w1 w2 → RingHomologous0 CR C (T.backwardMap.f 0 w1) (T.backwardMap.f 0 w2)) ∧
    (∀ (k : Nat) (z1 z2 : Fin (C.dim (k + 1)) → R),
      RingHomologousSucc CR C k z1 z2 →
        RingHomologousSucc CR D k (T.forwardMap.f (k + 1) z1) (T.forwardMap.f (k + 1) z2)) ∧
    (∀ (k : Nat) (w1 w2 : Fin (D.dim (k + 1)) → R),
      RingHomologousSucc CR D k w1 w2 →
        RingHomologousSucc CR C k (T.backwardMap.f (k + 1) w1) (T.backwardMap.f (k + 1) w2)) ∧
    (∀ z : Fin (C.dim 0) → R,
      RingHomologous0 CR C (T.backwardMap.f 0 (T.forwardMap.f 0 z)) z) ∧
    (∀ w : Fin (D.dim 0) → R,
      RingHomologous0 CR D (T.forwardMap.f 0 (T.backwardMap.f 0 w)) w) ∧
    (∀ (k : Nat) (z : Fin (C.dim (k + 1)) → R),
      RingIsCycleSucc CR C k z →
        RingHomologousSucc CR C k (T.backwardMap.f (k + 1) (T.forwardMap.f (k + 1) z)) z) ∧
    (∀ (k : Nat) (w : Fin (D.dim (k + 1)) → R),
      RingIsCycleSucc CR D k w →
        RingHomologousSucc CR D k (T.forwardMap.f (k + 1) (T.backwardMap.f (k + 1) w)) w) := by
  induction T with
  | refl A =>
    exact ⟨fun _ _ hz => hz,
           fun _ _ hw => hw,
           fun _ _ h => h,
           fun _ _ h => h,
           fun _ _ _ h => h,
           fun _ _ _ h => h,
           fun z => ringHomologous0_refl CR A z,
           fun w => ringHomologous0_refl CR A w,
           fun k z _ => ringHomologousSucc_refl CR A k z,
           fun k w _ => ringHomologousSucc_refl CR A k w⟩
  | step e rest ih =>
    have he := ringChainHomotopyEquiv_induces_full_homology_bijection e
    refine ⟨fun k z hz => ih.1 k _ (he.1 k z hz),
            fun k w hw => he.2.1 k _ (ih.2.1 k w hw),
            fun _ _ h => ih.2.2.1 _ _ (he.2.2.1 _ _ h),
            fun _ _ h => he.2.2.2.1 _ _ (ih.2.2.2.1 _ _ h),
            fun k _ _ h => ih.2.2.2.2.1 k _ _ (he.2.2.2.2.1 k _ _ h),
            fun k _ _ h => he.2.2.2.2.2.1 k _ _ (ih.2.2.2.2.2.1 k _ _ h),
            fun z => ?_,
            fun w => ?_,
            fun k z hz => ?_,
            fun k w hw => ?_⟩
    · have hMid := ih.2.2.2.2.2.2.1 (e.toMap.f 0 z)
      exact ringHomologous0_trans CR _ (ringChainMap_respects_homologous0 e.invMap hMid)
        (he.2.2.2.2.2.2.1 z)
    · have hMid := he.2.2.2.2.2.2.2.1 (rest.backwardMap.f 0 w)
      exact ringHomologous0_trans CR _ (ringChainMap_respects_homologous0 rest.forwardMap hMid)
        (ih.2.2.2.2.2.2.2.1 w)
    · have hzB := he.1 k z hz
      have hMid := ih.2.2.2.2.2.2.2.2.1 k (e.toMap.f (k + 1) z) hzB
      exact ringHomologousSucc_trans CR _ k (ringChainMap_respects_homologousSucc e.invMap k hMid)
        (he.2.2.2.2.2.2.2.2.1 k z hz)
    · have hwB := ih.2.1 k w hw
      have hMid := he.2.2.2.2.2.2.2.2.2 k (rest.backwardMap.f (k + 1) w) hwB
      exact ringHomologousSucc_trans CR _ k (ringChainMap_respects_homologousSucc rest.forwardMap k hMid)
        (ih.2.2.2.2.2.2.2.2.2 k w hw)

/-! ### Concrete `Int` Commutative Ring Core & Genuine 2-Step $\mathbb{RP}^2$ Torsion Tower (`H4`, `H8`) -/

private theorem cwNat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by
    have : 0 - Nat.succ n = Nat.pred (0 - n) := rfl
    rw [this, cwNat_zero_sub n]; rfl

private theorem cwNat_succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h1 : (a + 1) - Nat.succ (b + 1) = Nat.pred ((a + 1) - (b + 1)) := rfl
    have h2 : a - Nat.succ b = Nat.pred (a - b) := rfl
    rw [h1, ih, h2]

private theorem cwNat_swap_inner (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

private theorem cwNat_add_mul : ∀ (a b c : Nat), (a + b) * c = a * c + b * c
  | a, b, 0 => rfl
  | a, b, c + 1 => by
    change (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
    rw [cwNat_add_mul a b c, cwNat_swap_inner]

private theorem cwNat_mul_assoc : ∀ (a b c : Nat), a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [cwNat_mul_assoc a b c, Nat.mul_add]

private theorem cwNat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => rfl
  | 0, b + 1, h => False.elim (not_succ_le_zero h)
  | a + 1, b + 1, h => by
    rw [cwNat_succ_sub_succ]
    change (a - b) + Nat.succ b = Nat.succ a
    rw [Nat.add_succ, cwNat_sub_add_cancel (Nat.le_of_succ_le_succ h)]

private theorem cwNat_add_sub_cancel' : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b :=
  fun h => by rw [Nat.add_comm, cwNat_sub_add_cancel h]

private theorem cwNat_sub_lt_sub_left : ∀ {k m n : Nat}, m < k → m < n → k - n < k - m
  | 0, _, _, hmk, _ => False.elim (not_lt_zero hmk)
  | k + 1, 0, 0, _, hmn => False.elim (not_lt_zero hmn)
  | k + 1, 0, n + 1, _, _ => by
    rw [cwNat_succ_sub_succ]
    exact Nat.lt_succ_of_le (Nat.sub_le k n)
  | k + 1, _ + 1, 0, _, hmn => False.elim (not_lt_zero hmn)
  | k + 1, m + 1, n + 1, hmk, hmn => by
    rw [cwNat_succ_sub_succ, cwNat_succ_sub_succ]
    exact cwNat_sub_lt_sub_left (Nat.lt_of_succ_lt_succ hmk) (Nat.lt_of_succ_lt_succ hmn)

private theorem cwNat_add_left_cancel {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero => exact (Nat.zero_add a).symm.trans (h.trans (Nat.zero_add b))
  | succ k ih =>
    have h' : Nat.succ (k + a) = Nat.succ (k + b) := by
      rw [← Nat.succ_add, ← Nat.succ_add]; exact h
    exact ih (Nat.succ.inj h')

private theorem cwNat_eq_of_sub_eq_zero : ∀ {a b : Nat}, a - b = 0 → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | a + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    rw [cwNat_succ_sub_succ] at h
    exact Nat.succ_le_succ (cwNat_eq_of_sub_eq_zero h)

private theorem cwNat_sub_eq_succ_imp : ∀ {a b k : Nat}, a - b = k + 1 → a = b + (k + 1)
  | 0, b, k, h => by rw [cwNat_zero_sub] at h; exact Nat.noConfusion h
  | a + 1, 0, k, h => by
    have ha : a = k := Nat.succ.inj h
    rw [ha, Nat.zero_add]
  | a + 1, b + 1, k, h => by
    rw [cwNat_succ_sub_succ] at h
    have ih := cwNat_sub_eq_succ_imp h
    rw [Nat.succ_add, ih]

private theorem cwNat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => cwNat_zero_sub b
  | _ + 1, 0, h => False.elim (not_succ_le_zero h)
  | a + 1, b + 1, h => by
    rw [cwNat_succ_sub_succ]
    exact cwNat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

private theorem cwInt_subNatNat_zero (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat; rw [cwNat_zero_sub]; rfl

private theorem cwInt_neg_ofNat_eq_sub (n : Nat) : -(Int.ofNat n) = Int.subNatNat 0 n := by
  cases n <;> rfl

private theorem cwInt_subNatNat_eq_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  unfold Int.subNatNat
  cases hba : b - a with
  | zero =>
    have hle1 : b ≤ a := cwNat_eq_of_sub_eq_zero hba
    cases hdc : d - c with
    | zero =>
      have hle2 : d ≤ c := cwNat_eq_of_sub_eq_zero hdc
      have hEq : (a - b) + (b + d) = (c - d) + (b + d) := by
        calc (a - b) + (b + d)
            = ((a - b) + b) + d := (Nat.add_assoc _ _ _).symm
          _ = a + d := by rw [cwNat_sub_add_cancel hle1]
          _ = c + b := h
          _ = ((c - d) + d) + b := by rw [cwNat_sub_add_cancel hle2]
          _ = (c - d) + (d + b) := Nat.add_assoc _ _ _
          _ = (c - d) + (b + d) := by rw [Nat.add_comm d b]
      have hSub : a - b = c - d :=
        cwNat_add_left_cancel (k := b + d) (by
          rw [Nat.add_comm (b + d) (a - b), Nat.add_comm (b + d) (c - d)]; exact hEq)
      exact congrArg Int.ofNat hSub
    | succ j =>
      have hd : d = c + (j + 1) := cwNat_sub_eq_succ_imp hdc
      have hAb : a + (j + 1) = b := cwNat_add_left_cancel (k := c) (by
        calc c + (a + (j + 1)) = a + (c + (j + 1)) := by
              rw [← Nat.add_assoc, Nat.add_comm c a, Nat.add_assoc]
          _ = a + d := by rw [hd]
          _ = c + b := h)
      have hLt : a < b := by
        rw [← hAb]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos j)
      exact False.elim (Nat.not_lt_of_le hle1 hLt)
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hba
    cases hdc : d - c with
    | zero =>
      have hle2 : d ≤ c := cwNat_eq_of_sub_eq_zero hdc
      have hDc : d = c + (k + 1) := cwNat_add_left_cancel (k := a) (by
        calc a + d = c + b := h
          _ = c + (a + (k + 1)) := by rw [hb]
          _ = a + (c + (k + 1)) := by rw [← Nat.add_assoc, Nat.add_comm c a, Nat.add_assoc])
      have hLt : c < d := by
        rw [hDc]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
      exact False.elim (Nat.not_lt_of_le hle2 hLt)
    | succ j =>
      have hd : d = c + (j + 1) := cwNat_sub_eq_succ_imp hdc
      have hEq : (a + c) + (j + 1) = (a + c) + (k + 1) := by
        calc (a + c) + (j + 1)
            = a + (c + (j + 1)) := Nat.add_assoc _ _ _
          _ = a + d := by rw [hd]
          _ = c + b := h
          _ = c + (a + (k + 1)) := by rw [hb]
          _ = (c + a) + (k + 1) := (Nat.add_assoc _ _ _).symm
          _ = (a + c) + (k + 1) := by rw [Nat.add_comm c a]
      rw [Nat.succ.inj (cwNat_add_left_cancel hEq)]

private theorem cwInt_toSub : ∀ a : Int, ∃ m n : Nat, a = Int.subNatNat m n
  | Int.ofNat m => ⟨m, 0, (cwInt_subNatNat_zero m).symm⟩
  | Int.negSucc n => ⟨0, n + 1, by unfold Int.subNatNat; rw [cwNat_zero_sub]; rfl⟩

private theorem cwInt_neg_subNatNat (a b : Nat) :
    -(Int.subNatNat a b) = Int.subNatNat b a := by
  unfold Int.subNatNat
  cases hba : b - a with
  | zero =>
    cases hab : a - b with
    | zero => rfl
    | succ k => rfl
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hba
    have hab : a - b = 0 := cwNat_sub_eq_zero_of_le (by rw [hb]; exact Nat.le_add_right a (k + 1))
    rw [hab]; rfl

private theorem cwInt_ofNat_add_sub (m a b : Nat) :
    Int.ofNat m + Int.subNatNat a b = Int.subNatNat (m + a) b := by
  unfold Int.subNatNat
  cases hba : b - a with
  | zero =>
    have hle : b ≤ a := cwNat_eq_of_sub_eq_zero hba
    change Int.ofNat (m + (a - b)) = _
    exact (cwInt_subNatNat_zero _).symm.trans (cwInt_subNatNat_eq_of_add_eq (by
      rw [Nat.add_zero, Nat.add_assoc, cwNat_sub_add_cancel hle]))
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hba
    change Int.subNatNat m (k + 1) = Int.subNatNat (m + a) b
    exact cwInt_subNatNat_eq_of_add_eq (by
      rw [hb, Nat.add_assoc m a (k + 1), Nat.add_comm a (k + 1), ← Nat.add_assoc m (k + 1) a])

private theorem cwInt_negSucc_add_sub (m a b : Nat) :
    Int.negSucc m + Int.subNatNat a b = Int.subNatNat a ((m + 1) + b) := by
  unfold Int.subNatNat
  cases hba : b - a with
  | zero =>
    have hle : b ≤ a := cwNat_eq_of_sub_eq_zero hba
    change Int.subNatNat (a - b) (m + 1) = Int.subNatNat a ((m + 1) + b)
    exact cwInt_subNatNat_eq_of_add_eq (by
      rw [Nat.add_comm (m + 1) b, ← Nat.add_assoc, cwNat_sub_add_cancel hle, Nat.add_comm])
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hba
    change Int.negSucc (m + k + 1) = Int.subNatNat a ((m + 1) + b)
    have hL : Int.negSucc (m + k + 1) = Int.subNatNat 0 ((m + 1) + (k + 1)) := by
      have hAdd : (m + 1) + (k + 1) = Nat.succ (m + k + 1) := by
        rw [Nat.add_assoc m 1 (k + 1), Nat.add_comm 1 (k + 1), ← Nat.add_assoc m (k + 1) 1,
            Nat.add_assoc m k 1]
      rw [hAdd]; rfl
    rw [hL]
    exact cwInt_subNatNat_eq_of_add_eq (by
      rw [Nat.zero_add, hb, ← Nat.add_assoc (m + 1) a (k + 1), Nat.add_comm (m + 1) a,
          Nat.add_assoc a (m + 1) (k + 1)])

private theorem cwInt_sub_add_sub (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases hba : b - a with
  | zero =>
    have hle : b ≤ a := cwNat_eq_of_sub_eq_zero hba
    have hv : Int.subNatNat a b = Int.ofNat (a - b) := by unfold Int.subNatNat; rw [hba]
    rw [hv, cwInt_ofNat_add_sub]
    exact cwInt_subNatNat_eq_of_add_eq (by
      rw [cwNat_swap_inner (a - b) c b d, cwNat_sub_add_cancel hle, Nat.add_assoc])
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hba
    have hv : Int.subNatNat a b = Int.negSucc k := by unfold Int.subNatNat; rw [hba]
    rw [hv, cwInt_negSucc_add_sub]
    exact cwInt_subNatNat_eq_of_add_eq (by
      rw [hb, Nat.add_assoc a (k + 1) d, Nat.add_comm (k + 1) d, ← Nat.add_assoc a d (k + 1)]
      rw [Nat.add_comm a c, Nat.add_assoc c a (d + (k + 1)), ← Nat.add_assoc a d (k + 1)])

private theorem cwInt_ofNat_mul_sub (m a b : Nat) :
    Int.ofNat m * Int.subNatNat a b = Int.subNatNat (m * a) (m * b) := by
  unfold Int.subNatNat
  cases hab : b - a with
  | zero =>
    have hle : b ≤ a := cwNat_eq_of_sub_eq_zero hab
    change Int.ofNat (m * (a - b)) = _
    exact (cwInt_subNatNat_zero _).symm.trans
      (cwInt_subNatNat_eq_of_add_eq (by rw [Nat.add_zero, ← Nat.mul_add, cwNat_sub_add_cancel hle]))
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hab
    change -(Int.ofNat (m * (k + 1))) = _
    rw [cwInt_neg_ofNat_eq_sub]
    exact cwInt_subNatNat_eq_of_add_eq (by rw [Nat.zero_add, hb, Nat.mul_add])

private theorem cwInt_negSucc_mul_sub (m a b : Nat) :
    Int.negSucc m * Int.subNatNat a b = Int.subNatNat ((m + 1) * b) ((m + 1) * a) := by
  unfold Int.subNatNat
  cases hab : b - a with
  | zero =>
    have hle : b ≤ a := cwNat_eq_of_sub_eq_zero hab
    change -(Int.ofNat ((m + 1) * (a - b))) = _
    rw [cwInt_neg_ofNat_eq_sub]
    exact cwInt_subNatNat_eq_of_add_eq (by
      rw [Nat.zero_add, ← Nat.mul_add, Nat.add_comm b (a - b), cwNat_sub_add_cancel hle])
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hab
    change Int.ofNat ((m + 1) * (k + 1)) = _
    exact (cwInt_subNatNat_zero _).symm.trans
      (cwInt_subNatNat_eq_of_add_eq (by
        rw [Nat.add_zero, hb, Nat.mul_add (m + 1) a (k + 1),
            Nat.add_comm ((m + 1) * a) ((m + 1) * (k + 1))]
        exact (Nat.add_zero _).symm))

private theorem cwInt_sub_mul_sub (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  cases hab : b - a with
  | zero =>
    have hle : b ≤ a := cwNat_eq_of_sub_eq_zero hab
    have hval : Int.subNatNat a b = Int.ofNat (a - b) := by unfold Int.subNatNat; rw [hab]
    rw [hval, cwInt_ofNat_mul_sub]
    exact cwInt_subNatNat_eq_of_add_eq (by
      calc (a - b) * c + (a * d + b * c)
          = ((a - b) * c + b * c) + a * d := by rw [Nat.add_comm (a * d) (b * c), ← Nat.add_assoc]
        _ = ((a - b) + b) * c + a * d := by rw [← cwNat_add_mul]
        _ = a * c + a * d := by rw [cwNat_sub_add_cancel hle]
        _ = a * c + ((a - b) + b) * d := by rw [cwNat_sub_add_cancel hle]
        _ = a * c + ((a - b) * d + b * d) := by rw [cwNat_add_mul]
        _ = (a * c + b * d) + (a - b) * d := by rw [Nat.add_comm ((a - b) * d) (b * d), ← Nat.add_assoc])
  | succ k =>
    have hb : b = a + (k + 1) := cwNat_sub_eq_succ_imp hab
    have hval : Int.subNatNat a b = Int.negSucc k := by unfold Int.subNatNat; rw [hab]
    rw [hval, cwInt_negSucc_mul_sub]
    exact cwInt_subNatNat_eq_of_add_eq (by
      rw [hb, cwNat_add_mul a (k + 1) c, cwNat_add_mul a (k + 1) d]
      rw [Nat.add_comm (a * c) ((k + 1) * c), ← Nat.add_assoc (a * d) ((k + 1) * c) (a * c),
          Nat.add_comm ((k + 1) * d) ((a * d + (k + 1) * c) + a * c)]
      rw [Nat.add_assoc (a * d) ((k + 1) * c) (a * c), Nat.add_comm ((k + 1) * c) (a * c),
          ← Nat.add_assoc (a * d) (a * c) ((k + 1) * c), Nat.add_comm (a * d) (a * c),
          Nat.add_assoc (a * c + a * d) ((k + 1) * c) ((k + 1) * d),
          Nat.add_comm ((k + 1) * c) ((k + 1) * d),
          ← Nat.add_assoc (a * c + a * d) ((k + 1) * d) ((k + 1) * c),
          Nat.add_assoc (a * c) (a * d) ((k + 1) * d)])

private theorem cwInt_add_assoc (a b c : Int) : (a + b) + c = a + (b + c) := by
  rcases cwInt_toSub a with ⟨a1, a2, rfl⟩
  rcases cwInt_toSub b with ⟨b1, b2, rfl⟩
  rcases cwInt_toSub c with ⟨c1, c2, rfl⟩
  rw [cwInt_sub_add_sub, cwInt_sub_add_sub, cwInt_sub_add_sub, cwInt_sub_add_sub,
      Nat.add_assoc, Nat.add_assoc]

private theorem cwInt_zero_add (a : Int) : (0 : Int) + a = a := by
  have hc : (0 : Int) + a = a + 0 := by
    rcases cwInt_toSub 0 with ⟨a1, a2, h1⟩
    rcases cwInt_toSub a with ⟨b1, b2, h2⟩
    rw [h1, h2, cwInt_sub_add_sub, cwInt_sub_add_sub, Nat.add_comm a1 b1, Nat.add_comm a2 b2]
  exact hc.trans (Int.add_zero a)

private theorem cwInt_add_left_neg (a : Int) : (-a) + a = 0 := by
  rcases cwInt_toSub a with ⟨a1, a2, rfl⟩
  rw [cwInt_neg_subNatNat, cwInt_sub_add_sub]
  change Int.subNatNat (a2 + a1) (a1 + a2) = Int.subNatNat 0 0
  exact cwInt_subNatNat_eq_of_add_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])

private theorem cwInt_add_right_neg (a : Int) : a + (-a) = 0 := by
  rcases cwInt_toSub a with ⟨a1, a2, rfl⟩
  rw [cwInt_neg_subNatNat, cwInt_sub_add_sub]
  change Int.subNatNat (a1 + a2) (a2 + a1) = Int.subNatNat 0 0
  exact cwInt_subNatNat_eq_of_add_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])

private theorem cwInt_mul_comm (a b : Int) : a * b = b * a := by
  rcases cwInt_toSub a with ⟨a1, a2, rfl⟩
  rcases cwInt_toSub b with ⟨b1, b2, rfl⟩
  rw [cwInt_sub_mul_sub, cwInt_sub_mul_sub]
  apply cwInt_subNatNat_eq_of_add_eq
  rw [Nat.mul_comm a1 b1, Nat.mul_comm a2 b2, Nat.mul_comm a1 b2, Nat.mul_comm a2 b1,
      Nat.add_comm (b2 * a1) (b1 * a2)]

private theorem cwInt_mul_one (a : Int) : a * (1 : Int) = a := by
  rw [cwInt_mul_comm]; exact Int.one_mul a

private theorem cwInt_mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rcases cwInt_toSub a with ⟨a1, a2, rfl⟩
  rcases cwInt_toSub b with ⟨b1, b2, rfl⟩
  rcases cwInt_toSub c with ⟨c1, c2, rfl⟩
  rw [cwInt_sub_add_sub, cwInt_sub_mul_sub, cwInt_sub_mul_sub, cwInt_sub_mul_sub,
      cwInt_sub_add_sub, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  exact congr (congrArg Int.subNatNat (cwNat_swap_inner _ _ _ _)) (cwNat_swap_inner _ _ _ _)

private theorem cwInt_mul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  rcases cwInt_toSub a with ⟨a1, a2, rfl⟩
  rcases cwInt_toSub b with ⟨b1, b2, rfl⟩
  rcases cwInt_toSub c with ⟨c1, c2, rfl⟩
  rw [cwInt_sub_mul_sub, cwInt_sub_mul_sub, cwInt_sub_mul_sub, cwInt_sub_mul_sub]
  apply cwInt_subNatNat_eq_of_add_eq
  rw [cwNat_add_mul, cwNat_add_mul, cwNat_add_mul, cwNat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      cwNat_mul_assoc, cwNat_mul_assoc, cwNat_mul_assoc, cwNat_mul_assoc,
      cwNat_mul_assoc, cwNat_mul_assoc, cwNat_mul_assoc, cwNat_mul_assoc]
  rw [cwNat_swap_inner (a1 * (b1 * c1)) (a2 * (b2 * c1)) (a1 * (b2 * c2)) (a2 * (b1 * c2))]
  rw [cwNat_swap_inner (a1 * (b1 * c2)) (a2 * (b2 * c2)) (a1 * (b2 * c1)) (a2 * (b1 * c1))]
  rw [Nat.add_comm (a2 * (b2 * c1)) (a2 * (b1 * c2)),
      Nat.add_comm (a2 * (b1 * c1)) (a2 * (b2 * c2))]

private theorem cwInt_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [cwInt_mul_comm (a + b) c, cwInt_mul_add c a b, cwInt_mul_comm c a, cwInt_mul_comm c b]

def cwIntCommRingCore : m177_CommRingCore Int where
  zero           := 0
  one            := 1
  add            := Int.add
  neg            := Int.neg
  sub            := Int.sub
  mul            := Int.mul
  sub_def        := fun a b => @Int.sub_eq_add_neg a b
  add_assoc      := cwInt_add_assoc
  add_comm       := fun a b => by
    rcases cwInt_toSub a with ⟨a1, a2, rfl⟩
    rcases cwInt_toSub b with ⟨b1, b2, rfl⟩
    change Int.subNatNat a1 a2 + Int.subNatNat b1 b2 = Int.subNatNat b1 b2 + Int.subNatNat a1 a2
    rw [cwInt_sub_add_sub, cwInt_sub_add_sub, Nat.add_comm a1 b1, Nat.add_comm a2 b2]
  zero_add       := cwInt_zero_add
  add_zero       := Int.add_zero
  neg_add_cancel := cwInt_add_left_neg
  add_neg_cancel := cwInt_add_right_neg
  mul_assoc      := cwInt_mul_assoc
  mul_comm       := cwInt_mul_comm
  one_mul        := Int.one_mul
  mul_one        := cwInt_mul_one
  left_distrib   := cwInt_mul_add
  right_distrib  := cwInt_add_mul

private theorem ckh_cr_mul_zero {R : Type u} (CR : m177_CommRingCore R) (a : R) :
    CR.mul a CR.zero = CR.zero := by
  have h : CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) = CR.add (CR.mul a CR.zero) CR.zero := by
    calc CR.add (CR.mul a CR.zero) (CR.mul a CR.zero)
        = CR.mul a (CR.add CR.zero CR.zero) := (CR.left_distrib a CR.zero CR.zero).symm
      _ = CR.mul a CR.zero := by rw [CR.zero_add]
      _ = CR.add (CR.mul a CR.zero) CR.zero := (CR.add_zero _).symm
  calc CR.mul a CR.zero
      = CR.add (CR.neg (CR.mul a CR.zero)) (CR.add (CR.mul a CR.zero) (CR.mul a CR.zero)) := by
          rw [← CR.add_assoc, CR.neg_add_cancel, CR.zero_add]
    _ = CR.add (CR.neg (CR.mul a CR.zero)) (CR.add (CR.mul a CR.zero) CR.zero) := by rw [h]
    _ = CR.zero := by rw [← CR.add_assoc, CR.neg_add_cancel, CR.zero_add]

private theorem ckh_cr_mul_neg {R : Type u} (CR : m177_CommRingCore R) (a b : R) :
    CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  have hSum : CR.add (CR.mul a (CR.neg b)) (CR.mul a b) = CR.zero := by
    rw [← CR.left_distrib, CR.neg_add_cancel, ckh_cr_mul_zero]
  calc CR.mul a (CR.neg b)
      = CR.add (CR.mul a (CR.neg b)) CR.zero := (CR.add_zero _).symm
    _ = CR.add (CR.mul a (CR.neg b)) (CR.add (CR.mul a b) (CR.neg (CR.mul a b))) := by
          rw [CR.add_neg_cancel]
    _ = CR.add (CR.add (CR.mul a (CR.neg b)) (CR.mul a b)) (CR.neg (CR.mul a b)) :=
          (CR.add_assoc _ _ _).symm
    _ = CR.neg (CR.mul a b) := by rw [hSum, CR.zero_add]

private theorem ckh_cr_neg_zero {R : Type u} (CR : m177_CommRingCore R) :
    CR.neg CR.zero = CR.zero := by
  have h := CR.neg_add_cancel CR.zero
  rw [CR.add_zero] at h
  exact h

private theorem ckh_cr_neg_neg {R : Type u} (CR : m177_CommRingCore R) (a : R) :
    CR.neg (CR.neg a) = a := by
  calc CR.neg (CR.neg a)
      = CR.add (CR.neg (CR.neg a)) CR.zero := (CR.add_zero _).symm
    _ = CR.add (CR.neg (CR.neg a)) (CR.add (CR.neg a) a) := by rw [CR.neg_add_cancel]
    _ = CR.add (CR.add (CR.neg (CR.neg a)) (CR.neg a)) a := (CR.add_assoc _ _ _).symm
    _ = a := by rw [CR.neg_add_cancel, CR.zero_add]

private theorem ckh_cr_neg_add {R : Type u} (CR : m177_CommRingCore R) (a b : R) :
    CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  have hSum : CR.add (CR.add (CR.neg a) (CR.neg b)) (CR.add a b) = CR.zero := by
    calc CR.add (CR.add (CR.neg a) (CR.neg b)) (CR.add a b)
        = CR.add (CR.neg a) (CR.add (CR.neg b) (CR.add a b)) := CR.add_assoc _ _ _
      _ = CR.add (CR.neg a) (CR.add (CR.neg b) (CR.add b a)) := by rw [CR.add_comm a b]
      _ = CR.add (CR.neg a) (CR.add (CR.add (CR.neg b) b) a) := by rw [← CR.add_assoc (CR.neg b)]
      _ = CR.add (CR.neg a) a := by rw [CR.neg_add_cancel, CR.zero_add]
      _ = CR.zero := CR.neg_add_cancel a
  calc CR.neg (CR.add a b)
      = CR.add CR.zero (CR.neg (CR.add a b)) := (CR.zero_add _).symm
    _ = CR.add (CR.add (CR.add (CR.neg a) (CR.neg b)) (CR.add a b)) (CR.neg (CR.add a b)) := by
          rw [← hSum]
    _ = CR.add (CR.add (CR.neg a) (CR.neg b)) (CR.add (CR.add a b) (CR.neg (CR.add a b))) :=
          CR.add_assoc _ _ _
    _ = CR.add (CR.neg a) (CR.neg b) := by rw [CR.add_neg_cancel, CR.add_zero]

private theorem ckh_cr_add_add_comm {R : Type u} (CR : m177_CommRingCore R) (a b c d : R) :
    CR.add (CR.add a b) (CR.add c d) = CR.add (CR.add a c) (CR.add b d) := by
  calc CR.add (CR.add a b) (CR.add c d)
      = CR.add a (CR.add b (CR.add c d)) := CR.add_assoc _ _ _
    _ = CR.add a (CR.add (CR.add b c) d) := by rw [← CR.add_assoc b c d]
    _ = CR.add a (CR.add (CR.add c b) d) := by rw [CR.add_comm b c]
    _ = CR.add a (CR.add c (CR.add b d)) := by rw [CR.add_assoc c b d]
    _ = CR.add (CR.add a c) (CR.add b d) := (CR.add_assoc _ _ _).symm

private theorem ckh_cr_sub_add_sub_comm {R : Type u} (CR : m177_CommRingCore R) (a b c d : R) :
    CR.add (CR.sub a b) (CR.sub c d) = CR.sub (CR.add a c) (CR.add b d) := by
  rw [CR.sub_def a b, CR.sub_def c d, CR.sub_def, ckh_cr_neg_add, ckh_cr_add_add_comm]

private theorem ckh_cr_mul_sub {R : Type u} (CR : m177_CommRingCore R) (a b c : R) :
    CR.mul a (CR.sub b c) = CR.sub (CR.mul a b) (CR.mul a c) := by
  rw [CR.sub_def b c, CR.left_distrib, ckh_cr_mul_neg, ← CR.sub_def]

def rp2RingCwChainComplex {R : Type u} (CR : m177_CommRingCore R) : RingChainComplex CR where
  dim := rp2Dim
  d := fun k =>
    match k with
    | 0 => fun _ _ => CR.zero
    | 1 => fun x _ => CR.mul (CR.add CR.one CR.one) (x ⟨0, Nat.succ_pos 0⟩)
    | _ + 2 => fun _ _ => CR.zero
  d_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun _ _ => rfl
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => (CR.add_zero CR.zero).symm
        map_neg := fun _ _ => (ckh_cr_neg_zero CR).symm
        map_smul := fun c _ _ => (ckh_cr_mul_zero CR c).symm }
    | 1 =>
      { congr := fun h _ => by dsimp only; rw [h ⟨0, Nat.succ_pos 0⟩]
        map_zero := fun _ => ckh_cr_mul_zero CR _
        map_add := fun x y _ => CR.left_distrib _ (x ⟨0, Nat.succ_pos 0⟩) (y ⟨0, Nat.succ_pos 0⟩)
        map_neg := fun x _ => ckh_cr_mul_neg CR _ (x ⟨0, Nat.succ_pos 0⟩)
        map_smul := fun c x _ => by
          dsimp only [ringVecSmul]
          rw [← CR.mul_assoc, CR.mul_comm (CR.add CR.one CR.one) c, CR.mul_assoc] }
    | _ + 2 =>
      { congr := fun _ _ => rfl
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => (CR.add_zero CR.zero).symm
        map_neg := fun _ _ => (ckh_cr_neg_zero CR).symm
        map_smul := fun c _ _ => (ckh_cr_mul_zero CR c).symm }
  d_sq_zero := fun k _ _ =>
    match k with
    | 0 => rfl
    | 1 => ckh_cr_mul_zero CR _
    | _ + 2 => rfl

def rp2RingSubdivChainComplex {R : Type u} (CR : m177_CommRingCore R) : RingChainComplex CR where
  dim := rp2SubdivDim
  d := fun k =>
    match k with
    | 0 => fun b i =>
      let b0 := b ⟨0, Nat.succ_pos 1⟩
      let b1 := b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
      if i.val == 0 then CR.sub b1 b0 else CR.sub b0 b1
    | 1 => fun c _ => CR.mul (CR.add CR.one CR.one) (c ⟨0, Nat.succ_pos 0⟩)
    | _ + 2 => fun _ _ => CR.zero
  d_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun h i => by
          dsimp only
          rw [h ⟨0, Nat.succ_pos 1⟩, h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩]
        map_zero := fun i => by
          dsimp only [ringVecZero]
          cases (i.val == 0) <;> exact ckh_cr_sub_self CR CR.zero
        map_add := fun x y i => by
          dsimp only [ringVecAdd]
          cases (i.val == 0) <;> exact (ckh_cr_sub_add_sub_comm CR _ _ _ _).symm
        map_neg := fun x i => by
          dsimp only [ringVecNeg]
          cases (i.val == 0)
          · change CR.sub (CR.neg (x ⟨0, Nat.succ_pos 1⟩)) (CR.neg (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) =
              CR.neg (CR.sub (x ⟨0, Nat.succ_pos 1⟩) (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩))
            rw [CR.sub_def, CR.sub_def, ckh_cr_neg_add, ckh_cr_neg_neg]
          · change CR.sub (CR.neg (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) (CR.neg (x ⟨0, Nat.succ_pos 1⟩)) =
              CR.neg (CR.sub (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) (x ⟨0, Nat.succ_pos 1⟩))
            rw [CR.sub_def, CR.sub_def, ckh_cr_neg_add, ckh_cr_neg_neg]
        map_smul := fun c x i => by
          dsimp only [ringVecSmul]
          cases (i.val == 0) <;> exact (ckh_cr_mul_sub CR c _ _).symm }
    | 1 =>
      { congr := fun h _ => by dsimp only; rw [h ⟨0, Nat.succ_pos 0⟩]
        map_zero := fun _ => ckh_cr_mul_zero CR _
        map_add := fun x y _ => CR.left_distrib _ (x ⟨0, Nat.succ_pos 0⟩) (y ⟨0, Nat.succ_pos 0⟩)
        map_neg := fun x _ => ckh_cr_mul_neg CR _ (x ⟨0, Nat.succ_pos 0⟩)
        map_smul := fun c x _ => by
          dsimp only [ringVecSmul]
          rw [← CR.mul_assoc, CR.mul_comm (CR.add CR.one CR.one) c, CR.mul_assoc] }
    | _ + 2 =>
      { congr := fun _ _ => rfl
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => (CR.add_zero CR.zero).symm
        map_neg := fun _ _ => (ckh_cr_neg_zero CR).symm
        map_smul := fun c _ _ => (ckh_cr_mul_zero CR c).symm }
  d_sq_zero := fun k _ i =>
    match k with
    | 0 => by dsimp only; cases (i.val == 0) <;> exact ckh_cr_sub_self CR _
    | 1 => ckh_cr_mul_zero CR _
    | _ + 2 => rfl

def rp2RingSubdivMap {R : Type u} (CR : m177_CommRingCore R) :
    RingChainMap CR (rp2RingCwChainComplex CR) (rp2RingSubdivChainComplex CR) where
  f := fun k =>
    match k with
    | 0 => fun a i => if i.val == 0 then a ⟨0, Nat.succ_pos 0⟩ else CR.zero
    | 1 => fun b _ => b ⟨0, Nat.succ_pos 0⟩
    | 2 => fun c _ => c ⟨0, Nat.succ_pos 0⟩
    | _ + 3 => fun _ i => nomatch i
  f_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun h i => by dsimp only; rw [h ⟨0, Nat.succ_pos 0⟩]
        map_zero := fun i => by dsimp only [ringVecZero]; cases (i.val == 0) <;> rfl
        map_add := fun _ _ i => by
          dsimp only [ringVecAdd]
          cases (i.val == 0)
          · exact (CR.add_zero CR.zero).symm
          · rfl
        map_neg := fun _ i => by
          dsimp only [ringVecNeg]
          cases (i.val == 0)
          · exact (ckh_cr_neg_zero CR).symm
          · rfl
        map_smul := fun c _ i => by
          dsimp only [ringVecSmul]
          cases (i.val == 0)
          · exact (ckh_cr_mul_zero CR c).symm
          · rfl }
    | 1 =>
      { congr := fun h _ => h ⟨0, Nat.succ_pos 0⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl
        map_smul := fun _ _ _ => rfl }
    | 2 =>
      { congr := fun h _ => h ⟨0, Nat.succ_pos 0⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl
        map_smul := fun _ _ _ => rfl }
    | _ + 3 =>
      { congr := fun _ i => nomatch i
        map_zero := fun i => nomatch i
        map_add := fun _ _ i => nomatch i
        map_neg := fun _ i => nomatch i
        map_smul := fun _ _ i => nomatch i }
  comm := fun k x i =>
    match k with
    | 0 => by
      dsimp only [rp2RingCwChainComplex, rp2RingSubdivChainComplex]
      cases (i.val == 0) <;> exact (ckh_cr_sub_self CR (x ⟨0, Nat.succ_pos 0⟩)).symm
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => nomatch i

def rp2RingCollapseMap {R : Type u} (CR : m177_CommRingCore R) :
    RingChainMap CR (rp2RingSubdivChainComplex CR) (rp2RingCwChainComplex CR) where
  f := fun k =>
    match k with
    | 0 => fun a _ => CR.add (a ⟨0, Nat.succ_pos 1⟩) (a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)
    | 1 => fun b _ => b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
    | 2 => fun c _ => c ⟨0, Nat.succ_pos 0⟩
    | _ + 3 => fun _ i => nomatch i
  f_linear := fun k =>
    match k with
    | 0 =>
      { congr := fun h _ => by
          dsimp only
          rw [h ⟨0, Nat.succ_pos 1⟩, h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩]
        map_zero := fun _ => CR.add_zero CR.zero
        map_add := fun _ _ _ => ckh_cr_add_add_comm CR _ _ _ _
        map_neg := fun _ _ => (ckh_cr_neg_add CR _ _).symm
        map_smul := fun c _ _ => (CR.left_distrib c _ _).symm }
    | 1 =>
      { congr := fun h _ => h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl
        map_smul := fun _ _ _ => rfl }
    | 2 =>
      { congr := fun h _ => h ⟨0, Nat.succ_pos 0⟩
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_neg := fun _ _ => rfl
        map_smul := fun _ _ _ => rfl }
    | _ + 3 =>
      { congr := fun _ i => nomatch i
        map_zero := fun i => nomatch i
        map_add := fun _ _ i => nomatch i
        map_neg := fun _ i => nomatch i
        map_smul := fun _ _ i => nomatch i }
  comm := fun k x i =>
    match k with
    | 0 => by
      dsimp only [rp2RingCwChainComplex, rp2RingSubdivChainComplex]
      change CR.add (CR.sub (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) (x ⟨0, Nat.succ_pos 1⟩))
               (CR.sub (x ⟨0, Nat.succ_pos 1⟩) (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) = CR.zero
      rw [ckh_cr_sub_add_sub, ckh_cr_sub_self]
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => nomatch i

def rp2RingLeftHomotopy {R : Type u} (CR : m177_CommRingCore R) :
    RingChainHomotopy CR (RingChainMap.comp CR (rp2RingCollapseMap CR) (rp2RingSubdivMap CR))
      (RingChainMap.id CR (rp2RingCwChainComplex CR)) where
  s := fun _ _ _ => CR.zero
  s_congr := fun _ {_ _} _ _ => rfl
  s_zero := fun _ _ => rfl
  htpy_zero := fun x i => by
    have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
      cases Nat.eq_zero_or_pos i.val with
      | inl h0 => exact h0
      | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
    rw [hi0]
    change CR.sub (CR.add (x ⟨0, Nat.succ_pos 0⟩) CR.zero) (x ⟨0, Nat.succ_pos 0⟩) = CR.zero
    rw [CR.add_zero, ckh_cr_sub_self]
  htpy_succ := fun k x i =>
    match k with
    | 0 => by
      have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
        cases Nat.eq_zero_or_pos i.val with
        | inl h0 => exact h0
        | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
      rw [hi0]
      change CR.sub (x ⟨0, Nat.succ_pos 0⟩) (x ⟨0, Nat.succ_pos 0⟩) =
        CR.add (CR.mul (CR.add CR.one CR.one) CR.zero) CR.zero
      rw [ckh_cr_sub_self, ckh_cr_mul_zero, CR.add_zero]
    | 1 => by
      have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
        cases Nat.eq_zero_or_pos i.val with
        | inl h0 => exact h0
        | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
      rw [hi0]
      change CR.sub (x ⟨0, Nat.succ_pos 0⟩) (x ⟨0, Nat.succ_pos 0⟩) = CR.add CR.zero CR.zero
      rw [ckh_cr_sub_self, CR.add_zero]
    | _ + 2 => nomatch i

def rp2RingRightHomotopy {R : Type u} (CR : m177_CommRingCore R) :
    RingChainHomotopy CR (RingChainMap.comp CR (rp2RingSubdivMap CR) (rp2RingCollapseMap CR))
      (RingChainMap.id CR (rp2RingSubdivChainComplex CR)) where
  s := fun k =>
    match k with
    | 0 => fun a j =>
      if j.val == 0 then CR.neg (a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) else CR.zero
    | _ + 1 => fun _ _ => CR.zero
  s_congr := fun k {_ _} h j =>
    match k with
    | 0 => by dsimp only; rw [h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩]
    | _ + 1 => rfl
  s_zero := fun k =>
    match k with
    | 0 => fun j => by
      dsimp only [ringVecZero]
      cases (j.val == 0)
      · rfl
      · exact ckh_cr_neg_zero CR
    | _ + 1 => fun _ => rfl
  htpy_zero := fun a =>
    fin2_cases
      (by
        change CR.sub (CR.add (a ⟨0, Nat.succ_pos 1⟩) (a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩))
                 (a ⟨0, Nat.succ_pos 1⟩) =
               CR.sub CR.zero (CR.neg (a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩))
        rw [CR.sub_def, CR.add_comm (a ⟨0, Nat.succ_pos 1⟩), CR.add_assoc, CR.add_neg_cancel,
            CR.add_zero, CR.sub_def, CR.zero_add, ckh_cr_neg_neg])
      (by
        change CR.sub CR.zero (a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) =
               CR.sub (CR.neg (a ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) CR.zero
        rw [CR.sub_def, CR.zero_add, CR.sub_def, ckh_cr_neg_zero, CR.add_zero])
  htpy_succ := fun k x =>
    match k with
    | 0 =>
      fin2_cases
        (by
          change CR.sub (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) (x ⟨0, Nat.succ_pos 1⟩) =
                 CR.add (CR.mul (CR.add CR.one CR.one) CR.zero)
                   (CR.neg (CR.sub (x ⟨0, Nat.succ_pos 1⟩) (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)))
          rw [ckh_cr_mul_zero, CR.zero_add, ckh_cr_neg_sub])
        (by
          change CR.sub (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)
                   (x ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) =
                 CR.add (CR.mul (CR.add CR.one CR.one) CR.zero) CR.zero
          rw [ckh_cr_sub_self, ckh_cr_mul_zero, CR.add_zero])
    | 1 => fun i => by
      have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
        cases Nat.eq_zero_or_pos i.val with
        | inl h0 => exact h0
        | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
      rw [hi0]
      change CR.sub (x ⟨0, Nat.succ_pos 0⟩) (x ⟨0, Nat.succ_pos 0⟩) = CR.add CR.zero CR.zero
      rw [ckh_cr_sub_self, CR.add_zero]
    | _ + 2 => fun i => nomatch i

def rp2RingSubdivHomotopyEquiv {R : Type u} (CR : m177_CommRingCore R) :
    RingChainHomotopyEquiv CR (rp2RingCwChainComplex CR) (rp2RingSubdivChainComplex CR) where
  toMap      := rp2RingSubdivMap CR
  invMap     := rp2RingCollapseMap CR
  left_htpy  := rp2RingLeftHomotopy CR
  right_htpy := rp2RingRightHomotopy CR

/-- Genuine **2-step** round-trip subdivision-and-collapse tower
    $C(\mathbb{RP}^2; \mathbb{Z}) \to C(\widetilde{\mathbb{RP}}^2; \mathbb{Z}) \to C(\mathbb{RP}^2; \mathbb{Z})$. -/
def rp2IntRoundTripTower :
    RingChainEquivTower cwIntCommRingCore
      (rp2RingCwChainComplex cwIntCommRingCore)
      (rp2RingCwChainComplex cwIntCommRingCore) :=
  RingChainEquivTower.step (rp2RingSubdivHomotopyEquiv cwIntCommRingCore)
    (RingChainEquivTower.step (rp2RingSubdivHomotopyEquiv cwIntCommRingCore).symm
      (RingChainEquivTower.refl (rp2RingCwChainComplex cwIntCommRingCore)))

private theorem int_ne_two_mul (k : Int) : (1 : Int) ≠ 2 * k := by
  cases k with
  | ofNat n =>
    intro h
    have hn : (1 : Nat) = 2 * n := Int.ofNat.inj h
    have hOdd : ∀ m : Nat, (1 : Nat) ≠ 2 * m := by
      intro m
      cases m with
      | zero => exact fun he => Nat.noConfusion he
      | succ m =>
        intro he
        have h2 : Nat.succ 0 = Nat.succ (Nat.succ (2 * m)) := by
          change 1 = 2 * m + 2 at he
          exact he
        exact Nat.noConfusion (Nat.succ.inj h2)
    exact hOdd n hn
  | negSucc n =>
    intro h
    exact Int.noConfusion h

/-- **Concrete `Int` $\mathbb{RP}^2$ Integral Homology & Order-2 Torsion Theorem (`H4`, `H8`)**:
    Over `cwIntCommRingCore` (characteristic 0, `2` NOT invertible):
    1. **$H_0(\widetilde{\mathbb{RP}}^2; \mathbb{Z}) \cong \mathbb{Z}$**: `z1 ~_0 z2` iff vertex sums match,
       and unit 0-chain `(1, 0)` is NOT null-homologous;
    2. **$H_1(\mathbb{RP}^2; \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$**: generator `γ = 1` is a 1-cycle,
       `2γ` is null-homologous, AND `¬ RingHomologousSucc _ 0 γ 0` (torsion does NOT collapse!);
    3. **Subdivision preserves torsion**: `ι(γ)` is a 1-cycle on $\widetilde{\mathbb{RP}}^2$, `2 ι(γ) ~_1 0`,
       AND `¬ RingHomologousSucc _ 0 (ι(γ)) 0`;
    4. **$H_2(\mathbb{RP}^2; \mathbb{Z}) = 0$**: every 2-cycle is identically `0`;
    5. `rp2IntRoundTripTower` satisfies full bidirectional homology bijectivity across all degrees. -/
theorem rp2SubdividedTower_int_torsion_and_h0_verified :
    let CR := cwIntCommRingCore
    let C := rp2RingCwChainComplex CR
    let D := rp2RingSubdivChainComplex CR
    let γ : Fin (C.dim 1) → Int := fun _ => 1
    let ιγ : Fin (D.dim 1) → Int := (rp2RingSubdivMap CR).f 1 γ
    let v0 : Fin (D.dim 0) → Int := fun i => if i.val == 0 then 1 else 0
    (∀ z1 z2 : Fin (D.dim 0) → Int,
      RingHomologous0 CR D z1 z2 ↔
        z1 ⟨0, Nat.succ_pos 1⟩ + z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ =
        z2 ⟨0, Nat.succ_pos 1⟩ + z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) ∧
    (¬ RingHomologous0 CR D v0 (ringVecZero CR)) ∧
    (RingIsCycleSucc CR C 0 γ ∧
     RingHomologousSucc CR C 0 (ringVecAdd CR γ γ) (ringVecZero CR) ∧
     ¬ RingHomologousSucc CR C 0 γ (ringVecZero CR)) ∧
    (RingIsCycleSucc CR D 0 ιγ ∧
     RingHomologousSucc CR D 0 (ringVecAdd CR ιγ ιγ) (ringVecZero CR) ∧
     ¬ RingHomologousSucc CR D 0 ιγ (ringVecZero CR)) ∧
    (∀ z : Fin (C.dim 2) → Int, RingIsCycleSucc CR C 1 z → VecEq z (ringVecZero CR)) ∧
    (∀ (k : Nat) (z1 z2 : Fin (C.dim (k + 1)) → Int),
      RingHomologousSucc CR C k z1 z2 →
        RingHomologousSucc CR C k (rp2IntRoundTripTower.forwardMap.f (k + 1) z1)
          (rp2IntRoundTripTower.forwardMap.f (k + 1) z2)) := by
  let CR := cwIntCommRingCore
  let C := rp2RingCwChainComplex CR
  let D := rp2RingSubdivChainComplex CR
  let γ : Fin (C.dim 1) → Int := fun _ => 1
  let ιγ : Fin (D.dim 1) → Int := (rp2RingSubdivMap CR).f 1 γ
  let v0 : Fin (D.dim 0) → Int := fun i => if i.val == 0 then 1 else 0
  have hH0Iff : ∀ z1 z2 : Fin (D.dim 0) → Int,
      RingHomologous0 CR D z1 z2 ↔
        z1 ⟨0, Nat.succ_pos 1⟩ + z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ =
        z2 ⟨0, Nat.succ_pos 1⟩ + z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ := by
    intro z1 z2
    refine Iff.intro ?_ ?_
    · intro ⟨b, hb⟩
      have h0 : z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩ =
          b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - b ⟨0, Nat.succ_pos 1⟩ :=
        hb ⟨0, Nat.succ_pos 1⟩
      have h1 : z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ =
          b ⟨0, Nat.succ_pos 1⟩ - b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ :=
        hb ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
      have hSum : (z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩) +
                  (z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) = 0 := by
        rw [h0, h1]
        have he := ckh_cr_sub_add_sub CR (b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)
          (b ⟨0, Nat.succ_pos 1⟩) (b ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)
        rw [ckh_cr_sub_self] at he
        exact he
      have hSub0 : (z1 ⟨0, Nat.succ_pos 1⟩ + z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) -
                   (z2 ⟨0, Nat.succ_pos 1⟩ + z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) = 0 := by
        have he := ckh_cr_sub_add_sub_comm CR (z1 ⟨0, Nat.succ_pos 1⟩) (z2 ⟨0, Nat.succ_pos 1⟩)
          (z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) (z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)
        exact he.symm.trans hSum
      have hSubEq : ∀ a b : Int, a - b = 0 → a = b := fun a b hab =>
        calc a = a + ((-b) + b) := by rw [cwInt_add_left_neg, Int.add_zero]
          _ = (a + (-b)) + b := (cwInt_add_assoc a (-b) b).symm
          _ = (a - b) + b := by rw [← @Int.sub_eq_add_neg a b]
          _ = 0 + b := by rw [hab]
          _ = b := cwInt_zero_add b
      exact hSubEq _ _ hSub0
    · intro hSum
      refine ⟨fun j => if j.val == 0 then 0 else z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩, ?_⟩
      exact fin2_cases
        (by
          change z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩ =
            (z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩) - 0
          rw [@Int.sub_eq_add_neg _ 0]
          exact (Int.add_zero _).symm)
        (by
          change z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ =
            0 - (z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩)
          have hSub0 : (z1 ⟨0, Nat.succ_pos 1⟩ + z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) -
                       (z2 ⟨0, Nat.succ_pos 1⟩ + z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) = 0 := by
            rw [hSum]; exact ckh_cr_sub_self CR _
          have hAdd0 : (z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩) +
                       (z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩) = 0 :=
            (ckh_cr_sub_add_sub_comm CR _ _ _ _).trans hSub0
          rw [@Int.sub_eq_add_neg 0, cwInt_zero_add]
          have hEq : z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ =
              -(z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩) := by
            calc z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩
                = (-(z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩)) +
                  ((z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩) +
                   (z1 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩ - z2 ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩)) := by
                    rw [← cwInt_add_assoc, cwInt_add_left_neg, cwInt_zero_add]
              _ = -(z1 ⟨0, Nat.succ_pos 1⟩ - z2 ⟨0, Nat.succ_pos 1⟩) := by
                    rw [hAdd0, Int.add_zero]
          exact hEq)
  have hV0NotNull : ¬ RingHomologous0 CR D v0 (ringVecZero CR) := by
    intro h
    have hEq := (hH0Iff v0 (ringVecZero CR)).mp h
    change (1 : Int) = 0 at hEq
    exact Nat.noConfusion (Int.ofNat.inj hEq)
  have hGammaCyc : RingIsCycleSucc CR C 0 γ := fun _ => rfl
  have hTwoGammaNull : RingHomologousSucc CR C 0 (ringVecAdd CR γ γ) (ringVecZero CR) :=
    ⟨fun _ => 1, fun _ => rfl⟩
  have hGammaNotNull : ¬ RingHomologousSucc CR C 0 γ (ringVecZero CR) := by
    intro ⟨b, hb⟩
    have h0 := hb ⟨0, Nat.succ_pos 0⟩
    change (1 : Int) - 0 = (1 + 1) * b ⟨0, Nat.succ_pos 0⟩ at h0
    rw [show (1 : Int) - 0 = 1 from rfl] at h0
    exact int_ne_two_mul (b ⟨0, Nat.succ_pos 0⟩) h0
  have hIGammaCyc : RingIsCycleSucc CR D 0 ιγ :=
    ringChainMap_preserves_cycleSucc (rp2RingSubdivMap CR) 0 hGammaCyc
  have hTwoIGammaNull : RingHomologousSucc CR D 0 (ringVecAdd CR ιγ ιγ) (ringVecZero CR) :=
    ⟨fun _ => 1, fun _ => rfl⟩
  have hIGammaNotNull : ¬ RingHomologousSucc CR D 0 ιγ (ringVecZero CR) := by
    intro h
    have hCol := ringChainMap_respects_homologousSucc (rp2RingCollapseMap CR) 0 h
    obtain ⟨b, hb⟩ := hCol
    have h0 := hb ⟨0, Nat.succ_pos 0⟩
    change (1 : Int) - 0 = (1 + 1) * b ⟨0, Nat.succ_pos 0⟩ at h0
    rw [show (1 : Int) - 0 = 1 from rfl] at h0
    exact int_ne_two_mul (b ⟨0, Nat.succ_pos 0⟩) h0
  have hH2Zero : ∀ z : Fin (C.dim 2) → Int, RingIsCycleSucc CR C 1 z → VecEq z (ringVecZero CR) := by
    intro z hz i
    have hi0 : i = ⟨0, Nat.succ_pos 0⟩ := fin_eq_of_val_eq (by
      cases Nat.eq_zero_or_pos i.val with
      | inl h0 => exact h0
      | inr hpos => exact False.elim (Nat.not_le_of_gt i.isLt (Nat.succ_le_of_lt hpos)))
    rw [hi0]
    have h2z : (2 : Int) * z ⟨0, Nat.succ_pos 0⟩ = 0 := hz ⟨0, Nat.succ_pos 0⟩
    cases hzv : z ⟨0, Nat.succ_pos 0⟩ with
    | ofNat m =>
      rw [hzv] at h2z
      have hm : 2 * m = 0 := Int.ofNat.inj h2z
      cases m with
      | zero => rfl
      | succ m' =>
        have hBad : Nat.succ (Nat.succ (2 * m')) = 0 := by
          change 2 * m' + 2 = 0 at hm
          exact hm
        exact Nat.noConfusion hBad
    | negSucc m =>
      rw [hzv] at h2z
      exact Int.noConfusion h2z
  have hTower := ringChainEquivTower_induces_full_homology_bijection rp2IntRoundTripTower
  exact ⟨hH0Iff, hV0NotNull,
         ⟨hGammaCyc, hTwoGammaNull, hGammaNotNull⟩,
         ⟨hIGammaCyc, hTwoIGammaNull, hIGammaNotNull⟩,
         hH2Zero,
         hTower.2.2.2.2.1⟩

/-! ## Part 7: Graph-Theoretic Spanning Trees, True Deletion–Contraction & Wheatstone Verification (`H2`, `H3`) -/

/-- Exact number of enabled edges (`m e = true`) in a boolean mask `m : Fin E → Bool`. -/
def maskEdgeCount : (E : Nat) → (Fin E → Bool) → Nat
  | 0, _ => 0
  | E + 1, m =>
    maskEdgeCount E (fun i => m (castSuccFin i)) + (if m (lastFin E) then 1 else 0)

private theorem maskEdgeCount_congr :
    ∀ (E : Nat) {m1 m2 : Fin E → Bool}, (∀ e : Fin E, m1 e = m2 e) →
      maskEdgeCount E m1 = maskEdgeCount E m2
  | 0, _, _, _ => rfl
  | E + 1, m1, m2, h => by
    unfold maskEdgeCount
    rw [maskEdgeCount_congr E (fun i => h (castSuccFin i)), h (lastFin E)]

private theorem maskEdgeCount_extend_false {E : Nat} (m : Fin E → Bool) :
    maskEdgeCount (E + 1) (extendMask m false) = maskEdgeCount E m := by
  change maskEdgeCount E (fun i => extendMask m false (castSuccFin i)) +
      (if extendMask m false (lastFin E) then 1 else 0) = maskEdgeCount E m
  rw [maskEdgeCount_congr E (fun i => extendMask_castSucc m false i), extendMask_last,
      if_neg Bool.false_ne_true, Nat.add_zero]

private theorem maskEdgeCount_extend_true {E : Nat} (m : Fin E → Bool) :
    maskEdgeCount (E + 1) (extendMask m true) = maskEdgeCount E m + 1 := by
  change maskEdgeCount E (fun i => extendMask m true (castSuccFin i)) +
      (if extendMask m true (lastFin E) then 1 else 0) = maskEdgeCount E m + 1
  rw [maskEdgeCount_congr E (fun i => extendMask_castSucc m true i), extendMask_last,
      if_pos rfl]

/-- Decidable existential quantifier over `Fin k`. -/
def finAny : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, p => finAny k (fun i => p (castSuccFin i)) || p (lastFin k)

/-- Decidable universal quantifier over `Fin k`. -/
def finAll : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => finAll k (fun i => p (castSuccFin i)) && p (lastFin k)

/-- Count of indices `i : Fin k` with `p i = true`. -/
def finCountBool : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, p => finCountBool k (fun i => p (castSuccFin i)) + (if p (lastFin k) then 1 else 0)

private theorem finAny_true_iff :
    ∀ (k : Nat) (p : Fin k → Bool), finAny k p = true ↔ ∃ i : Fin k, p i = true
  | 0, _ => Iff.intro (fun h => Bool.noConfusion h) (fun ⟨i, _⟩ => nomatch i)
  | k + 1, p => by
    unfold finAny
    refine Iff.intro ?_ ?_
    · intro h
      cases hb : finAny k (fun i => p (castSuccFin i)) with
      | true =>
        obtain ⟨i, hi⟩ := (finAny_true_iff k (fun i => p (castSuccFin i))).mp hb
        exact ⟨castSuccFin i, hi⟩
      | false =>
        rw [hb, Bool.false_or] at h
        exact ⟨lastFin k, h⟩
    · intro ⟨i, hi⟩
      rcases lt_or_eq_of_lt_succ i.isLt with hlt | heq
      · have hmem : finAny k (fun j => p (castSuccFin j)) = true :=
          (finAny_true_iff k (fun j => p (castSuccFin j))).mpr ⟨⟨i.val, hlt⟩, by
            have he : castSuccFin (⟨i.val, hlt⟩ : Fin k) = i := fin_eq_of_val_eq rfl
            rw [he]; exact hi⟩
        rw [hmem]; rfl
      · have he : i = lastFin k := fin_eq_of_val_eq heq
        rw [he] at hi
        rw [hi, Bool.or_true]

private theorem finAll_true_iff :
    ∀ (k : Nat) (p : Fin k → Bool), finAll k p = true ↔ ∀ i : Fin k, p i = true
  | 0, _ => Iff.intro (fun _ i => nomatch i) (fun _ => rfl)
  | k + 1, p => by
    unfold finAll
    refine Iff.intro ?_ ?_
    · intro h i
      have h1 : finAll k (fun j => p (castSuccFin j)) = true := by
        cases hb : finAll k (fun j => p (castSuccFin j)) with
        | true => rfl
        | false => rw [hb, Bool.false_and] at h; exact Bool.noConfusion h
      have h2 : p (lastFin k) = true := by
        rw [h1, Bool.true_and] at h; exact h
      rcases lt_or_eq_of_lt_succ i.isLt with hlt | heq
      · have hi := (finAll_true_iff k (fun j => p (castSuccFin j))).mp h1 ⟨i.val, hlt⟩
        have he : castSuccFin (⟨i.val, hlt⟩ : Fin k) = i := fin_eq_of_val_eq rfl
        rw [he] at hi; exact hi
      · have he : i = lastFin k := fin_eq_of_val_eq heq
        rw [he]; exact h2
    · intro h
      rw [(finAll_true_iff k (fun j => p (castSuccFin j))).mpr (fun j => h (castSuccFin j)),
          h (lastFin k)]
      rfl

private theorem finCountBool_le_len :
    ∀ (k : Nat) (p : Fin k → Bool), finCountBool k p ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, p => by
    unfold finCountBool
    have ih := finCountBool_le_len k (fun i => p (castSuccFin i))
    cases p (lastFin k)
    · exact Nat.le_trans ih (Nat.le_succ k)
    · exact Nat.succ_le_succ ih

private theorem finCountBool_mono :
    ∀ (k : Nat) {p q : Fin k → Bool},
      (∀ i : Fin k, p i = true → q i = true) →
      finCountBool k p ≤ finCountBool k q
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, p, q, h => by
    unfold finCountBool
    have ih := finCountBool_mono k (fun i => h (castSuccFin i))
    have hLast := h (lastFin k)
    cases hp : p (lastFin k) with
    | false =>
      cases q (lastFin k)
      · exact ih
      · exact Nat.le_trans ih (Nat.le_succ _)
    | true =>
      rw [hLast hp]
      exact Nat.succ_le_succ ih

private theorem finCountBool_lt_of_strict :
    ∀ (k : Nat) {p q : Fin k → Bool},
      (∀ i : Fin k, p i = true → q i = true) →
      (∃ i : Fin k, p i = false ∧ q i = true) →
      finCountBool k p < finCountBool k q
  | 0, _, _, _, ⟨i, _⟩ => nomatch i
  | k + 1, p, q, hMono, ⟨i, hpf, hqt⟩ => by
    unfold finCountBool
    have ihMono := finCountBool_mono k (fun j => hMono (castSuccFin j))
    rcases lt_or_eq_of_lt_succ i.isLt with hlt | heq
    · have ihLt : finCountBool k (fun j => p (castSuccFin j)) <
          finCountBool k (fun j => q (castSuccFin j)) :=
        finCountBool_lt_of_strict k (fun j => hMono (castSuccFin j))
          ⟨⟨i.val, hlt⟩, by
            have he : castSuccFin (⟨i.val, hlt⟩ : Fin k) = i := fin_eq_of_val_eq rfl
            rw [he]; exact ⟨hpf, hqt⟩⟩
      cases hp : p (lastFin k) with
      | false =>
        cases q (lastFin k)
        · exact ihLt
        · exact Nat.lt_of_lt_of_le ihLt (Nat.le_succ _)
      | true =>
        rw [hMono (lastFin k) hp]
        exact Nat.succ_lt_succ ihLt
    · have he : i = lastFin k := fin_eq_of_val_eq heq
      rw [he] at hpf hqt
      rw [hpf, hqt]
      exact Nat.succ_le_succ ihMono

private theorem finCountBool_eq_imp_same :
    ∀ (k : Nat) {p q : Fin k → Bool},
      (∀ i : Fin k, p i = true → q i = true) →
      finCountBool k p = finCountBool k q →
      ∀ i : Fin k, q i = true → p i = true
  | 0, _, _, _, _, i, _ => nomatch i
  | k + 1, p, q, hMono, hEq, i, hqi => by
    cases hpi : p i with
    | true => rfl
    | false =>
      have hlt := finCountBool_lt_of_strict (k + 1) hMono ⟨i, hpi, hqi⟩
      rw [hEq] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)

private theorem finCountBool_congr :
    ∀ (k : Nat) {p q : Fin k → Bool}, (∀ i : Fin k, p i = q i) →
      finCountBool k p = finCountBool k q
  | 0, _, _, _ => rfl
  | k + 1, p, q, h => by
    unfold finCountBool
    rw [finCountBool_congr k (fun i => h (castSuccFin i)), h (lastFin k)]

/-- One BFS-style reachability expansion step along `m`-enabled undirected edges of `G`. -/
def maskReachStep {V E : Nat} (G : CircuitGraph V E) (m : Fin E → Bool)
    (reached : Fin V → Bool) (v : Fin V) : Bool :=
  reached v || finAny E (fun e =>
    m e && (((G.src e).val == v.val && reached (G.dst e)) ||
            ((G.dst e).val == v.val && reached (G.src e))))

/-- Iterated reachability expansion for `steps` rounds. -/
def maskReachIter {V E : Nat} (G : CircuitGraph V E) (m : Fin E → Bool) :
    Nat → (Fin V → Bool) → (Fin V → Bool)
  | 0, r => r
  | s + 1, r => maskReachIter G m s (maskReachStep G m r)

/-- Ground indicator vector for `Fin (n + 1)`: true iff `v = lastFin n`. -/
def isGroundVec (n : Nat) (v : Fin (n + 1)) : Bool := v.val == n

/-- Boolean check that every vertex of `G` is connected to ground `lastFin n` via `m`-enabled edges. -/
def maskReachesAllGround {n E : Nat} (G : CircuitGraph (n + 1) E) (m : Fin E → Bool) : Bool :=
  finAll (n + 1) (maskReachIter G m (n + 1) (isGroundVec n))

/-- **True Graph-Theoretic Spanning-Tree Predicate (`H2`)**:
    A boolean edge subset `m : Fin E → Bool` is a spanning tree of `G : CircuitGraph (n + 1) E`
    iff it selects exactly `n = |V| - 1` edges AND reaches every vertex from ground `lastFin n`. -/
def isGraphSpanningTree {n E : Nat} (G : CircuitGraph (n + 1) E) (m : Fin E → Bool) : Bool :=
  (maskEdgeCount E m == n) && maskReachesAllGround G m

/-- Inductive undirected connectivity to ground `lastFin n` along `m`-enabled edges of `G`. -/
inductive MaskConnectedToGround {n E : Nat} (G : CircuitGraph (n + 1) E) (m : Fin E → Bool) :
    Fin (n + 1) → Prop where
  | at_ground : MaskConnectedToGround G m (lastFin n)
  | step_fwd (e : Fin E) (hm : m e = true)
      (h : MaskConnectedToGround G m (G.dst e)) : MaskConnectedToGround G m (G.src e)
  | step_bwd (e : Fin E) (hm : m e = true)
      (h : MaskConnectedToGround G m (G.src e)) : MaskConnectedToGround G m (G.dst e)

private theorem nat_beq_true_iff (a b : Nat) : (a == b) = true ↔ a = b := by
  change decide (a = b) = true ↔ a = b
  unfold decide
  cases h : instDecidableEqNat a b with
  | isTrue heq => exact Iff.intro (fun _ => heq) (fun _ => rfl)
  | isFalse hne => exact Iff.intro (fun hB => Bool.noConfusion hB) (fun heq => False.elim (hne heq))

private theorem maskReachStep_mono {V E : Nat} (G : CircuitGraph V E) (m : Fin E → Bool)
    (r : Fin V → Bool) (v : Fin V) (h : r v = true) :
    maskReachStep G m r v = true := by
  unfold maskReachStep; rw [h]; rfl

private theorem maskReachStep_adj_src {V E : Nat} (G : CircuitGraph V E) (m : Fin E → Bool)
    (r : Fin V → Bool) (e : Fin E) (hm : m e = true) (hr : r (G.dst e) = true) :
    maskReachStep G m r (G.src e) = true := by
  unfold maskReachStep
  have hBeq : ((G.src e).val == (G.src e).val) = true := (nat_beq_true_iff _ _).mpr rfl
  have hAny : finAny E (fun e' =>
      m e' && (((G.src e').val == (G.src e).val && r (G.dst e')) ||
               ((G.dst e').val == (G.src e).val && r (G.src e')))) = true :=
    (finAny_true_iff E _).mpr ⟨e, by rw [hm, hr, hBeq]; rfl⟩
  rw [hAny, Bool.or_true]

private theorem maskReachStep_adj_dst {V E : Nat} (G : CircuitGraph V E) (m : Fin E → Bool)
    (r : Fin V → Bool) (e : Fin E) (hm : m e = true) (hr : r (G.src e) = true) :
    maskReachStep G m r (G.dst e) = true := by
  unfold maskReachStep
  have hBeq : ((G.dst e).val == (G.dst e).val) = true := (nat_beq_true_iff _ _).mpr rfl
  have hAny : finAny E (fun e' =>
      m e' && (((G.src e').val == (G.dst e).val && r (G.dst e')) ||
               ((G.dst e').val == (G.dst e).val && r (G.src e')))) = true :=
    (finAny_true_iff E _).mpr ⟨e, by rw [hm, hr, hBeq, Bool.true_and, Bool.true_and, Bool.or_true]⟩
  rw [hAny, Bool.or_true]

private theorem maskReachIter_succ_eq_step {V E : Nat} (G : CircuitGraph V E) (m : Fin E → Bool) :
    ∀ (s : Nat) (r : Fin V → Bool),
      maskReachIter G m (s + 1) r = maskReachStep G m (maskReachIter G m s r)
  | 0, _ => rfl
  | s + 1, r => by
    change maskReachIter G m (s + 1) (maskReachStep G m r) =
           maskReachStep G m (maskReachIter G m s (maskReachStep G m r))
    exact maskReachIter_succ_eq_step G m s (maskReachStep G m r)

private theorem maskReachIter_sound {n E : Nat} (G : CircuitGraph (n + 1) E) (m : Fin E → Bool) :
    ∀ (s : Nat) (v : Fin (n + 1)),
      maskReachIter G m s (isGroundVec n) v = true → MaskConnectedToGround G m v
  | 0, v, hv => by
    have heq : v.val = n := (nat_beq_true_iff v.val n).mp hv
    have hvEq : v = lastFin n := fin_eq_of_val_eq heq
    rw [hvEq]; exact MaskConnectedToGround.at_ground
  | s + 1, v, hv => by
    rw [maskReachIter_succ_eq_step] at hv
    unfold maskReachStep at hv
    cases hb : maskReachIter G m s (isGroundVec n) v with
    | true => exact maskReachIter_sound G m s v hb
    | false =>
      rw [hb, Bool.false_or] at hv
      obtain ⟨e, he⟩ := (finAny_true_iff E _).mp hv
      cases hm : m e with
      | false => rw [hm, Bool.false_and] at he; exact Bool.noConfusion he
      | true =>
        rw [hm, Bool.true_and] at he
        cases hs : ((G.src e).val == v.val) && maskReachIter G m s (isGroundVec n) (G.dst e) with
        | true =>
          cases hsv : (G.src e).val == v.val with
          | false => rw [hsv, Bool.false_and] at hs; exact Bool.noConfusion hs
          | true =>
            rw [hsv, Bool.true_and] at hs
            have hEq : G.src e = v := fin_eq_of_val_eq ((nat_beq_true_iff _ _).mp hsv)
            rw [← hEq]
            exact MaskConnectedToGround.step_fwd e hm (maskReachIter_sound G m s (G.dst e) hs)
        | false =>
          rw [hs, Bool.false_or] at he
          cases hdv : (G.dst e).val == v.val with
          | false => rw [hdv, Bool.false_and] at he; exact Bool.noConfusion he
          | true =>
            rw [hdv, Bool.true_and] at he
            have hEq : G.dst e = v := fin_eq_of_val_eq ((nat_beq_true_iff _ _).mp hdv)
            rw [← hEq]
            exact MaskConnectedToGround.step_bwd e hm (maskReachIter_sound G m s (G.src e) he)

private theorem maskReachIter_fixed_of_eq_count {V E : Nat} (G : CircuitGraph V E)
    (m : Fin E → Bool) :
    ∀ (s : Nat) (r : Fin V → Bool),
      (∀ v : Fin V, maskReachStep G m r v = true → r v = true) →
      ∀ v : Fin V, maskReachIter G m s r v = true → r v = true
  | 0, _, _, _, h => h
  | s + 1, r, hFix, v, h => by
    have hEq : ∀ u : Fin V, maskReachStep G m r u = r u := fun u => by
      cases hs : maskReachStep G m r u with
      | true => exact (hFix u hs).symm
      | false =>
        cases hr : r u with
        | false => rfl
        | true => rw [maskReachStep_mono G m r u hr] at hs; exact Bool.noConfusion hs
    have hStepEq : ∀ u : Fin V, maskReachIter G m s (maskReachStep G m r) u =
        maskReachIter G m s r u := fun u => by
      have hGen : ∀ (t : Nat) (r1 r2 : Fin V → Bool), (∀ x, r1 x = r2 x) →
          ∀ x, maskReachIter G m t r1 x = maskReachIter G m t r2 x := by
        intro t
        induction t with
        | zero => intro r1 r2 heq x; exact heq x
        | succ t ih =>
          intro r1 r2 heq x
          apply ih (maskReachStep G m r1) (maskReachStep G m r2)
          intro y
          unfold maskReachStep
          rw [heq y]
          have hAny : finAny E (fun e => m e && (((G.src e).val == y.val && r1 (G.dst e)) ||
              ((G.dst e).val == y.val && r1 (G.src e)))) =
            finAny E (fun e => m e && (((G.src e).val == y.val && r2 (G.dst e)) ||
              ((G.dst e).val == y.val && r2 (G.src e)))) := by
            have hCongr : ∀ (k : Nat) (p q : Fin k → Bool), (∀ i, p i = q i) →
                finAny k p = finAny k q := by
              intro k
              induction k with
              | zero => intro _ _ _; rfl
              | succ k ihk =>
                intro p q hpq; unfold finAny
                rw [ihk _ _ (fun i => hpq (castSuccFin i)), hpq (lastFin k)]
            exact hCongr E _ _ (fun e => by rw [heq (G.dst e), heq (G.src e)])
          rw [hAny]
      exact hGen s (maskReachStep G m r) r hEq u
    have h' : maskReachIter G m s r v = true := by
      rw [← hStepEq v]; exact h
    exact maskReachIter_fixed_of_eq_count G m s r hFix v h'

private theorem maskReachIter_exists_fixed {n E : Nat} (G : CircuitGraph (n + 1) E)
    (m : Fin E → Bool) :
    ∀ (k : Nat) (r : Fin (n + 1) → Bool),
      n + 1 - finCountBool (n + 1) r ≤ k →
      ∃ s : Nat, s ≤ k ∧
        ∀ v : Fin (n + 1),
          maskReachStep G m (maskReachIter G m s r) v = true →
          maskReachIter G m s r v = true
  | 0, r, hk => by
    have hFull : finCountBool (n + 1) r = n + 1 := by
      have hle := finCountBool_le_len (n + 1) r
      exact Nat.le_antisymm hle (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hk))
    refine ⟨0, Nat.le_refl 0, ?_⟩
    have hEqCnt : finCountBool (n + 1) r = finCountBool (n + 1) (maskReachStep G m r) := by
      have hMono := finCountBool_mono (n + 1) (maskReachStep_mono G m r)
      have hle2 := finCountBool_le_len (n + 1) (maskReachStep G m r)
      exact Nat.le_antisymm hMono (by rw [hFull]; exact hle2)
    exact finCountBool_eq_imp_same (n + 1) (maskReachStep_mono G m r) hEqCnt
  | k + 1, r, hk => by
    cases hDec : (finCountBool (n + 1) r == finCountBool (n + 1) (maskReachStep G m r)) with
    | true =>
      have hEqCnt := (nat_beq_true_iff _ _).mp hDec
      exact ⟨0, Nat.zero_le _, finCountBool_eq_imp_same (n + 1) (maskReachStep_mono G m r) hEqCnt⟩
    | false =>
      have hMono := finCountBool_mono (n + 1) (maskReachStep_mono G m r)
      have hLt : finCountBool (n + 1) r < finCountBool (n + 1) (maskReachStep G m r) :=
        Nat.lt_of_le_of_ne hMono (fun he => by
          rw [he] at hDec
          have ht : (finCountBool (n + 1) (maskReachStep G m r) ==
              finCountBool (n + 1) (maskReachStep G m r)) = true :=
            (nat_beq_true_iff _ _).mpr rfl
          rw [ht] at hDec; exact Bool.noConfusion hDec)
      have hk' : n + 1 - finCountBool (n + 1) (maskReachStep G m r) ≤ k := by
        have hSub : n + 1 - finCountBool (n + 1) (maskReachStep G m r) <
            n + 1 - finCountBool (n + 1) r :=
          cwNat_sub_lt_sub_left (Nat.lt_of_lt_of_le hLt (finCountBool_le_len (n + 1) _)) hLt
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hSub hk)
      obtain ⟨s, hs, hFix⟩ := maskReachIter_exists_fixed G m k (maskReachStep G m r) hk'
      exact ⟨s + 1, Nat.succ_le_succ hs, hFix⟩

private theorem maskReachIter_complete {n E : Nat} (G : CircuitGraph (n + 1) E)
    (m : Fin E → Bool) (v : Fin (n + 1)) (h : MaskConnectedToGround G m v) :
    maskReachIter G m (n + 1) (isGroundVec n) v = true := by
  have h1 : n + 1 - finCountBool (n + 1) (isGroundVec n) ≤ n + 1 := Nat.sub_le _ _
  obtain ⟨s, hs, hFix⟩ := maskReachIter_exists_fixed G m (n + 1) (isGroundVec n) h1
  have hMonoIter : ∀ (t : Nat) (r : Fin (n + 1) → Bool) (x : Fin (n + 1)),
      r x = true → maskReachIter G m t r x = true := by
    intro t
    induction t with
    | zero => intro _ _ hx; exact hx
    | succ t ih =>
      intro r x hx
      exact ih (maskReachStep G m r) x (maskReachStep_mono G m r x hx)
  have hGround : maskReachIter G m s (isGroundVec n) (lastFin n) = true :=
    hMonoIter s (isGroundVec n) (lastFin n) ((nat_beq_true_iff n n).mpr rfl)
  have hConnInS : ∀ u, MaskConnectedToGround G m u →
      maskReachIter G m s (isGroundVec n) u = true := by
    intro u hu
    induction hu with
    | at_ground => exact hGround
    | step_fwd e hm _ ih => exact hFix (G.src e) (maskReachStep_adj_src G m _ e hm ih)
    | step_bwd e hm _ ih => exact hFix (G.dst e) (maskReachStep_adj_dst G m _ e hm ih)
  have hInS := hConnInS v h
  have hSplit : ∀ (a b : Nat) (r : Fin (n + 1) → Bool),
      maskReachIter G m (a + b) r = maskReachIter G m b (maskReachIter G m a r) := by
    intro a
    induction a with
    | zero => intro b r; rw [Nat.zero_add]; rfl
    | succ a ih =>
      intro b r
      rw [Nat.succ_add]
      change maskReachIter G m (a + b) (maskReachStep G m r) =
             maskReachIter G m b (maskReachIter G m a (maskReachStep G m r))
      exact ih b (maskReachStep G m r)
  have hDiff : s + (n + 1 - s) = n + 1 := cwNat_add_sub_cancel' hs
  have hRes := hMonoIter (n + 1 - s) (maskReachIter G m s (isGroundVec n)) v hInS
  rw [← hSplit s (n + 1 - s) (isGroundVec n), hDiff] at hRes
  exact hRes

private theorem maskReachesAllGround_iff {n E : Nat} (G : CircuitGraph (n + 1) E)
    (m : Fin E → Bool) :
    maskReachesAllGround G m = true ↔ ∀ v : Fin (n + 1), MaskConnectedToGround G m v :=
  (finAll_true_iff (n + 1) (maskReachIter G m (n + 1) (isGroundVec n))).trans
    (Iff.intro (fun h v => maskReachIter_sound G m (n + 1) v (h v))
               (fun h v => maskReachIter_complete G m v (h v)))

/-- Edge deletion: drop the last edge `lastFin E` from `G`. -/
def deleteLastEdge {V E : Nat} (G : CircuitGraph V (E + 1)) : CircuitGraph V E where
  src := fun e => G.src (castSuccFin e)
  dst := fun e => G.dst (castSuccFin e)

private theorem maskConnected_extend_false_iff {n E : Nat} (G : CircuitGraph (n + 1) (E + 1))
    (m : Fin E → Bool) (v : Fin (n + 1)) :
    MaskConnectedToGround G (extendMask m false) v ↔
      MaskConnectedToGround (deleteLastEdge G) m v := by
  refine Iff.intro ?_ ?_
  · intro h
    induction h with
    | at_ground => exact MaskConnectedToGround.at_ground
    | step_fwd e hm _ ih =>
      rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
      · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
        have hme : m ⟨e.val, hlt⟩ = true := by
          rw [← extendMask_castSucc m false ⟨e.val, hlt⟩, he]; exact hm
        exact MaskConnectedToGround.step_fwd ⟨e.val, hlt⟩ hme ih
      · have he : e = lastFin E := fin_eq_of_val_eq heq
        rw [he, extendMask_last] at hm; exact Bool.noConfusion hm
    | step_bwd e hm _ ih =>
      rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
      · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
        have hme : m ⟨e.val, hlt⟩ = true := by
          rw [← extendMask_castSucc m false ⟨e.val, hlt⟩, he]; exact hm
        exact MaskConnectedToGround.step_bwd ⟨e.val, hlt⟩ hme ih
      · have he : e = lastFin E := fin_eq_of_val_eq heq
        rw [he, extendMask_last] at hm; exact Bool.noConfusion hm
  · intro h
    induction h with
    | at_ground => exact MaskConnectedToGround.at_ground
    | step_fwd e hm _ ih =>
      have hme : extendMask m false (castSuccFin e) = true := by
        rw [extendMask_castSucc]; exact hm
      exact MaskConnectedToGround.step_fwd (castSuccFin e) hme ih
    | step_bwd e hm _ ih =>
      have hme : extendMask m false (castSuccFin e) = true := by
        rw [extendMask_castSucc]; exact hm
      exact MaskConnectedToGround.step_bwd (castSuccFin e) hme ih

private theorem isGraphSpanningTree_extend_false {n E : Nat} (G : CircuitGraph (n + 1) (E + 1))
    (m : Fin E → Bool) :
    isGraphSpanningTree G (extendMask m false) = isGraphSpanningTree (deleteLastEdge G) m := by
  unfold isGraphSpanningTree
  rw [maskEdgeCount_extend_false]
  have hReach : maskReachesAllGround G (extendMask m false) =
      maskReachesAllGround (deleteLastEdge G) m := by
    cases h1 : maskReachesAllGround G (extendMask m false) with
    | true =>
      have hall := (maskReachesAllGround_iff G (extendMask m false)).mp h1
      exact ((maskReachesAllGround_iff (deleteLastEdge G) m).mpr
        (fun v => (maskConnected_extend_false_iff G m v).mp (hall v))).symm
    | false =>
      cases h2 : maskReachesAllGround (deleteLastEdge G) m with
      | false => rfl
      | true =>
        have hall := (maskReachesAllGround_iff (deleteLastEdge G) m).mp h2
        have ht := (maskReachesAllGround_iff G (extendMask m false)).mpr
          (fun v => (maskConnected_extend_false_iff G m v).mpr (hall v))
        rw [ht] at h1; exact Bool.noConfusion h1
  rw [hReach]

/-- Vertex-merging map removing non-ground vertex `pDrop` and redirecting it to `pKeep`,
    always preserving ground `lastFin (n + 1) ↦ lastFin n`. -/
def contractVertexMap {n : Nat} (pDrop pKeep : Fin (n + 2))
    (hDropLt : pDrop.val < n + 1) (x : Fin (n + 2)) : Fin (n + 1) :=
  if hxLt : x.val < pDrop.val then
    ⟨x.val, Nat.lt_trans hxLt hDropLt⟩
  else if hxEq : x.val = pDrop.val then
    if hkLt : pKeep.val < pDrop.val then
      ⟨pKeep.val, Nat.lt_trans hkLt hDropLt⟩
    else
      ⟨pKeep.val - 1, by
        cases hp : pKeep.val with
        | zero => exact Nat.succ_pos n
        | succ k =>
          have hlt := pKeep.isLt
          rw [hp] at hlt
          exact Nat.lt_of_succ_lt_succ hlt⟩
  else
    have hGt : pDrop.val < x.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hxLt) (fun h => hxEq h.symm)
    ⟨x.val - 1, by
      have hPos : 0 < x.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hGt
      have hSub : x.val - 1 < n + 1 :=
        Nat.lt_of_lt_of_le (Nat.sub_lt hPos (Nat.succ_pos 0)) (Nat.le_of_lt_succ x.isLt)
      exact hSub⟩

private theorem contractVertexMap_ground {n : Nat} (pDrop pKeep : Fin (n + 2))
    (hDropLt : pDrop.val < n + 1) :
    contractVertexMap pDrop pKeep hDropLt (lastFin (n + 1)) = lastFin n := by
  unfold contractVertexMap
  have hNotLt : ¬ (lastFin (n + 1)).val < pDrop.val := Nat.not_lt_of_gt hDropLt
  have hNotEq : (lastFin (n + 1)).val ≠ pDrop.val := Nat.ne_of_gt hDropLt
  rw [dif_neg hNotLt, dif_neg hNotEq]
  exact fin_eq_of_val_eq rfl

private theorem contractVertexMap_pair_eq {n : Nat} (pDrop pKeep : Fin (n + 2))
    (hDiff : pDrop ≠ pKeep) (hDropLt : pDrop.val < n + 1) :
    contractVertexMap pDrop pKeep hDropLt pDrop =
      contractVertexMap pDrop pKeep hDropLt pKeep := by
  unfold contractVertexMap
  rw [dif_neg (Nat.lt_irrefl pDrop.val), dif_pos rfl]
  by_cases hk : pKeep.val < pDrop.val
  · rw [dif_pos hk, dif_pos hk]
  · rw [dif_neg hk, dif_neg hk]
    have hne : pKeep.val ≠ pDrop.val := fun h => hDiff (fin_eq_of_val_eq h.symm)
    rw [dif_neg hne]

private theorem contractVertexMap_eq_iff {n : Nat} (pDrop pKeep : Fin (n + 2))
    (hDiff : pDrop ≠ pKeep) (hDropLt : pDrop.val < n + 1) (x y : Fin (n + 2)) :
    contractVertexMap pDrop pKeep hDropLt x = contractVertexMap pDrop pKeep hDropLt y ↔
      x = y ∨ (x = pDrop ∧ y = pKeep) ∨ (x = pKeep ∧ y = pDrop) := by
  refine Iff.intro ?_ ?_
  · intro h
    have hval := congrArg Fin.val h
    have hCase : ∀ z : Fin (n + 2), z = pDrop ∨ z ≠ pDrop := fun z =>
      if hz : z = pDrop then Or.inl hz else Or.inr hz
    have hNeInj : ∀ a b : Fin (n + 2), a ≠ pDrop → b ≠ pDrop →
        contractVertexMap pDrop pKeep hDropLt a = contractVertexMap pDrop pKeep hDropLt b →
        a = b := by
      intro a b ha hb hab
      have hva := congrArg Fin.val hab
      unfold contractVertexMap at hva
      have hane : a.val ≠ pDrop.val := fun he => ha (fin_eq_of_val_eq he)
      have hbne : b.val ≠ pDrop.val := fun he => hb (fin_eq_of_val_eq he)
      by_cases haLt : a.val < pDrop.val
      · by_cases hbLt : b.val < pDrop.val
        · rw [dif_pos haLt, dif_pos hbLt] at hva; exact fin_eq_of_val_eq hva
        · rw [dif_pos haLt, dif_neg hbLt, dif_neg hbne] at hva
          have hbGt : pDrop.val < b.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hbLt) (fun he => hbne he.symm)
          have hbSub : pDrop.val ≤ b.val - 1 := by
            cases hbval : b.val with
            | zero => rw [hbval] at hbGt; exact False.elim (not_lt_zero hbGt)
            | succ b' => rw [hbval] at hbGt; exact Nat.le_of_lt_succ hbGt
          dsimp only at hva
          rw [← hva] at hbSub
          exact False.elim (Nat.not_lt_of_ge hbSub haLt)
      · by_cases hbLt : b.val < pDrop.val
        · rw [dif_neg haLt, dif_neg hane, dif_pos hbLt] at hva
          have haGt : pDrop.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt haLt) (fun he => hane he.symm)
          have haSub : pDrop.val ≤ a.val - 1 := by
            cases haval : a.val with
            | zero => rw [haval] at haGt; exact False.elim (not_lt_zero haGt)
            | succ a' => rw [haval] at haGt; exact Nat.le_of_lt_succ haGt
          dsimp only at hva
          rw [hva] at haSub
          exact False.elim (Nat.not_lt_of_ge haSub hbLt)
        · rw [dif_neg haLt, dif_neg hane, dif_neg hbLt, dif_neg hbne] at hva
          dsimp only at hva
          have haPos : 0 < a.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
            (Nat.lt_of_le_of_ne (Nat.le_of_not_lt haLt) (fun he => hane he.symm))
          have hbPos : 0 < b.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
            (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hbLt) (fun he => hbne he.symm))
          exact fin_eq_of_val_eq (by
            have h1 : (a.val - 1).succ = a.val := Nat.succ_pred_eq_of_pos haPos
            have h2 : (b.val - 1).succ = b.val := Nat.succ_pred_eq_of_pos hbPos
            rw [← h1, ← h2, hva])
    rcases hCase x with hx | hx
    · rcases hCase y with hy | hy
      · exact Or.inl (hx.trans hy.symm)
      · rw [hx, contractVertexMap_pair_eq pDrop pKeep hDiff hDropLt] at h
        have hky := hNeInj pKeep y (fun he => hDiff he.symm) hy h
        exact Or.inr (Or.inl ⟨hx, hky.symm⟩)
    · rcases hCase y with hy | hy
      · rw [hy, contractVertexMap_pair_eq pDrop pKeep hDiff hDropLt] at h
        have hxk := hNeInj x pKeep hx (fun he => hDiff he.symm) h
        exact Or.inr (Or.inr ⟨hxk, hy⟩)
      · exact Or.inl (hNeInj x y hx hy h)
  · intro h
    rcases h with hxy | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hxy]
    · rw [hx, hy]; exact contractVertexMap_pair_eq pDrop pKeep hDiff hDropLt
    · rw [hx, hy]; exact (contractVertexMap_pair_eq pDrop pKeep hDiff hDropLt).symm

/-- Edge contraction of a non-loop pivot edge `lastFin E` in `G : CircuitGraph (n + 2) (E + 1)`. -/
def contractLastEdge {n E : Nat} (G : CircuitGraph (n + 2) (E + 1))
    (_hLink : G.src (lastFin E) ≠ G.dst (lastFin E)) : CircuitGraph (n + 1) E :=
  let u := G.src (lastFin E)
  let v := G.dst (lastFin E)
  let pDrop := if u.val < n + 1 then u else v
  let pKeep := if u.val < n + 1 then v else u
  have hDropLt : pDrop.val < n + 1 := by
    by_cases hu : u.val < n + 1
    · dsimp only [pDrop]; rw [if_pos hu]; exact hu
    · dsimp only [pDrop]; rw [if_neg hu]
      have huEq : u.val = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.le_of_not_lt hu)
      rcases lt_or_eq_of_lt_succ v.isLt with hvLt | hvEq
      · exact hvLt
      · exact False.elim (_hLink (fin_eq_of_val_eq (huEq.trans hvEq.symm)))
  { src := fun e => contractVertexMap pDrop pKeep hDropLt (G.src (castSuccFin e))
    dst := fun e => contractVertexMap pDrop pKeep hDropLt (G.dst (castSuccFin e)) }

private theorem maskConnected_extend_true_link_equiv {n E : Nat}
    (G : CircuitGraph (n + 2) (E + 1)) (hLink : G.src (lastFin E) ≠ G.dst (lastFin E))
    (m : Fin E → Bool) (x : Fin (n + 2)) :
    let u := G.src (lastFin E)
    let v := G.dst (lastFin E)
    let pDrop := if u.val < n + 1 then u else v
    let pKeep := if u.val < n + 1 then v else u
    have hDropLt : pDrop.val < n + 1 := by
      by_cases hu : u.val < n + 1
      · dsimp only [pDrop]; rw [if_pos hu]; exact hu
      · dsimp only [pDrop]; rw [if_neg hu]
        have huEq : u.val = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.le_of_not_lt hu)
        rcases lt_or_eq_of_lt_succ v.isLt with hvLt | hvEq
        · exact hvLt
        · exact False.elim (hLink (fin_eq_of_val_eq (huEq.trans hvEq.symm)))
    MaskConnectedToGround G (extendMask m true) x ↔
      MaskConnectedToGround (contractLastEdge G hLink) m (contractVertexMap pDrop pKeep hDropLt x) := by
  let u := G.src (lastFin E)
  let v := G.dst (lastFin E)
  let pDrop := if u.val < n + 1 then u else v
  let pKeep := if u.val < n + 1 then v else u
  have hDiff : pDrop ≠ pKeep := by
    by_cases hu : u.val < n + 1
    · dsimp only [pDrop, pKeep]; rw [if_pos hu, if_pos hu]; exact hLink
    · dsimp only [pDrop, pKeep]; rw [if_neg hu, if_neg hu]; exact fun h => hLink h.symm
  have hDropLt : pDrop.val < n + 1 := by
    by_cases hu : u.val < n + 1
    · dsimp only [pDrop]; rw [if_pos hu]; exact hu
    · dsimp only [pDrop]; rw [if_neg hu]
      have huEq : u.val = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.le_of_not_lt hu)
      rcases lt_or_eq_of_lt_succ v.isLt with hvLt | hvEq
      · exact hvLt
      · exact False.elim (hLink (fin_eq_of_val_eq (huEq.trans hvEq.symm)))
  let q := contractVertexMap pDrop pKeep hDropLt
  have hUV : q u = q v := by
    by_cases hu : u.val < n + 1
    · have hpD : pDrop = u := if_pos hu
      have hpK : pKeep = v := if_pos hu
      have h : q pDrop = q pKeep := contractVertexMap_pair_eq pDrop pKeep hDiff hDropLt
      rw [hpD, hpK] at h; exact h
    · have hpD : pDrop = v := if_neg hu
      have hpK : pKeep = u := if_neg hu
      have h : q pDrop = q pKeep := contractVertexMap_pair_eq pDrop pKeep hDiff hDropLt
      rw [hpD, hpK] at h; exact h.symm
  have hAdjUV : ∀ y, MaskConnectedToGround G (extendMask m true) y →
      (y = pDrop → MaskConnectedToGround G (extendMask m true) pKeep) ∧
      (y = pKeep → MaskConnectedToGround G (extendMask m true) pDrop) := by
    intro y hy
    by_cases hu : u.val < n + 1
    · have hpD : pDrop = u := if_pos hu
      have hpK : pKeep = v := if_pos hu
      exact ⟨fun h => by
          have hyu : y = G.src (lastFin E) := h.trans hpD
          rw [hpK]; exact MaskConnectedToGround.step_bwd (lastFin E) (extendMask_last m true) (hyu ▸ hy),
        fun h => by
          have hyv : y = G.dst (lastFin E) := h.trans hpK
          rw [hpD]; exact MaskConnectedToGround.step_fwd (lastFin E) (extendMask_last m true) (hyv ▸ hy)⟩
    · have hpD : pDrop = v := if_neg hu
      have hpK : pKeep = u := if_neg hu
      exact ⟨fun h => by
          have hyv : y = G.dst (lastFin E) := h.trans hpD
          rw [hpK]; exact MaskConnectedToGround.step_fwd (lastFin E) (extendMask_last m true) (hyv ▸ hy),
        fun h => by
          have hyu : y = G.src (lastFin E) := h.trans hpK
          rw [hpD]; exact MaskConnectedToGround.step_bwd (lastFin E) (extendMask_last m true) (hyu ▸ hy)⟩
  have hLiftEq : ∀ a b, q a = q b →
      MaskConnectedToGround G (extendMask m true) b →
      MaskConnectedToGround G (extendMask m true) a := by
    intro a b hab hb
    rcases (contractVertexMap_eq_iff pDrop pKeep hDiff hDropLt a b).mp hab with h | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · rw [h]; exact hb
    · rw [ha]; exact (hAdjUV b hb).2 hb'
    · rw [ha]; exact (hAdjUV b hb).1 hb'
  refine Iff.intro ?_ ?_
  · intro h
    induction h with
    | at_ground =>
      change MaskConnectedToGround (contractLastEdge G hLink) m (q (lastFin (n + 1)))
      have hG : q (lastFin (n + 1)) = lastFin n := contractVertexMap_ground pDrop pKeep hDropLt
      rw [hG]
      exact MaskConnectedToGround.at_ground
    | step_fwd e hm _ ih =>
      rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
      · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
        have hme : m ⟨e.val, hlt⟩ = true := by
          rw [← extendMask_castSucc m true ⟨e.val, hlt⟩, he]; exact hm
        exact MaskConnectedToGround.step_fwd ⟨e.val, hlt⟩ hme ih
      · have he : e = lastFin E := fin_eq_of_val_eq heq
        change MaskConnectedToGround (contractLastEdge G hLink) m (q (G.src e))
        change MaskConnectedToGround (contractLastEdge G hLink) m (q (G.dst e)) at ih
        rw [he]; rw [he] at ih
        rw [hUV]; exact ih
    | step_bwd e hm _ ih =>
      rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
      · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
        have hme : m ⟨e.val, hlt⟩ = true := by
          rw [← extendMask_castSucc m true ⟨e.val, hlt⟩, he]; exact hm
        exact MaskConnectedToGround.step_bwd ⟨e.val, hlt⟩ hme ih
      · have he : e = lastFin E := fin_eq_of_val_eq heq
        change MaskConnectedToGround (contractLastEdge G hLink) m (q (G.dst e))
        change MaskConnectedToGround (contractLastEdge G hLink) m (q (G.src e)) at ih
        rw [he]; rw [he] at ih
        rw [← hUV]; exact ih
  · intro h
    have hGen : ∀ w : Fin (n + 1), MaskConnectedToGround (contractLastEdge G hLink) m w →
        ∀ a : Fin (n + 2), q a = w → MaskConnectedToGround G (extendMask m true) a := by
      intro w hw
      induction hw with
      | at_ground =>
        intro a ha
        exact hLiftEq a (lastFin (n + 1)) (ha.trans (contractVertexMap_ground pDrop pKeep hDropLt).symm)
          MaskConnectedToGround.at_ground
      | step_fwd e hm _ ih =>
        intro a ha
        have hdst : MaskConnectedToGround G (extendMask m true) (G.dst (castSuccFin e)) :=
          ih (G.dst (castSuccFin e)) rfl
        have hsrc : MaskConnectedToGround G (extendMask m true) (G.src (castSuccFin e)) :=
          MaskConnectedToGround.step_fwd (castSuccFin e) (by rw [extendMask_castSucc]; exact hm) hdst
        exact hLiftEq a (G.src (castSuccFin e)) ha hsrc
      | step_bwd e hm _ ih =>
        intro a ha
        have hsrc : MaskConnectedToGround G (extendMask m true) (G.src (castSuccFin e)) :=
          ih (G.src (castSuccFin e)) rfl
        have hdst : MaskConnectedToGround G (extendMask m true) (G.dst (castSuccFin e)) :=
          MaskConnectedToGround.step_bwd (castSuccFin e) (by rw [extendMask_castSucc]; exact hm) hsrc
        exact hLiftEq a (G.dst (castSuccFin e)) ha hdst
    exact hGen (q x) h x rfl

private theorem isGraphSpanningTree_extend_true_link {n E : Nat}
    (G : CircuitGraph (n + 2) (E + 1)) (hLink : G.src (lastFin E) ≠ G.dst (lastFin E))
    (m : Fin E → Bool) :
    isGraphSpanningTree G (extendMask m true) =
      isGraphSpanningTree (contractLastEdge G hLink) m := by
  unfold isGraphSpanningTree
  rw [maskEdgeCount_extend_true]
  have hCnt : (maskEdgeCount E m + 1 == n + 1) = (maskEdgeCount E m == n) := by
    cases h1 : (maskEdgeCount E m + 1 == n + 1) with
    | true =>
      exact ((nat_beq_true_iff _ _).mpr (Nat.succ.inj ((nat_beq_true_iff _ _).mp h1))).symm
    | false =>
      cases h2 : (maskEdgeCount E m == n) with
      | false => rfl
      | true =>
        have he := congrArg Nat.succ ((nat_beq_true_iff _ _).mp h2)
        have ht := (nat_beq_true_iff _ _).mpr he
        rw [ht] at h1; exact Bool.noConfusion h1
  let u := G.src (lastFin E)
  let v := G.dst (lastFin E)
  let pDrop := if u.val < n + 1 then u else v
  let pKeep := if u.val < n + 1 then v else u
  have hDropLt : pDrop.val < n + 1 := by
    by_cases hu : u.val < n + 1
    · dsimp only [pDrop]; rw [if_pos hu]; exact hu
    · dsimp only [pDrop]; rw [if_neg hu]
      have huEq : u.val = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.le_of_not_lt hu)
      rcases lt_or_eq_of_lt_succ v.isLt with hvLt | hvEq
      · exact hvLt
      · exact False.elim (hLink (fin_eq_of_val_eq (huEq.trans hvEq.symm)))
  have hSurj : ∀ w : Fin (n + 1), ∃ x : Fin (n + 2), contractVertexMap pDrop pKeep hDropLt x = w := by
    intro w
    by_cases hw : w.val < pDrop.val
    · refine ⟨⟨w.val, Nat.lt_trans w.isLt (Nat.lt_succ_self _)⟩, ?_⟩
      unfold contractVertexMap; rw [dif_pos hw]
    · refine ⟨⟨w.val + 1, Nat.succ_lt_succ w.isLt⟩, ?_⟩
      unfold contractVertexMap
      have hNotLt : ¬ w.val + 1 < pDrop.val :=
        Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_lt hw) (Nat.le_succ _))
      have hNotEq : w.val + 1 ≠ pDrop.val :=
        Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hw) (Nat.lt_succ_self _))
      rw [dif_neg hNotLt, dif_neg hNotEq]
      exact fin_eq_of_val_eq rfl
  have hReach : maskReachesAllGround G (extendMask m true) =
      maskReachesAllGround (contractLastEdge G hLink) m := by
    cases h1 : maskReachesAllGround G (extendMask m true) with
    | true =>
      have hall := (maskReachesAllGround_iff G (extendMask m true)).mp h1
      exact ((maskReachesAllGround_iff (contractLastEdge G hLink) m).mpr (fun w => by
        obtain ⟨x, hx⟩ := hSurj w
        rw [← hx]
        exact (maskConnected_extend_true_link_equiv G hLink m x).mp (hall x))).symm
    | false =>
      cases h2 : maskReachesAllGround (contractLastEdge G hLink) m with
      | false => rfl
      | true =>
        have hall := (maskReachesAllGround_iff (contractLastEdge G hLink) m).mp h2
        have ht := (maskReachesAllGround_iff G (extendMask m true)).mpr (fun x =>
          (maskConnected_extend_true_link_equiv G hLink m x).mpr
            (hall (contractVertexMap pDrop pKeep hDropLt x)))
        rw [ht] at h1; exact Bool.noConfusion h1
  rw [hCnt, hReach]

/-- **True Graph-Theoretic Deletion–Contraction Theorem (`H2`)**:
    On the actual graph spanning-tree enumerator `isGraphSpanningTree G` with ZERO `hDel`/`hCon`
    oracle hypotheses, for any non-loop pivot edge `lastFin E`:
    $$\mathcal{T}(G; g) = \mathcal{T}(G \setminus e_{\text{last}}; g_{\text{init}})
      + g(e_{\text{last}}) \cdot \mathcal{T}(G / e_{\text{last}}; g_{\text{init}}).$$ -/
theorem kirchhoff_graphTreePoly_deletion_contraction
    {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 2) (E + 1))
    (hLink : G.src (lastFin E) ≠ G.dst (lastFin E))
    (g : Fin (E + 1) → F) :
    let gInit : Fin E → F := fun i => g (castSuccFin i)
    kirchhoffTreePoly (E + 1) (isGraphSpanningTree G) g =
      kirchhoffTreePoly E (isGraphSpanningTree (deleteLastEdge G)) gInit +
      g (lastFin E) * kirchhoffTreePoly E (isGraphSpanningTree (contractLastEdge G hLink)) gInit :=
  kirchhoff_maskPoly_deletion_contraction E
    (isGraphSpanningTree G)
    (isGraphSpanningTree (deleteLastEdge G))
    (isGraphSpanningTree (contractLastEdge G hLink))
    (isGraphSpanningTree_extend_false G)
    (isGraphSpanningTree_extend_true_link G hLink)
    g

/-- Wheatstone graph deleted/contracted last-edge witnesses (`H3`). -/
def wheatstoneLastEdge_isLink :
    wheatstoneGraph.src (lastFin 4) ≠ wheatstoneGraph.dst (lastFin 4) :=
  fun h => by
    have hv := congrArg Fin.val h
    exact Nat.noConfusion (Nat.succ.inj hv)

def wheatstoneGraphDel : CircuitGraph 4 4 := deleteLastEdge wheatstoneGraph
def wheatstoneGraphCon : CircuitGraph 3 4 := contractLastEdge wheatstoneGraph wheatstoneLastEdge_isLink

/-- **Exact Graph-Verified Spanning-Tree Equivalence on the Wheatstone Bridge (`H3`)**:
    Proves by exhaustive kernel check over all `2^5 = 32` (and `2^4 = 16`) masks that the
    hand-coded predicates `wheatstoneIsTree`, `wheatstoneIsTreeDel`, and `wheatstoneIsTreeCon`
    agree identically with the graph-theoretic `isGraphSpanningTree` predicate on
    `wheatstoneGraph`, `wheatstoneGraphDel`, and `wheatstoneGraphCon`. -/
theorem wheatstoneGraph_isGraphSpanningTree_eq :
    (∀ m : Fin 5 → Bool, isGraphSpanningTree wheatstoneGraph m = wheatstoneIsTree m) ∧
    (∀ m : Fin 4 → Bool, isGraphSpanningTree wheatstoneGraphDel m = wheatstoneIsTreeDel m) ∧
    (∀ m : Fin 4 → Bool, isGraphSpanningTree wheatstoneGraphCon m = wheatstoneIsTreeCon m) := by
  have hDel : ∀ m : Fin 4 → Bool, isGraphSpanningTree wheatstoneGraphDel m = wheatstoneIsTreeDel m := by
    intro m
    let b0 := m ⟨0, by decide⟩
    let b1 := m ⟨1, by decide⟩
    let b2 := m ⟨2, by decide⟩
    let b3 := m ⟨3, by decide⟩
    have hmEq : ∀ e : Fin 4, m e =
        (if e.val == 0 then b0 else if e.val == 1 then b1 else if e.val == 2 then b2 else b3) := by
      intro e
      rcases lt_or_eq_of_lt_succ e.isLt with h3 | h3
      · rcases lt_or_eq_of_lt_succ h3 with h2 | h2
        · rcases lt_or_eq_of_lt_succ h2 with h1 | h1
          · rcases lt_or_eq_of_lt_succ h1 with h0 | h0
            · exact False.elim (not_lt_zero h0)
            · have he : e = ⟨0, by decide⟩ := fin_eq_of_val_eq h0; rw [he]; rfl
          · have he : e = ⟨1, by decide⟩ := fin_eq_of_val_eq h1; rw [he]; rfl
        · have he : e = ⟨2, by decide⟩ := fin_eq_of_val_eq h2; rw [he]; rfl
      · have he : e = ⟨3, by decide⟩ := fin_eq_of_val_eq h3; rw [he]; rfl
    have hEqTree : ∀ (p q : Fin 4 → Bool), (∀ e, p e = q e) →
        isGraphSpanningTree wheatstoneGraphDel p = isGraphSpanningTree wheatstoneGraphDel q ∧
        wheatstoneIsTreeDel p = wheatstoneIsTreeDel q := by
      intro p q hpq
      refine ⟨?_, ?_⟩
      · unfold isGraphSpanningTree maskReachesAllGround
        rw [maskEdgeCount_congr 4 hpq]
        have hIter : ∀ (s : Nat) (r : Fin 4 → Bool) (v : Fin 4),
            maskReachIter wheatstoneGraphDel p s r v = maskReachIter wheatstoneGraphDel q s r v := by
          intro s; induction s with
          | zero => intro _ _; rfl
          | succ s ih =>
            intro r v
            rw [maskReachIter_succ_eq_step, maskReachIter_succ_eq_step]
            unfold maskReachStep
            have hC : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAny k f1 = finAny k f2 := by
              intro k; induction k with
              | zero => intro _ _ _; rfl
              | succ k ih' => intro f1 f2 hf; unfold finAny; rw [ih' _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
            rw [ih r v, hC 4 _ _ (fun e => by rw [hpq e, ih r _, ih r _])]
        have hAll : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAll k f1 = finAll k f2 := by
          intro k; induction k with
          | zero => intro _ _ _; rfl
          | succ k ih => intro f1 f2 hf; unfold finAll; rw [ih _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
        rw [hAll 4 _ _ (fun v => hIter 4 _ v)]
      · unfold wheatstoneIsTreeDel
        rw [hpq ⟨0, by decide⟩, hpq ⟨1, by decide⟩, hpq ⟨2, by decide⟩, hpq ⟨3, by decide⟩]
    have hPair := hEqTree m (fun e => if e.val == 0 then b0 else if e.val == 1 then b1 else if e.val == 2 then b2 else b3) hmEq
    rw [hPair.1, hPair.2]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hCon : ∀ m : Fin 4 → Bool, isGraphSpanningTree wheatstoneGraphCon m = wheatstoneIsTreeCon m := by
    intro m
    let b0 := m ⟨0, by decide⟩
    let b1 := m ⟨1, by decide⟩
    let b2 := m ⟨2, by decide⟩
    let b3 := m ⟨3, by decide⟩
    have hmEq : ∀ e : Fin 4, m e =
        (if e.val == 0 then b0 else if e.val == 1 then b1 else if e.val == 2 then b2 else b3) := by
      intro e
      rcases lt_or_eq_of_lt_succ e.isLt with h3 | h3
      · rcases lt_or_eq_of_lt_succ h3 with h2 | h2
        · rcases lt_or_eq_of_lt_succ h2 with h1 | h1
          · rcases lt_or_eq_of_lt_succ h1 with h0 | h0
            · exact False.elim (not_lt_zero h0)
            · have he : e = ⟨0, by decide⟩ := fin_eq_of_val_eq h0; rw [he]; rfl
          · have he : e = ⟨1, by decide⟩ := fin_eq_of_val_eq h1; rw [he]; rfl
        · have he : e = ⟨2, by decide⟩ := fin_eq_of_val_eq h2; rw [he]; rfl
      · have he : e = ⟨3, by decide⟩ := fin_eq_of_val_eq h3; rw [he]; rfl
    have hEqTree : ∀ (p q : Fin 4 → Bool), (∀ e, p e = q e) →
        isGraphSpanningTree wheatstoneGraphCon p = isGraphSpanningTree wheatstoneGraphCon q ∧
        wheatstoneIsTreeCon p = wheatstoneIsTreeCon q := by
      intro p q hpq
      refine ⟨?_, ?_⟩
      · unfold isGraphSpanningTree maskReachesAllGround
        rw [maskEdgeCount_congr 4 hpq]
        have hIter : ∀ (s : Nat) (r : Fin 3 → Bool) (v : Fin 3),
            maskReachIter wheatstoneGraphCon p s r v = maskReachIter wheatstoneGraphCon q s r v := by
          intro s; induction s with
          | zero => intro _ _; rfl
          | succ s ih =>
            intro r v
            rw [maskReachIter_succ_eq_step, maskReachIter_succ_eq_step]
            unfold maskReachStep
            have hC : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAny k f1 = finAny k f2 := by
              intro k; induction k with
              | zero => intro _ _ _; rfl
              | succ k ih' => intro f1 f2 hf; unfold finAny; rw [ih' _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
            rw [ih r v, hC 4 _ _ (fun e => by rw [hpq e, ih r _, ih r _])]
        have hAll : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAll k f1 = finAll k f2 := by
          intro k; induction k with
          | zero => intro _ _ _; rfl
          | succ k ih => intro f1 f2 hf; unfold finAll; rw [ih _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
        rw [hAll 3 _ _ (fun v => hIter 3 _ v)]
      · unfold wheatstoneIsTreeCon
        rw [hpq ⟨0, by decide⟩, hpq ⟨1, by decide⟩, hpq ⟨2, by decide⟩, hpq ⟨3, by decide⟩]
    have hPair := hEqTree m (fun e => if e.val == 0 then b0 else if e.val == 1 then b1 else if e.val == 2 then b2 else b3) hmEq
    rw [hPair.1, hPair.2]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  refine ⟨?_, hDel, hCon⟩
  intro m
  let mInit : Fin 4 → Bool := fun i => m (castSuccFin i)
  have hExt : ∀ e : Fin 5, m e = extendMask mInit (m (lastFin 4)) e := by
    intro e
    rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
    · have he : castSuccFin (⟨e.val, hlt⟩ : Fin 4) = e := fin_eq_of_val_eq rfl
      rw [← he, extendMask_castSucc]
    · have he : e = lastFin 4 := fin_eq_of_val_eq heq
      rw [he, extendMask_last]
  have hGraphCongr : isGraphSpanningTree wheatstoneGraph m =
      isGraphSpanningTree wheatstoneGraph (extendMask mInit (m (lastFin 4))) := by
    unfold isGraphSpanningTree maskReachesAllGround
    rw [maskEdgeCount_congr 5 hExt]
    have hIter : ∀ (s : Nat) (r : Fin 4 → Bool) (v : Fin 4),
        maskReachIter wheatstoneGraph m s r v =
        maskReachIter wheatstoneGraph (extendMask mInit (m (lastFin 4))) s r v := by
      intro s; induction s with
      | zero => intro _ _; rfl
      | succ s ih =>
        intro r v
        rw [maskReachIter_succ_eq_step, maskReachIter_succ_eq_step]
        unfold maskReachStep
        have hC : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAny k f1 = finAny k f2 := by
          intro k; induction k with
          | zero => intro _ _ _; rfl
          | succ k ih' => intro f1 f2 hf; unfold finAny; rw [ih' _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
        rw [ih r v, hC 5 _ _ (fun e => by rw [hExt e, ih r _, ih r _])]
    have hAll : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAll k f1 = finAll k f2 := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih => intro f1 f2 hf; unfold finAll; rw [ih _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
    rw [hAll 4 _ _ (fun v => hIter 4 _ v)]
  rw [hGraphCongr]
  unfold wheatstoneIsTree
  cases hb : m (lastFin 4) with
  | false =>
    rw [isGraphSpanningTree_extend_false]
    change isGraphSpanningTree wheatstoneGraphDel mInit =
      (let mInit := fun i => m (castSuccFin i); if false = true then wheatstoneIsTreeCon mInit else wheatstoneIsTreeDel mInit)
    rw [hDel mInit]
    rfl
  | true =>
    rw [isGraphSpanningTree_extend_true_link wheatstoneGraph wheatstoneLastEdge_isLink mInit]
    change isGraphSpanningTree wheatstoneGraphCon mInit =
      (let mInit := fun i => m (castSuccFin i); if true = true then wheatstoneIsTreeCon mInit else wheatstoneIsTreeDel mInit)
    rw [hCon mInit]
    rfl

/-! ## Part 9: Non-Negative Conductance Positivity & General Two-Terminal Effective Resistance (`H7`) -/

/-- Inductive undirected path to ground `lastFin n` using strictly positive-conductance edges (`0 < g e`). -/
inductive PosEdgePathToGround {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) : Fin (n + 1) → Prop where
  | at_ground : PosEdgePathToGround G g (lastFin n)
  | step_fwd (e : Fin E) (hpos : (0 : F) < g e)
      (h : PosEdgePathToGround G g (G.dst e)) : PosEdgePathToGround G g (G.src e)
  | step_bwd (e : Fin E) (hpos : (0 : F) < g e)
      (h : PosEdgePathToGround G g (G.src e)) : PosEdgePathToGround G g (G.dst e)

/-- Relaxed connectivity hypothesis (`H7`): allows zero-conductance (open-circuit) edges
    as long as `0 ≤ g e` everywhere and the strictly positive subgraph connects all vertices to ground. -/
def IsPosSubgraphConnectedToGround {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) : Prop :=
  (∀ e : Fin E, (0 : F) ≤ g e) ∧ ∀ v : Fin (n + 1), PosEdgePathToGround G g v

private theorem posSubgraph_energy_pos_of_grounded_nonzero {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F)
    (hConn : IsPosSubgraphConnectedToGround G g)
    (φ : Fin (n + 1) → F) (hGround : φ (lastFin n) = 0)
    (hNz : ∃ v : Fin (n + 1), φ v ≠ 0) :
    (0 : F) < weightedEdgeEnergy g (coboundary G φ) := by
  have hZeroAll : (∀ e : Fin E, (0 : F) < g e → coboundary G φ e = 0) →
      ∀ v : Fin (n + 1), φ v = 0 := by
    intro hAll v
    have hv := hConn.2 v
    induction hv with
    | at_ground => exact hGround
    | step_fwd e hpos _ ih =>
      have hd : φ (G.src e) - φ (G.dst e) = 0 := hAll e hpos
      rw [ih] at hd
      exact sub_eq_zero_iff.mp hd
    | step_bwd e hpos _ ih =>
      have hd : φ (G.src e) - φ (G.dst e) = 0 := hAll e hpos
      rw [ih] at hd
      exact (sub_eq_zero_iff.mp hd).symm
  have hFind : ∀ (v : Fin (n + 1)), PosEdgePathToGround G g v → φ v ≠ 0 →
      ∃ e : Fin E, (0 : F) < g e ∧ coboundary G φ e ≠ 0 := by
    intro v hp
    induction hp with
    | at_ground => intro hne; exact False.elim (hne hGround)
    | step_fwd e hpos _ ih =>
      intro hne
      rcases OrderedField.lt_trichotomy (coboundary G φ e) (0 : F) with hlt | heq | hgt
      · exact ⟨e, hpos, fun h0 => OrderedField.lt_irrefl (0 : F) (h0 ▸ hlt)⟩
      · have hDst : φ (G.dst e) = φ (G.src e) := (sub_eq_zero_iff.mp heq).symm
        exact ih (fun hd0 => hne (hDst.symm.trans hd0))
      · exact ⟨e, hpos, fun h0 => OrderedField.lt_irrefl (0 : F) (h0 ▸ hgt)⟩
    | step_bwd e hpos _ ih =>
      intro hne
      rcases OrderedField.lt_trichotomy (coboundary G φ e) (0 : F) with hlt | heq | hgt
      · exact ⟨e, hpos, fun h0 => OrderedField.lt_irrefl (0 : F) (h0 ▸ hlt)⟩
      · have hSrc : φ (G.src e) = φ (G.dst e) := sub_eq_zero_iff.mp heq
        exact ih (fun hs0 => hne (hSrc.symm.trans hs0))
      · exact ⟨e, hpos, fun h0 => OrderedField.lt_irrefl (0 : F) (h0 ▸ hgt)⟩
  have hExPosEdge : ∃ e : Fin E, (0 : F) < g e ∧ coboundary G φ e ≠ 0 := by
    obtain ⟨v, hv⟩ := hNz
    exact hFind v (hConn.2 v) hv
  obtain ⟨e0, hgPos, hdNe⟩ := hExPosEdge
  have hTermPos : (0 : F) < g e0 * sq (coboundary G φ e0) :=
    OrderedField.mul_pos hgPos (sq_pos_of_ne_zero hdNe)
  exact finSum_pos_of_pos_at E _
    (fun e => mul_nonneg (hConn.1 e) (sq_nonneg (coboundary G φ e)))
    e0 hTermPos

/-- **Strengthened Theorem 4B (`H7`)**: `groundedLaplacian G g` is symmetric positive definite
    under the weaker hypothesis `IsPosSubgraphConnectedToGround G g` (allowing `g e = 0` open circuits). -/
theorem groundedLaplacian_isSymPosDef_of_posSubgraph {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F)
    (hConn : IsPosSubgraphConnectedToGround G g) :
    IsSymPosDef n (groundedLaplacian G g) where
  symm := fun i j =>
    finSum_congr (fun e => by
      rw [mul_comm (coboundary G (groundedBasisPot i) e)
                   (coboundary G (groundedBasisPot j) e)])
  quad_pos := fun x hNz => by
    rw [quadForm_groundedLaplacian_eq_energy]
    obtain ⟨i0, hi0⟩ := hNz
    have hNzPhi : ∃ v : Fin (n + 1), extendVec x 0 v ≠ 0 :=
      ⟨castSuccFin i0, by rw [extendVec_castSucc]; exact hi0⟩
    exact posSubgraph_energy_pos_of_grounded_nonzero G g hConn
      (extendVec x 0) (extendVec_last x 0) hNzPhi

/-- General two-terminal effective resistance $R_{\text{eff}}(G, g, u, v)$ between ANY pair of
    vertices `u, v : Fin (n + 1)` (not restricted to `v = lastFin n`). -/
def twoTerminalEffectiveResistance {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (u v : Fin (n + 1)) : F :=
  let rhs : Fin n → F := fun i =>
    (if castSuccFin i = u then (1 : F) else 0) - (if castSuccFin i = v then (1 : F) else 0)
  let pot : Fin (n + 1) → F := extendVec (kronSolve n (groundedLaplacian G g) rhs) 0
  pot u - pot v

/-- `R_eff(G, g, u, u) = 0`. -/
theorem twoTerminalEffectiveResistance_self {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (u : Fin (n + 1)) :
    twoTerminalEffectiveResistance G g u u = 0 := by
  unfold twoTerminalEffectiveResistance
  exact sub_self _

/-- Symmetry: `R_eff(G, g, u, v) = R_eff(G, g, v, u)` for any `IsSymPosDef` grounded Laplacian. -/
theorem twoTerminalEffectiveResistance_symm {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F)
    (hSpd : IsSymPosDef n (groundedLaplacian G g)) (u v : Fin (n + 1)) :
    twoTerminalEffectiveResistance G g u v = twoTerminalEffectiveResistance G g v u := by
  unfold twoTerminalEffectiveResistance
  let L := groundedLaplacian G g
  let rhsUV : Fin n → F := fun i =>
    (if castSuccFin i = u then (1 : F) else 0) - (if castSuccFin i = v then (1 : F) else 0)
  let rhsVU : Fin n → F := fun i =>
    (if castSuccFin i = v then (1 : F) else 0) - (if castSuccFin i = u then (1 : F) else 0)
  let xUV := kronSolve n L rhsUV
  let xVU := kronSolve n L rhsVU
  have hNegRhs : ∀ i : Fin n, rhsVU i = -rhsUV i := fun i => by
    dsimp only [rhsUV, rhsVU]; exact (neg_sub _ _).symm
  have hLin := matVecOp_isLinear L
  have hSolEq : VecEq (vecNeg xUV) xVU := by
    have hL2 := (kronSolve_spec_and_unique n L hSpd rhsUV).1
    have hLNeg : VecEq (matVecOp L (vecNeg xUV)) rhsVU := fun i => by
      calc matVecOp L (vecNeg xUV) i
          = -matVecOp L xUV i := hLin.map_neg xUV i
        _ = -rhsUV i := congrArg Neg.neg (hL2 i)
        _ = rhsVU i := (hNegRhs i).symm
    exact (kronSolve_spec_and_unique n L hSpd rhsVU).2 (vecNeg xUV) hLNeg
  have hPotNeg : ∀ w : Fin (n + 1), extendVec xVU 0 w = -(extendVec xUV 0 w) := fun w => by
    rcases lt_or_eq_of_lt_succ w.isLt with hlt | heq
    · have hw : w = castSuccFin ⟨w.val, hlt⟩ := fin_eq_of_val_eq rfl
      rw [hw, extendVec_castSucc, extendVec_castSucc]
      exact (hSolEq ⟨w.val, hlt⟩).symm
    · have hw : w = lastFin n := fin_eq_of_val_eq heq
      rw [hw, extendVec_last, extendVec_last, neg_zero]
  change extendVec xUV 0 u - extendVec xUV 0 v = extendVec xVU 0 v - extendVec xVU 0 u
  rw [hPotNeg v, hPotNeg u]
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]

/-- Agreement with grounded `effectiveResistance` when `v = lastFin n`. -/
theorem twoTerminalEffectiveResistance_ground_eq {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F)
    (hSpd : IsSymPosDef n (groundedLaplacian G g)) (s : Fin n) :
    twoTerminalEffectiveResistance G g (castSuccFin s) (lastFin n) =
      effectiveResistance G g s := by
  let L := groundedLaplacian G g
  let rhs1 : Fin n → F := fun i =>
    (if castSuccFin i = castSuccFin s then (1 : F) else 0) -
    (if castSuccFin i = lastFin n then (1 : F) else 0)
  let rhs2 : Fin n → F := fun i => if i = s then (1 : F) else 0
  have hRhs : ∀ i : Fin n, rhs1 i = rhs2 i := by
    intro i
    dsimp only [rhs1, rhs2]
    have hNotG : castSuccFin i ≠ lastFin n := fun h =>
      Nat.ne_of_lt i.isLt (congrArg Fin.val h)
    rw [if_neg hNotG, sub_zero]
    by_cases his : i = s
    · rw [his, if_pos rfl, if_pos rfl]
    · have hne : castSuccFin i ≠ castSuccFin s := fun h =>
        his (fin_eq_of_val_eq (by
          have hv := congrArg Fin.val h
          exact hv))
      rw [if_neg hne, if_neg his]
  have hSol1 := (kronSolve_spec_and_unique n L hSpd rhs1).1
  have hEq : VecEq (kronSolve n L rhs1) (kronSolve n L rhs2) :=
    (kronSolve_spec_and_unique n L hSpd rhs2).2 (kronSolve n L rhs1)
      (fun i => (hSol1 i).trans (hRhs i))
  change extendVec (kronSolve n L rhs1) 0 (castSuccFin s) -
      extendVec (kronSolve n L rhs1) 0 (lastFin n) =
    extendVec (kronSolve n L rhs2) 0 (castSuccFin s)
  rw [extendVec_last, sub_zero, extendVec_castSucc, extendVec_castSucc]
  exact hEq s

/-! ## Part 8: Constructive Laplace Determinant, Matrix-Tree Bridge & Wheatstone Exact Certification (`H1`, `H8`) -/

/-- Order-preserving embedding `Fin n ↪ Fin (n + 1)` skipping index `k`. -/
def skipFin {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if _h : i.val < k.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- `(r, c)` minor submatrix obtained by deleting row `r` and column `c`. -/
def subMatrix {F : Type u} {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → F)
    (r c : Fin (n + 1)) : Fin n → Fin n → F :=
  fun i j => A (skipFin r i) (skipFin c j)

/-- Alternating sign `(-1)^k` over any `OrderedField F` (`0` permutations / `Quot.sound`). -/
def altSign {F : Type u} [OrderedField F] : Nat → F
  | 0 => 1
  | k + 1 => -(altSign k)

/-- Constructive Laplace minor-expansion determinant `detMat : (Fin n → Fin n → F) → F`
    requiring ZERO permutations and ZERO `Quot.sound`. -/
def detMat {F : Type u} [OrderedField F] : (n : Nat) → (Fin n → Fin n → F) → F
  | 0, _ => 1
  | n + 1, A =>
    finSum (n + 1) (fun j =>
      altSign j.val * A ⟨0, Nat.succ_pos n⟩ j * detMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ j))

/-- Entrywise congruence for `detMat`. -/
theorem detMat_congr {F : Type u} [OrderedField F] :
    ∀ (n : Nat) {A B : Fin n → Fin n → F},
      (∀ i j : Fin n, A i j = B i j) → detMat n A = detMat n B
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    unfold detMat
    exact finSum_congr (fun j => by
      have hSub : detMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ j) =
          detMat n (subMatrix B ⟨0, Nat.succ_pos n⟩ j) :=
        detMat_congr n (fun r c => h (skipFin ⟨0, Nat.succ_pos n⟩ r) (skipFin j c))
      rw [h ⟨0, Nat.succ_pos n⟩ j, hSub])

/-- Determinant of the zero matrix is `0` for `n ≥ 1`. -/
theorem detMat_zero_mat {F : Type u} [OrderedField F] (n : Nat) :
    detMat (n + 1) (fun _ _ => (0 : F)) = 0 := by
  unfold detMat
  calc finSum (n + 1) (fun j =>
          altSign j.val * (0 : F) * detMat n (subMatrix (fun _ _ => (0 : F)) ⟨0, Nat.succ_pos n⟩ j))
      = finSum (n + 1) (fun _ => (0 : F)) :=
          finSum_congr (fun _ => by rw [mul_zero, zero_mul])
    _ = 0 := finSum_zero (n + 1)

/-- Graph contraction merging a non-ground terminal `castSuccFin s` directly into ground `lastFin (n + 1)`. -/
def contractVertexToGround {n E : Nat} (G : CircuitGraph (n + 2) E) (s : Fin (n + 1)) :
    CircuitGraph (n + 1) E :=
  let q := contractVertexMap (castSuccFin s) (lastFin (n + 1)) s.isLt
  { src := fun e => q (G.src e)
    dst := fun e => q (G.dst e) }

/-- Perturbed Wheatstone conductances with edge `e_0` doubled from `1` to `2` for Rayleigh monotonicity. -/
def wheatstoneBoostedE0Cond : Fin 5 → FieldLeanRat :=
  fun e => if e.val == 0 then 2 else 1

theorem wheatstoneBoostedE0Cond_pos : ∀ e : Fin 5, (0 : FieldLeanRat) < wheatstoneBoostedE0Cond e := by
  intro e
  unfold wheatstoneBoostedE0Cond
  by_cases h : (e.val == 0) = true
  · rw [if_pos h]
    exact add_pos_of_nonneg_of_pos (le_of_lt OrderedField.zero_lt_one)
      OrderedField.zero_lt_one
  · rw [if_neg h]; exact OrderedField.zero_lt_one

/-- **Exact Wheatstone Matrix-Tree, Rational `R_eff = 1` & Rayleigh Monotonicity Theorem (`H1`, `H3`, `H8`)**:
    1. **Matrix-Tree Identity**: `detMat 3 (groundedLaplacian wheatstoneGraph wheatstoneUnitCond) = 8`,
       matching `kirchhoffTreePoly 5 (isGraphSpanningTree wheatstoneGraph) wheatstoneUnitCond = 8`;
    2. **Two-Tree Effective-Resistance Ratio**:
       `detMat 3 L * R_eff(wheatstoneGraph, 1, 0) = T(wheatstoneGraph / 0~gnd; 1) = 8`;
    3. **Exact Effective Resistance**: `effectiveResistance wheatstoneGraph wheatstoneUnitCond ⟨0, _⟩ = 1`;
    4. **Rayleigh Monotonicity**: boosting edge `e_0` from `1` to `2` satisfies
       `R_eff(wheatstoneGraph, boosted, 0) ≤ R_eff(wheatstoneGraph, 1, 0)`. -/
theorem wheatstone_matrix_tree_exact_reff_and_rayleigh :
    let s0 : Fin 3 := ⟨0, Nat.succ_pos 2⟩
    let L := groundedLaplacian wheatstoneGraph wheatstoneUnitCond
    detMat 3 L = FieldLeanRat.mkRat 8 1 (Nat.succ_pos 0) ∧
    kirchhoffTreePoly 5 (isGraphSpanningTree wheatstoneGraph) wheatstoneUnitCond = detMat 3 L ∧
    effectiveResistance wheatstoneGraph wheatstoneUnitCond s0 = (1 : FieldLeanRat) ∧
    detMat 3 L * effectiveResistance wheatstoneGraph wheatstoneUnitCond s0 =
      kirchhoffTreePoly 5 (isGraphSpanningTree (contractVertexToGround wheatstoneGraph s0))
        wheatstoneUnitCond ∧
    effectiveResistance wheatstoneGraph wheatstoneBoostedE0Cond s0 ≤
      effectiveResistance wheatstoneGraph wheatstoneUnitCond s0 := by
  let s0 : Fin 3 := ⟨0, Nat.succ_pos 2⟩
  let L := groundedLaplacian wheatstoneGraph wheatstoneUnitCond
  have hLmat : ∀ i j : Fin 3, L i j =
      if i.val == j.val then (if i.val == 0 then (2 : FieldLeanRat) else 3)
      else if (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0) then (-1 : FieldLeanRat)
      else if (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 0) then (-1 : FieldLeanRat)
      else (-1 : FieldLeanRat) := by
    intro i j
    rcases lt_or_eq_of_lt_succ i.isLt with hi2 | hi2
    · rcases lt_or_eq_of_lt_succ hi2 with hi1 | hi1
      · rcases lt_or_eq_of_lt_succ hi1 with hi0 | hi0
        · exact False.elim (not_lt_zero hi0)
        · have hi : i = ⟨0, by decide⟩ := fin_eq_of_val_eq hi0
          rcases lt_or_eq_of_lt_succ j.isLt with hj2 | hj2
          · rcases lt_or_eq_of_lt_succ hj2 with hj1 | hj1
            · rcases lt_or_eq_of_lt_succ hj1 with hj0 | hj0
              · exact False.elim (not_lt_zero hj0)
              · have hj : j = ⟨0, by decide⟩ := fin_eq_of_val_eq hj0; rw [hi, hj]; rfl
            · have hj : j = ⟨1, by decide⟩ := fin_eq_of_val_eq hj1; rw [hi, hj]; rfl
          · have hj : j = ⟨2, by decide⟩ := fin_eq_of_val_eq hj2; rw [hi, hj]; rfl
      · have hi : i = ⟨1, by decide⟩ := fin_eq_of_val_eq hi1
        rcases lt_or_eq_of_lt_succ j.isLt with hj2 | hj2
        · rcases lt_or_eq_of_lt_succ hj2 with hj1 | hj1
          · rcases lt_or_eq_of_lt_succ hj1 with hj0 | hj0
            · exact False.elim (not_lt_zero hj0)
            · have hj : j = ⟨0, by decide⟩ := fin_eq_of_val_eq hj0; rw [hi, hj]; rfl
          · have hj : j = ⟨1, by decide⟩ := fin_eq_of_val_eq hj1; rw [hi, hj]; rfl
        · have hj : j = ⟨2, by decide⟩ := fin_eq_of_val_eq hj2; rw [hi, hj]; rfl
    · have hi : i = ⟨2, by decide⟩ := fin_eq_of_val_eq hi2
      rcases lt_or_eq_of_lt_succ j.isLt with hj2 | hj2
      · rcases lt_or_eq_of_lt_succ hj2 with hj1 | hj1
        · rcases lt_or_eq_of_lt_succ hj1 with hj0 | hj0
          · exact False.elim (not_lt_zero hj0)
          · have hj : j = ⟨0, by decide⟩ := fin_eq_of_val_eq hj0; rw [hi, hj]; rfl
        · have hj : j = ⟨1, by decide⟩ := fin_eq_of_val_eq hj1; rw [hi, hj]; rfl
      · have hj : j = ⟨2, by decide⟩ := fin_eq_of_val_eq hj2; rw [hi, hj]; rfl
  have hDet8 : detMat 3 L = FieldLeanRat.mkRat 8 1 (Nat.succ_pos 0) := by
    rw [detMat_congr 3 hLmat]
    rfl
  have hTreeEq : kirchhoffTreePoly 5 (isGraphSpanningTree wheatstoneGraph) wheatstoneUnitCond =
      kirchhoffTreePoly 5 wheatstoneIsTree wheatstoneUnitCond :=
    sumSubsets_congr 5 (fun m => by
      rw [wheatstoneGraph_isGraphSpanningTree_eq.1 m])
  have hTree8 : kirchhoffTreePoly 5 (isGraphSpanningTree wheatstoneGraph) wheatstoneUnitCond =
      FieldLeanRat.mkRat 8 1 (Nat.succ_pos 0) :=
    hTreeEq.trans wheatstone_kirchhoff_eight_trees_and_reff_pos.2.2.1
  have hReff1 : effectiveResistance wheatstoneGraph wheatstoneUnitCond s0 = (1 : FieldLeanRat) := by
    let xExact : Fin 3 → FieldLeanRat := fun i =>
      if i.val == 0 then 1 else FieldLeanRat.mkRat 1 2 (Nat.succ_pos 1)
    let unitRhs : Fin 3 → FieldLeanRat := fun i => if i = s0 then 1 else 0
    have hSol : VecEq (matVecOp L xExact) unitRhs := by
      intro i
      unfold matVecOp
      rw [finSum_congr (fun j => by rw [hLmat i j])]
      rcases lt_or_eq_of_lt_succ i.isLt with hi2 | hi2
      · rcases lt_or_eq_of_lt_succ hi2 with hi1 | hi1
        · rcases lt_or_eq_of_lt_succ hi1 with hi0 | hi0
          · exact False.elim (not_lt_zero hi0)
          · have hi : i = ⟨0, by decide⟩ := fin_eq_of_val_eq hi0
            rw [hi]; dsimp only [unitRhs]; rw [if_pos rfl]
            dsimp only [finSum, castSuccFin, lastFin, xExact]; decide
        · have hi : i = ⟨1, by decide⟩ := fin_eq_of_val_eq hi1
          have hNe1 : (⟨1, by decide⟩ : Fin 3) ≠ s0 := fun h => Nat.noConfusion (congrArg Fin.val h)
          rw [hi]; dsimp only [unitRhs]; rw [if_neg hNe1]
          dsimp only [finSum, castSuccFin, lastFin, xExact]; decide
      · have hi : i = ⟨2, by decide⟩ := fin_eq_of_val_eq hi2
        have hNe2 : (⟨2, by decide⟩ : Fin 3) ≠ s0 := fun h => Nat.noConfusion (congrArg Fin.val h)
        rw [hi]; dsimp only [unitRhs]; rw [if_neg hNe2]
        dsimp only [finSum, castSuccFin, lastFin, xExact]; decide
    have hUniq := (kronSolve_spec_and_unique 3 L wheatstoneLaplacian_isSymPosDef unitRhs).2
      xExact hSol s0
    unfold effectiveResistance effectiveResistancePot
    rw [extendVec_castSucc]
    exact hUniq.symm
  have hCon8 : kirchhoffTreePoly 5
      (isGraphSpanningTree (contractVertexToGround wheatstoneGraph s0)) wheatstoneUnitCond =
      FieldLeanRat.mkRat 8 1 (Nat.succ_pos 0) := by
    let G0 := contractVertexToGround wheatstoneGraph s0
    let p0 : (Fin 5 → Bool) → Bool := fun m =>
      let c := (if m ⟨0, by decide⟩ then 1 else 0) +
               (if m ⟨1, by decide⟩ then 1 else 0) +
               (if m ⟨2, by decide⟩ then 1 else 0) +
               (if m ⟨3, by decide⟩ then 1 else 0) +
               (if m ⟨4, by decide⟩ then 1 else 0)
      (c == 2) &&
        ((m ⟨0, by decide⟩ || m ⟨2, by decide⟩ || m ⟨4, by decide⟩) &&
         (m ⟨1, by decide⟩ || m ⟨3, by decide⟩ || m ⟨4, by decide⟩) &&
         (m ⟨0, by decide⟩ || m ⟨1, by decide⟩ || m ⟨2, by decide⟩ || m ⟨3, by decide⟩))
    have hEqP0 : ∀ m : Fin 5 → Bool, isGraphSpanningTree G0 m = p0 m := by
      intro m
      let b0 := m ⟨0, by decide⟩; let b1 := m ⟨1, by decide⟩; let b2 := m ⟨2, by decide⟩
      let b3 := m ⟨3, by decide⟩; let b4 := m ⟨4, by decide⟩
      have hmEq : ∀ e : Fin 5, m e =
          (if e.val == 0 then b0 else if e.val == 1 then b1 else if e.val == 2 then b2
           else if e.val == 3 then b3 else b4) := by
        intro e
        rcases lt_or_eq_of_lt_succ e.isLt with h4 | h4
        · rcases lt_or_eq_of_lt_succ h4 with h3 | h3
          · rcases lt_or_eq_of_lt_succ h3 with h2 | h2
            · rcases lt_or_eq_of_lt_succ h2 with h1 | h1
              · rcases lt_or_eq_of_lt_succ h1 with h0 | h0
                · exact False.elim (not_lt_zero h0)
                · have he : e = ⟨0, by decide⟩ := fin_eq_of_val_eq h0; rw [he]; rfl
              · have he : e = ⟨1, by decide⟩ := fin_eq_of_val_eq h1; rw [he]; rfl
            · have he : e = ⟨2, by decide⟩ := fin_eq_of_val_eq h2; rw [he]; rfl
          · have he : e = ⟨3, by decide⟩ := fin_eq_of_val_eq h3; rw [he]; rfl
        · have he : e = ⟨4, by decide⟩ := fin_eq_of_val_eq h4; rw [he]; rfl
      have hCongr : isGraphSpanningTree G0 m =
          isGraphSpanningTree G0 (fun e => if e.val == 0 then b0 else if e.val == 1 then b1
            else if e.val == 2 then b2 else if e.val == 3 then b3 else b4) := by
        unfold isGraphSpanningTree maskReachesAllGround
        rw [maskEdgeCount_congr 5 hmEq]
        have hIter : ∀ (s : Nat) (r : Fin 3 → Bool) (v : Fin 3),
            maskReachIter G0 m s r v = maskReachIter G0 (fun e => if e.val == 0 then b0
              else if e.val == 1 then b1 else if e.val == 2 then b2
              else if e.val == 3 then b3 else b4) s r v := by
          intro s; induction s with
          | zero => intro _ _; rfl
          | succ s ih =>
            intro r v; rw [maskReachIter_succ_eq_step, maskReachIter_succ_eq_step]
            unfold maskReachStep
            have hC : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAny k f1 = finAny k f2 := by
              intro k; induction k with
              | zero => intro _ _ _; rfl
              | succ k ih' => intro f1 f2 hf; unfold finAny; rw [ih' _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
            rw [ih r v, hC 5 _ _ (fun e => by rw [hmEq e, ih r _, ih r _])]
        have hAll : ∀ (k : Nat) (f1 f2 : Fin k → Bool), (∀ i, f1 i = f2 i) → finAll k f1 = finAll k f2 := by
          intro k; induction k with
          | zero => intro _ _ _; rfl
          | succ k ih => intro f1 f2 hf; unfold finAll; rw [ih _ _ (fun i => hf (castSuccFin i)), hf (lastFin k)]
        rw [hAll 3 _ _ (fun v => hIter 3 _ v)]
      rw [hCongr]
      have hP0Eq : p0 m = p0 (fun e => if e.val == 0 then b0 else if e.val == 1 then b1
          else if e.val == 2 then b2 else if e.val == 3 then b3 else b4) := rfl
      rw [hP0Eq]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
    change sumSubsets 5 (fun m => if isGraphSpanningTree G0 m then maskWeightProd 5 wheatstoneUnitCond m else 0) =
      FieldLeanRat.mkRat 8 1 (Nat.succ_pos 0)
    have hOne : ∀ (k : Nat) (m' : Fin k → Bool), maskWeightProd k (fun _ => (1 : FieldLeanRat)) m' = 1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro m'
        unfold maskWeightProd
        rw [ih (fun i => m' (castSuccFin i))]
        cases m' (lastFin k)
        · rw [if_neg Bool.false_ne_true, mul_one]
        · rw [if_pos rfl, mul_one]
    have hRw : sumSubsets 5 (fun m => if isGraphSpanningTree G0 m then maskWeightProd 5 wheatstoneUnitCond m else 0) =
        sumSubsets 5 (fun m => if p0 m = true then (1 : FieldLeanRat) else 0) :=
      sumSubsets_congr 5 (fun m => by
        rw [hEqP0 m]
        exact congrArg (fun x => if p0 m = true then x else 0) (hOne 5 m))
    rw [hRw]
    dsimp only [p0]
    rfl
  have hRatio : detMat 3 L * effectiveResistance wheatstoneGraph wheatstoneUnitCond s0 =
      kirchhoffTreePoly 5 (isGraphSpanningTree (contractVertexToGround wheatstoneGraph s0))
        wheatstoneUnitCond := by
    rw [hDet8, hReff1, mul_one, hCon8]
  have hLe : ∀ e : Fin 5, wheatstoneUnitCond e ≤ wheatstoneBoostedE0Cond e := by
    intro e
    unfold wheatstoneUnitCond wheatstoneBoostedE0Cond
    by_cases h : (e.val == 0) = true
    · rw [if_pos h]
      have hAdd := hyst_add_le_add (le_refl (1 : FieldLeanRat)) (le_of_lt OrderedField.zero_lt_one)
      change (1 : FieldLeanRat) + 0 ≤ (1 : FieldLeanRat) + 1 at hAdd
      have hOne0 : (1 : FieldLeanRat) + 0 = 1 := rfl
      have hTwo : (1 : FieldLeanRat) + 1 = 2 := rfl
      rw [hOne0, hTwo] at hAdd
      exact hAdd
    · rw [if_neg h]; exact le_refl _
  have hRayleigh : effectiveResistance wheatstoneGraph wheatstoneBoostedE0Cond s0 ≤
      effectiveResistance wheatstoneGraph wheatstoneUnitCond s0 :=
    (kirchhoff_universal_effective_resistance_and_thomson_rayleigh
      wheatstoneGraph wheatstoneGraph_connected wheatstoneUnitCond wheatstoneUnitCond_pos s0).2.2.2
      wheatstoneBoostedE0Cond hLe
  exact ⟨hDet8, hTree8.trans hDet8.symm, hReff1, hRatio, hRayleigh⟩

/-! ## Part 10: General-`(n, E)` Kirchhoff Matrix-Tree Theorem & Two-Tree Effective-Resistance Formula -/

/-! ### 10.1 Self-Loop Tree Exclusion & One-Vertex Base Case -/

private theorem finAny_congr {k : Nat} {f1 f2 : Fin k → Bool}
    (h : ∀ i, f1 i = f2 i) : finAny k f1 = finAny k f2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold finAny
    rw [ih (fun i => h (castSuccFin i)), h (lastFin k)]

private theorem finAll_congr {k : Nat} {f1 f2 : Fin k → Bool}
    (h : ∀ i, f1 i = f2 i) : finAll k f1 = finAll k f2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold finAll
    rw [ih (fun i => h (castSuccFin i)), h (lastFin k)]

private theorem maskConnected_congr {n E : Nat} (G : CircuitGraph (n + 1) E)
    {m1 m2 : Fin E → Bool} (h : ∀ e, m1 e = m2 e) {v : Fin (n + 1)} :
    MaskConnectedToGround G m1 v → MaskConnectedToGround G m2 v := by
  intro hv
  induction hv with
  | at_ground => exact MaskConnectedToGround.at_ground
  | step_fwd e hm _ ih => exact MaskConnectedToGround.step_fwd e (by rw [← h e]; exact hm) ih
  | step_bwd e hm _ ih => exact MaskConnectedToGround.step_bwd e (by rw [← h e]; exact hm) ih

private theorem maskReachesAllGround_congr {n E : Nat} (G : CircuitGraph (n + 1) E)
    {m1 m2 : Fin E → Bool} (h : ∀ e, m1 e = m2 e) :
    maskReachesAllGround G m1 = maskReachesAllGround G m2 := by
  cases h1 : maskReachesAllGround G m1 with
  | true =>
    have hall := (maskReachesAllGround_iff G m1).mp h1
    exact ((maskReachesAllGround_iff G m2).mpr (fun v => maskConnected_congr G h (hall v))).symm
  | false =>
    cases h2 : maskReachesAllGround G m2 with
    | false => rfl
    | true =>
      have hall := (maskReachesAllGround_iff G m2).mp h2
      have ht := (maskReachesAllGround_iff G m1).mpr
        (fun v => maskConnected_congr G (fun e => (h e).symm) (hall v))
      rw [ht] at h1
      exact Bool.noConfusion h1

private theorem isGraphSpanningTree_congr {n E : Nat} (G : CircuitGraph (n + 1) E)
    {m1 m2 : Fin E → Bool} (h : ∀ e, m1 e = m2 e) :
    isGraphSpanningTree G m1 = isGraphSpanningTree G m2 := by
  unfold isGraphSpanningTree
  rw [maskEdgeCount_congr E h, maskReachesAllGround_congr G h]

private theorem maskConnected_extend_true_loop_imp_del {n E : Nat}
    (G : CircuitGraph (n + 1) (E + 1)) (hLoop : G.src (lastFin E) = G.dst (lastFin E))
    (m : Fin E → Bool) {v : Fin (n + 1)} :
    MaskConnectedToGround G (extendMask m true) v →
    MaskConnectedToGround (deleteLastEdge G) m v := by
  intro hv
  induction hv with
  | at_ground => exact MaskConnectedToGround.at_ground
  | step_fwd e hm _ ih =>
    rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
    · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
      have hme : m ⟨e.val, hlt⟩ = true := by
        rw [← extendMask_castSucc m true ⟨e.val, hlt⟩, he]; exact hm
      exact MaskConnectedToGround.step_fwd ⟨e.val, hlt⟩ hme ih
    · have he : e = lastFin E := fin_eq_of_val_eq heq
      rw [he, hLoop]; rw [he] at ih; exact ih
  | step_bwd e hm _ ih =>
    rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
    · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
      have hme : m ⟨e.val, hlt⟩ = true := by
        rw [← extendMask_castSucc m true ⟨e.val, hlt⟩, he]; exact hm
      exact MaskConnectedToGround.step_bwd ⟨e.val, hlt⟩ hme ih
    · have he : e = lastFin E := fin_eq_of_val_eq heq
      rw [he, ← hLoop]; rw [he] at ih; exact ih

private theorem maskConnected_extend_false_imp_del {n E : Nat}
    (G : CircuitGraph (n + 1) (E + 1)) (m : Fin E → Bool) {v : Fin (n + 1)} :
    MaskConnectedToGround G (extendMask m false) v →
    MaskConnectedToGround (deleteLastEdge G) m v := by
  intro hv
  induction hv with
  | at_ground => exact MaskConnectedToGround.at_ground
  | step_fwd e hm _ ih =>
    rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
    · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
      have hme : m ⟨e.val, hlt⟩ = true := by
        rw [← extendMask_castSucc m false ⟨e.val, hlt⟩, he]; exact hm
      exact MaskConnectedToGround.step_fwd ⟨e.val, hlt⟩ hme ih
    · have he : e = lastFin E := fin_eq_of_val_eq heq
      rw [he, extendMask_last] at hm
      exact Bool.noConfusion hm
  | step_bwd e hm _ ih =>
    rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
    · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
      have hme : m ⟨e.val, hlt⟩ = true := by
        rw [← extendMask_castSucc m false ⟨e.val, hlt⟩, he]; exact hm
      exact MaskConnectedToGround.step_bwd ⟨e.val, hlt⟩ hme ih
    · have he : e = lastFin E := fin_eq_of_val_eq heq
      rw [he, extendMask_last] at hm
      exact Bool.noConfusion hm

/-- Every edge-mask connecting all `n + 1` vertices to ground must contain at least `n` active edges. -/
theorem maskReachesAllGround_imp_le_maskEdgeCount :
    ∀ (E n : Nat) (G : CircuitGraph (n + 1) E) (m : Fin E → Bool),
      maskReachesAllGround G m = true → n ≤ maskEdgeCount E m
  | 0, 0, _, _, _ => Nat.zero_le _
  | 0, k + 1, G, m, h => by
    have hv := (maskReachesAllGround_iff G m).mp h ⟨0, Nat.succ_pos _⟩
    have hEq : ∀ x : Fin (k + 2), MaskConnectedToGround G m x → x = lastFin (k + 1) := by
      intro x hx
      induction hx with
      | at_ground => rfl
      | step_fwd e _ _ _ => exact False.elim (not_lt_zero e.isLt)
      | step_bwd e _ _ _ => exact False.elim (not_lt_zero e.isLt)
    have h0 := congrArg Fin.val (hEq ⟨0, Nat.succ_pos _⟩ hv)
    exact False.elim (Nat.noConfusion h0)
  | E + 1, 0, _, _, _ => Nat.zero_le _
  | E + 1, k + 1, G, m, h => by
    let mInit : Fin E → Bool := fun i => m (castSuccFin i)
    have hExt : ∀ e : Fin (E + 1), m e = extendMask mInit (m (lastFin E)) e := by
      intro e
      rcases lt_or_eq_of_lt_succ e.isLt with hlt | heq
      · have he : castSuccFin (⟨e.val, hlt⟩ : Fin E) = e := fin_eq_of_val_eq rfl
        rw [← he, extendMask_castSucc]
      · have he : e = lastFin E := fin_eq_of_val_eq heq
        rw [he, extendMask_last]
    rw [maskEdgeCount_congr (E + 1) hExt]
    rw [maskReachesAllGround_congr G hExt] at h
    cases hb : m (lastFin E) with
    | false =>
      rw [hb] at h
      rw [maskEdgeCount_extend_false]
      have hDel : maskReachesAllGround (deleteLastEdge G) mInit = true :=
        (maskReachesAllGround_iff (deleteLastEdge G) mInit).mpr (fun v =>
          maskConnected_extend_false_imp_del G mInit ((maskReachesAllGround_iff G _).mp h v))
      exact maskReachesAllGround_imp_le_maskEdgeCount E (k + 1) (deleteLastEdge G) mInit hDel
    | true =>
      rw [hb] at h
      rw [maskEdgeCount_extend_true]
      by_cases hLoop : G.src (lastFin E) = G.dst (lastFin E)
      · have hDel : maskReachesAllGround (deleteLastEdge G) mInit = true :=
          (maskReachesAllGround_iff (deleteLastEdge G) mInit).mpr (fun v =>
            maskConnected_extend_true_loop_imp_del G hLoop mInit
              ((maskReachesAllGround_iff G _).mp h v))
        exact Nat.le_trans
          (maskReachesAllGround_imp_le_maskEdgeCount E (k + 1) (deleteLastEdge G) mInit hDel)
          (Nat.le_succ _)
      · let u := G.src (lastFin E)
        let v := G.dst (lastFin E)
        let pDrop := if u.val < k + 1 then u else v
        let pKeep := if u.val < k + 1 then v else u
        have hDropLt : pDrop.val < k + 1 := by
          by_cases hu : u.val < k + 1
          · dsimp only [pDrop]; rw [if_pos hu]; exact hu
          · dsimp only [pDrop]; rw [if_neg hu]
            have huEq : u.val = k + 1 :=
              Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.le_of_not_lt hu)
            rcases lt_or_eq_of_lt_succ v.isLt with hvLt | hvEq
            · exact hvLt
            · exact False.elim (hLoop (fin_eq_of_val_eq (huEq.trans hvEq.symm)))
        have hSurj : ∀ w : Fin (k + 1),
            ∃ x : Fin (k + 2), contractVertexMap pDrop pKeep hDropLt x = w := by
          intro w
          by_cases hw : w.val < pDrop.val
          · refine ⟨⟨w.val, Nat.lt_trans w.isLt (Nat.lt_succ_self _)⟩, ?_⟩
            unfold contractVertexMap; rw [dif_pos hw]
          · refine ⟨⟨w.val + 1, Nat.succ_lt_succ w.isLt⟩, ?_⟩
            unfold contractVertexMap
            have hNotLt : ¬ w.val + 1 < pDrop.val :=
              Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_lt hw) (Nat.le_succ _))
            have hNotEq : w.val + 1 ≠ pDrop.val :=
              Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hw) (Nat.lt_succ_self _))
            rw [dif_neg hNotLt, dif_neg hNotEq]
            exact fin_eq_of_val_eq rfl
        have hCon : maskReachesAllGround (contractLastEdge G hLoop) mInit = true :=
          (maskReachesAllGround_iff (contractLastEdge G hLoop) mInit).mpr (fun w => by
            obtain ⟨x, hx⟩ := hSurj w
            rw [← hx]
            exact (maskConnected_extend_true_link_equiv G hLoop mInit x).mp
              ((maskReachesAllGround_iff G _).mp h x))
        exact Nat.succ_le_succ
          (maskReachesAllGround_imp_le_maskEdgeCount E k (contractLastEdge G hLoop) mInit hCon)

/-- A self-loop edge can never belong to any spanning tree of `G`. -/
theorem isGraphSpanningTree_extend_true_loop {n E : Nat}
    (G : CircuitGraph (n + 2) (E + 1)) (hLoop : G.src (lastFin E) = G.dst (lastFin E))
    (m : Fin E → Bool) :
    isGraphSpanningTree G (extendMask m true) = false := by
  cases h : isGraphSpanningTree G (extendMask m true) with
  | false => rfl
  | true =>
    unfold isGraphSpanningTree at h
    rw [maskEdgeCount_extend_true] at h
    cases h1 : (maskEdgeCount E m + 1 == n + 1) with
    | false => rw [h1] at h; exact Bool.noConfusion h
    | true =>
      rw [h1] at h
      have hCnt : maskEdgeCount E m = n := Nat.succ.inj ((nat_beq_true_iff _ _).mp h1)
      have hDel : maskReachesAllGround (deleteLastEdge G) m = true :=
        (maskReachesAllGround_iff (deleteLastEdge G) m).mpr (fun v =>
          maskConnected_extend_true_loop_imp_del G hLoop m ((maskReachesAllGround_iff G _).mp h v))
      have hLe := maskReachesAllGround_imp_le_maskEdgeCount E (n + 1) (deleteLastEdge G) m hDel
      rw [hCnt] at hLe
      exact False.elim (Nat.not_succ_le_self n hLe)

private theorem maskWeightProd_ext_false {F : Type u} [OrderedField F] {E : Nat}
    (g : Fin (E + 1) → F) (m : Fin E → Bool) :
    maskWeightProd (E + 1) g (extendMask m false) =
      maskWeightProd E (fun i => g (castSuccFin i)) m := by
  change maskWeightProd E (fun i => g (castSuccFin i)) (fun i => extendMask m false (castSuccFin i)) *
      (if extendMask m false (lastFin E) then g (lastFin E) else 1) =
    maskWeightProd E (fun i => g (castSuccFin i)) m
  rw [extendMask_last, if_neg Bool.false_ne_true, mul_one,
      maskWeightProd_congr_mask E (fun i => g (castSuccFin i)) (fun i => extendMask_castSucc m false i)]

/-- Spanning-tree polynomial of any 1-vertex graph (with arbitrary parallel self-loops) is `1`. -/
theorem kirchhoffTreePoly_one_vertex {F : Type u} [OrderedField F] :
    ∀ (E : Nat) (G : CircuitGraph 1 E) (g : Fin E → F),
      kirchhoffTreePoly E (isGraphSpanningTree G) g = 1
  | 0, G, g => by
    unfold kirchhoffTreePoly sumSubsets
    have hTree : isGraphSpanningTree G (fun i : Fin 0 => nomatch i) = true := by
      unfold isGraphSpanningTree
      have hCnt : (maskEdgeCount 0 (fun i : Fin 0 => nomatch i) == 0) = true := rfl
      have hReach : maskReachesAllGround G (fun i : Fin 0 => nomatch i) = true :=
        (maskReachesAllGround_iff G _).mpr (fun v => by
          have hv : v = lastFin 0 :=
            fin_eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt))
          rw [hv]; exact MaskConnectedToGround.at_ground)
      rw [hCnt, hReach]; rfl
    change (if isGraphSpanningTree G (fun i : Fin 0 => nomatch i) = true
            then maskWeightProd 0 g (fun i : Fin 0 => nomatch i) else 0) = 1
    rw [if_pos hTree]; rfl
  | E + 1, G, g => by
    let gInit : Fin E → F := fun i => g (castSuccFin i)
    have hFalse : ∀ m : Fin E → Bool,
        isGraphSpanningTree G (extendMask m false) = isGraphSpanningTree (deleteLastEdge G) m :=
      isGraphSpanningTree_extend_false G
    have hTrue : ∀ m : Fin E → Bool, isGraphSpanningTree G (extendMask m true) = false := by
      intro m
      unfold isGraphSpanningTree
      rw [maskEdgeCount_extend_true]
      have hNe : (maskEdgeCount E m + 1 == 0) = false := by
        cases h : (maskEdgeCount E m + 1 == 0) with
        | false => rfl
        | true => exact False.elim (Nat.noConfusion ((nat_beq_true_iff _ _).mp h))
      rw [hNe]; rfl
    unfold kirchhoffTreePoly sumSubsets
    have h0 : sumSubsets E (fun m =>
        if isGraphSpanningTree G (extendMask m false) = true
        then maskWeightProd (E + 1) g (extendMask m false) else 0) =
        kirchhoffTreePoly E (isGraphSpanningTree (deleteLastEdge G)) gInit :=
      sumSubsets_congr E (fun m => by
        rw [hFalse m, maskWeightProd_ext_false])
    have hSumZero : ∀ k : Nat, sumSubsets k (fun _ => (0 : F)) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change sumSubsets k (fun _ => (0 : F)) + sumSubsets k (fun _ => (0 : F)) = 0
        rw [ih, add_zero]
    have h1 : sumSubsets E (fun m =>
        if isGraphSpanningTree G (extendMask m true) = true
        then maskWeightProd (E + 1) g (extendMask m true) else 0) = 0 := by
      calc sumSubsets E (fun m =>
              if isGraphSpanningTree G (extendMask m true) = true
              then maskWeightProd (E + 1) g (extendMask m true) else 0)
          = sumSubsets E (fun _ => (0 : F)) :=
              sumSubsets_congr E (fun m => by rw [hTrue m, if_neg Bool.false_ne_true])
        _ = 0 := hSumZero E
    rw [h0, h1, add_zero]
    exact kirchhoffTreePoly_one_vertex E (deleteLastEdge G) gInit

private theorem kirchhoffTreePoly_empty_edges {F : Type u} [OrderedField F]
    (m : Nat) (G : CircuitGraph (m + 2) 0) (g : Fin 0 → F) :
    kirchhoffTreePoly 0 (isGraphSpanningTree G) g = 0 := by
  unfold kirchhoffTreePoly sumSubsets
  have hFalse : isGraphSpanningTree G (fun i : Fin 0 => nomatch i) = false := by
    unfold isGraphSpanningTree
    have hNe : (maskEdgeCount 0 (fun i : Fin 0 => nomatch i) == m + 1) = false := by
      cases h : (0 == m + 1) with
      | false => rfl
      | true => exact False.elim (Nat.noConfusion ((nat_beq_true_iff _ _).mp h))
    rw [hNe]; rfl
  change (if isGraphSpanningTree G (fun i : Fin 0 => nomatch i) = true
          then maskWeightProd 0 g (fun i : Fin 0 => nomatch i) else 0) = 0
  rw [if_neg (by rw [hFalse]; exact Bool.false_ne_true)]

/-! ### 10.2 Elementary `detMat` Row/Column Operations & Rank-1 Diagonal Update -/

private theorem cwNat_sub_one_lt : ∀ {k m : Nat}, 0 < k → k < m + 1 → k - 1 < m
  | 0, _, h, _ => False.elim (not_lt_zero h)
  | _ + 1, _, _, hlt => Nat.lt_of_succ_lt_succ hlt

private theorem skipFin_val {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    (skipFin k i).val = if i.val < k.val then i.val else i.val + 1 := by
  unfold skipFin
  by_cases h : i.val < k.val
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

private theorem altSign_succ {F : Type u} [OrderedField F] (k : Nat) :
    altSign (k + 1) = -(altSign k : F) := rfl

private theorem altSign_mul_self {F : Type u} [OrderedField F] :
    ∀ k : Nat, (altSign k : F) * altSign k = 1
  | 0 => mul_one 1
  | k + 1 => by
    rw [altSign_succ, neg_mul_neg]
    exact altSign_mul_self k

private def swapAdjFin {n : Nat} (k : Fin n) (i : Fin (n + 1)) : Fin (n + 1) :=
  if _h1 : i.val = k.val then ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  else if _h2 : i.val = k.val + 1 then ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩
  else i

private theorem swapAdjFin_at_k {n : Nat} (k : Fin n) :
    swapAdjFin k ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩ =
      ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
  unfold swapAdjFin; exact dif_pos rfl

private theorem swapAdjFin_at_k1 {n : Nat} (k : Fin n) :
    swapAdjFin k ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ =
      ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩ := by
  unfold swapAdjFin
  rw [dif_neg (Nat.ne_of_gt (Nat.lt_succ_self k.val)), dif_pos rfl]

private theorem swapAdjFin_of_ne {n : Nat} (k : Fin n) (i : Fin (n + 1))
    (h1 : i.val ≠ k.val) (h2 : i.val ≠ k.val + 1) :
    swapAdjFin k i = i := by
  unfold swapAdjFin; rw [dif_neg h1, dif_neg h2]

private theorem swapAdjFin_invol {n : Nat} (k : Fin n) (i : Fin (n + 1)) :
    swapAdjFin k (swapAdjFin k i) = i := by
  by_cases h1 : i.val = k.val
  · have hi : i = ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩ := fin_eq_of_val_eq h1
    rw [hi, swapAdjFin_at_k, swapAdjFin_at_k1]
  · by_cases h2 : i.val = k.val + 1
    · have hi : i = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := fin_eq_of_val_eq h2
      rw [hi, swapAdjFin_at_k1, swapAdjFin_at_k]
    · rw [swapAdjFin_of_ne k i h1 h2, swapAdjFin_of_ne k i h1 h2]

private theorem finSum_swapAdj {F : Type u} [OrderedField F] :
    ∀ {n : Nat} (k : Fin n) (f : Fin (n + 1) → F),
      finSum (n + 1) (fun j => f (swapAdjFin k j)) = finSum (n + 1) f
  | 0, k, _ => False.elim (not_lt_zero k.isLt)
  | n + 1, k, f => by
    rcases lt_or_eq_of_lt_succ k.isLt with hlt | heq
    · let k' : Fin n := ⟨k.val, hlt⟩
      have hLast : swapAdjFin k (lastFin (n + 1)) = lastFin (n + 1) :=
        swapAdjFin_of_ne k (lastFin (n + 1))
          (Nat.ne_of_gt (Nat.lt_trans hlt (Nat.lt_succ_self n)))
          (Nat.ne_of_gt (Nat.succ_lt_succ hlt))
      have hCast : ∀ i : Fin (n + 1),
          swapAdjFin k (castSuccFin i) = castSuccFin (swapAdjFin k' i) := by
        intro i
        by_cases h1 : i.val = k.val
        · have hi : i = ⟨k'.val, Nat.lt_trans k'.isLt (Nat.lt_succ_self n)⟩ := fin_eq_of_val_eq h1
          rw [hi, swapAdjFin_at_k k']
          exact swapAdjFin_at_k k
        · by_cases h2 : i.val = k.val + 1
          · have hi : i = ⟨k'.val + 1, Nat.succ_lt_succ k'.isLt⟩ := fin_eq_of_val_eq h2
            rw [hi, swapAdjFin_at_k1 k']
            exact swapAdjFin_at_k1 k
          · rw [swapAdjFin_of_ne k' i h1 h2]
            exact swapAdjFin_of_ne k (castSuccFin i) h1 h2
      change finSum (n + 1) (fun i => f (swapAdjFin k (castSuccFin i))) +
          f (swapAdjFin k (lastFin (n + 1))) =
        finSum (n + 1) (fun i => f (castSuccFin i)) + f (lastFin (n + 1))
      rw [hLast]
      have hInit : finSum (n + 1) (fun i => f (swapAdjFin k (castSuccFin i))) =
          finSum (n + 1) (fun i => f (castSuccFin i)) :=
        (finSum_congr (fun i => congrArg f (hCast i))).trans
          (finSum_swapAdj k' (fun i => f (castSuccFin i)))
      rw [hInit]
    · have hk : k = lastFin n := fin_eq_of_val_eq heq
      rw [hk]
      have hInit : ∀ i : Fin n,
          swapAdjFin (lastFin n) (castSuccFin (castSuccFin i)) = castSuccFin (castSuccFin i) :=
        fun i => swapAdjFin_of_ne (lastFin n) _
          (Nat.ne_of_lt i.isLt)
          (Nat.ne_of_lt (Nat.lt_trans i.isLt (Nat.lt_succ_self n)))
      have hA : swapAdjFin (lastFin n) (castSuccFin (lastFin n)) = lastFin (n + 1) :=
        swapAdjFin_at_k (lastFin n)
      have hB : swapAdjFin (lastFin n) (lastFin (n + 1)) = castSuccFin (lastFin n) :=
        swapAdjFin_at_k1 (lastFin n)
      change (finSum n (fun i => f (swapAdjFin (lastFin n) (castSuccFin (castSuccFin i)))) +
          f (swapAdjFin (lastFin n) (castSuccFin (lastFin n)))) +
          f (swapAdjFin (lastFin n) (lastFin (n + 1))) =
        (finSum n (fun i => f (castSuccFin (castSuccFin i))) + f (castSuccFin (lastFin n))) +
          f (lastFin (n + 1))
      rw [finSum_congr (fun i => congrArg f (hInit i)), hA, hB]
      rw [add_assoc, add_assoc, add_comm (f (lastFin (n + 1))) (f (castSuccFin (lastFin n)))]

private theorem skipFin_swap_lt {m : Nat} (k : Fin (m + 1)) (j : Fin (m + 2)) (hj : j.val < k.val)
    (r : Fin (m + 1)) :
    skipFin j (swapAdjFin ⟨k.val - 1, cwNat_sub_one_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) k.isLt⟩ r) =
      swapAdjFin k (skipFin j r) := by
  let km : Fin m := ⟨k.val - 1, cwNat_sub_one_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) k.isLt⟩
  have hkm1 : km.val + 1 = k.val :=
    cwNat_sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj))
  have hjLe : j.val ≤ km.val := Nat.le_of_lt_succ (show j.val < km.val + 1 by rw [hkm1]; exact hj)
  apply fin_eq_of_val_eq
  by_cases h1 : r.val = km.val
  · have hr1 : swapAdjFin km r = ⟨km.val + 1, Nat.succ_lt_succ km.isLt⟩ := by
      have hr : r = ⟨km.val, Nat.lt_trans km.isLt (Nat.lt_succ_self m)⟩ := fin_eq_of_val_eq h1
      rw [hr, swapAdjFin_at_k]
    rw [hr1]
    have hGe1 : ¬ km.val + 1 < j.val :=
      Nat.not_lt_of_ge (Nat.le_trans hjLe (Nat.le_succ _))
    have hGe2 : ¬ r.val < j.val := by rw [h1]; exact Nat.not_lt_of_ge hjLe
    have hlhs : (skipFin j ⟨km.val + 1, Nat.succ_lt_succ km.isLt⟩).val = k.val + 1 := by
      rw [skipFin_val, if_neg hGe1]; exact congrArg Nat.succ hkm1
    have hSkipR : (skipFin j r).val = k.val := by
      rw [skipFin_val, if_neg hGe2, h1]; exact hkm1
    have hEq : skipFin j r = ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ := fin_eq_of_val_eq hSkipR
    rw [hEq, swapAdjFin_at_k]
    exact hlhs
  · by_cases h2 : r.val = km.val + 1
    · have hr2 : swapAdjFin km r = ⟨km.val, Nat.lt_trans km.isLt (Nat.lt_succ_self m)⟩ := by
        have hr : r = ⟨km.val + 1, Nat.succ_lt_succ km.isLt⟩ := fin_eq_of_val_eq h2
        rw [hr, swapAdjFin_at_k1]
      rw [hr2]
      have hGe1 : ¬ km.val < j.val := Nat.not_lt_of_ge hjLe
      have hGe2 : ¬ r.val < j.val := by
        rw [h2, hkm1]; exact Nat.not_lt_of_ge (Nat.le_of_lt hj)
      have hlhs : (skipFin j ⟨km.val, Nat.lt_trans km.isLt (Nat.lt_succ_self m)⟩).val = k.val := by
        rw [skipFin_val, if_neg hGe1]; exact hkm1
      have hSkipR : (skipFin j r).val = k.val + 1 := by
        rw [skipFin_val, if_neg hGe2, h2, hkm1]
      have hEq : skipFin j r = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := fin_eq_of_val_eq hSkipR
      rw [hEq, swapAdjFin_at_k1]
      exact hlhs
    · rw [swapAdjFin_of_ne km r h1 h2]
      have hNe1 : (skipFin j r).val ≠ k.val := by
        rw [skipFin_val]
        by_cases hlt : r.val < j.val
        · rw [if_pos hlt]; exact Nat.ne_of_lt (Nat.lt_trans hlt hj)
        · rw [if_neg hlt]; intro hc; exact h1 (Nat.succ.inj (hc.trans hkm1.symm))
      have hNe2 : (skipFin j r).val ≠ k.val + 1 := by
        rw [skipFin_val]
        by_cases hlt : r.val < j.val
        · rw [if_pos hlt]; exact Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans hlt hj) (Nat.lt_succ_self k.val))
        · rw [if_neg hlt]; intro hc; exact h2 (Nat.succ.inj (hc.trans (congrArg Nat.succ hkm1.symm)))
      rw [swapAdjFin_of_ne k (skipFin j r) hNe1 hNe2]

private theorem skipFin_swap_gt {m : Nat} (k : Fin (m + 1)) (j : Fin (m + 2))
    (hj : k.val + 1 < j.val) (r : Fin (m + 1)) :
    skipFin j (swapAdjFin ⟨k.val, Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ j.isLt))⟩ r) =
      swapAdjFin k (skipFin j r) := by
  let kp : Fin m := ⟨k.val, Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ j.isLt))⟩
  apply fin_eq_of_val_eq
  by_cases h1 : r.val = k.val
  · have hr : r = ⟨kp.val, Nat.lt_trans kp.isLt (Nat.lt_succ_self m)⟩ := fin_eq_of_val_eq h1
    rw [hr, swapAdjFin_at_k kp]
    have hLt1 : kp.val + 1 < j.val := hj
    have hLt2 : kp.val < j.val := Nat.lt_trans (Nat.lt_succ_self k.val) hj
    have hlhs : (skipFin j ⟨kp.val + 1, Nat.succ_lt_succ kp.isLt⟩).val = k.val + 1 := by
      rw [skipFin_val, if_pos hLt1]
    have hSkipR : (skipFin j ⟨kp.val, Nat.lt_trans kp.isLt (Nat.lt_succ_self m)⟩).val = k.val := by
      rw [skipFin_val, if_pos hLt2]
    have hEq : skipFin j ⟨kp.val, Nat.lt_trans kp.isLt (Nat.lt_succ_self m)⟩ =
        ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ := fin_eq_of_val_eq hSkipR
    rw [hEq, swapAdjFin_at_k]
    exact hlhs
  · by_cases h2 : r.val = k.val + 1
    · have hr : r = ⟨kp.val + 1, Nat.succ_lt_succ kp.isLt⟩ := fin_eq_of_val_eq h2
      rw [hr, swapAdjFin_at_k1 kp]
      have hLt1 : kp.val < j.val := Nat.lt_trans (Nat.lt_succ_self k.val) hj
      have hLt2 : kp.val + 1 < j.val := hj
      have hlhs : (skipFin j ⟨kp.val, Nat.lt_trans kp.isLt (Nat.lt_succ_self m)⟩).val = k.val := by
        rw [skipFin_val, if_pos hLt1]
      have hSkipR : (skipFin j ⟨kp.val + 1, Nat.succ_lt_succ kp.isLt⟩).val = k.val + 1 := by
        rw [skipFin_val, if_pos hLt2]
      have hEq : skipFin j ⟨kp.val + 1, Nat.succ_lt_succ kp.isLt⟩ =
          ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := fin_eq_of_val_eq hSkipR
      rw [hEq, swapAdjFin_at_k1]
      exact hlhs
    · rw [swapAdjFin_of_ne kp r h1 h2]
      have hNe1 : (skipFin j r).val ≠ k.val := by
        rw [skipFin_val]
        by_cases hlt : r.val < j.val
        · rw [if_pos hlt]; exact h1
        · rw [if_neg hlt]
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self k.val) hj)
            (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ _)))
      have hNe2 : (skipFin j r).val ≠ k.val + 1 := by
        rw [skipFin_val]
        by_cases hlt : r.val < j.val
        · rw [if_pos hlt]; exact h2
        · rw [if_neg hlt]
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hj
            (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ _)))
      rw [swapAdjFin_of_ne k (skipFin j r) hNe1 hNe2]

private theorem skipFin_swap_at_k {m : Nat} (k : Fin (m + 1)) (r : Fin (m + 1)) :
    swapAdjFin k (skipFin ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ r) =
      skipFin ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ r := by
  apply fin_eq_of_val_eq
  by_cases hlt : r.val < k.val
  · have hlt1 : r.val < k.val + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k.val)
    have hSkipL : (skipFin ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ r).val = r.val := by
      rw [skipFin_val, if_pos hlt]
    have hSkipR : (skipFin ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ r).val = r.val := by
      rw [skipFin_val, if_pos hlt1]
    rw [swapAdjFin_of_ne k _ (hSkipL ▸ Nat.ne_of_lt hlt) (hSkipL ▸ Nat.ne_of_lt hlt1)]
    exact hSkipL.trans hSkipR.symm
  · by_cases heq : r.val = k.val
    · have hlt1 : r.val < k.val + 1 := by rw [heq]; exact Nat.lt_succ_self k.val
      have hSkipL : (skipFin ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ r).val = k.val + 1 := by
        rw [skipFin_val, if_neg hlt, heq]
      have hSkipR : (skipFin ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ r).val = k.val := by
        rw [skipFin_val, if_pos hlt1, heq]
      have hEq : skipFin ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ r =
          ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := fin_eq_of_val_eq hSkipL
      rw [hEq, swapAdjFin_at_k1]
      exact hSkipR.symm
    · have hgt : k.val < r.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      have hge1 : ¬ r.val < k.val + 1 := Nat.not_lt_of_ge hgt
      have hSkipL : (skipFin ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ r).val = r.val + 1 := by
        rw [skipFin_val, if_neg hlt]
      have hSkipR : (skipFin ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ r).val = r.val + 1 := by
        rw [skipFin_val, if_neg hge1]
      rw [swapAdjFin_of_ne k _
        (hSkipL ▸ Nat.ne_of_gt (Nat.lt_trans hgt (Nat.lt_succ_self r.val)))
        (hSkipL ▸ Nat.ne_of_gt (Nat.succ_lt_succ hgt))]
      exact hSkipL.trans hSkipR.symm

private theorem skipFin_swap_at_k1 {m : Nat} (k : Fin (m + 1)) (r : Fin (m + 1)) :
    swapAdjFin k (skipFin ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ r) =
      skipFin ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ r := by
  rw [← skipFin_swap_at_k k r, swapAdjFin_invol]

/-- Swapping adjacent columns `k` and `k + 1` negates `detMat`. -/
theorem detMat_swapAdjCol {F : Type u} [OrderedField F] :
    ∀ {n : Nat} (k : Fin n) (A : Fin (n + 1) → Fin (n + 1) → F),
      detMat (n + 1) (fun i j => A i (swapAdjFin k j)) = -(detMat (n + 1) A)
  | 0, k, _ => False.elim (not_lt_zero k.isLt)
  | m + 1, k, A => by
    unfold detMat
    rw [← finSum_swapAdj k (fun j =>
      altSign j.val * A ⟨0, Nat.succ_pos _⟩ (swapAdjFin k j) *
      detMat (m + 1) (subMatrix (fun i c => A i (swapAdjFin k c)) ⟨0, Nat.succ_pos _⟩ j))]
    rw [← finSum_neg]
    refine finSum_congr (fun j => ?_)
    rw [swapAdjFin_invol]
    by_cases hjLt : j.val < k.val
    · have hjFix : swapAdjFin k j = j :=
        swapAdjFin_of_ne k j (Nat.ne_of_lt hjLt)
          (Nat.ne_of_lt (Nat.lt_trans hjLt (Nat.lt_succ_self k.val)))
      rw [hjFix]
      have hkpos : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hjLt
      let km : Fin m := ⟨k.val - 1, cwNat_sub_one_lt hkpos k.isLt⟩
      have hSub : detMat (m + 1) (subMatrix (fun i c => A i (swapAdjFin k c)) ⟨0, Nat.succ_pos _⟩ j) =
          -(detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos _⟩ j)) := by
        have hEqM : detMat (m + 1) (subMatrix (fun i c => A i (swapAdjFin k c)) ⟨0, Nat.succ_pos _⟩ j) =
            detMat (m + 1) (fun r c => subMatrix A ⟨0, Nat.succ_pos _⟩ j r (swapAdjFin km c)) :=
          detMat_congr (m + 1) (fun r c =>
            congrArg (A (skipFin ⟨0, Nat.succ_pos _⟩ r)) (skipFin_swap_lt k j hjLt c).symm)
        rw [hEqM]
        exact detMat_swapAdjCol km (subMatrix A ⟨0, Nat.succ_pos _⟩ j)
      rw [hSub, mul_neg]
    · by_cases hjEq1 : j.val = k.val
      · have hj : j = ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩ := fin_eq_of_val_eq hjEq1
        rw [hj, swapAdjFin_at_k, altSign_succ]
        have hSub : detMat (m + 1) (subMatrix (fun i c => A i (swapAdjFin k c)) ⟨0, Nat.succ_pos _⟩
            ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) =
            detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos _⟩
              ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩) :=
          detMat_congr (m + 1) (fun r c =>
            congrArg (A (skipFin ⟨0, Nat.succ_pos _⟩ r)) (skipFin_swap_at_k1 k c))
        rw [hSub, neg_mul, neg_mul]
      · by_cases hjEq2 : j.val = k.val + 1
        · have hj : j = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := fin_eq_of_val_eq hjEq2
          rw [hj, swapAdjFin_at_k1]
          have hSign : (altSign k.val : F) = -(altSign (k.val + 1)) := by
            rw [altSign_succ, neg_neg]
          have hSub : detMat (m + 1) (subMatrix (fun i c => A i (swapAdjFin k c)) ⟨0, Nat.succ_pos _⟩
              ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩) =
              detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos _⟩
                ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) :=
            detMat_congr (m + 1) (fun r c =>
              congrArg (A (skipFin ⟨0, Nat.succ_pos _⟩ r)) (skipFin_swap_at_k k c))
          rw [hSign, hSub, neg_mul, neg_mul]
        · have hjGt : k.val + 1 < j.val :=
            Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjLt) (Ne.symm hjEq1)))
              (Ne.symm hjEq2)
          have hjFix : swapAdjFin k j = j := swapAdjFin_of_ne k j hjEq1 hjEq2
          rw [hjFix]
          let kp : Fin m := ⟨k.val, Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hjGt (Nat.le_of_lt_succ j.isLt))⟩
          have hSub : detMat (m + 1) (subMatrix (fun i c => A i (swapAdjFin k c)) ⟨0, Nat.succ_pos _⟩ j) =
              -(detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos _⟩ j)) := by
            have hEqM : detMat (m + 1) (subMatrix (fun i c => A i (swapAdjFin k c)) ⟨0, Nat.succ_pos _⟩ j) =
                detMat (m + 1) (fun r c => subMatrix A ⟨0, Nat.succ_pos _⟩ j r (swapAdjFin kp c)) :=
              detMat_congr (m + 1) (fun r c =>
                congrArg (A (skipFin ⟨0, Nat.succ_pos _⟩ r)) (skipFin_swap_gt k j hjGt c).symm)
            rw [hEqM]
            exact detMat_swapAdjCol kp (subMatrix A ⟨0, Nat.succ_pos _⟩ j)
          rw [hSub, mul_neg]

private theorem skipFin_zero {n : Nat} (i : Fin n) :
    skipFin (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) i = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
  apply fin_eq_of_val_eq
  rw [skipFin_val, if_neg (fun h => not_lt_zero h)]

/-- Sum over `skipFin j` equals sum over all indices with `j` set to `0`. -/
private theorem finSum_skipFin {F : Type u} [OrderedField F] :
    ∀ {n : Nat} (j : Fin (n + 1)) (g : Fin (n + 1) → F),
      finSum n (fun c => g (skipFin j c)) =
        finSum (n + 1) (fun k => if k = j then 0 else g k)
  | 0, j, g => by
    have hj : j = lastFin 0 := fin_eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    change (0 : F) = (0 : F) + (if lastFin 0 = j then 0 else g (lastFin 0))
    rw [hj, if_pos rfl, add_zero]
  | n + 1, j, g => by
    rcases lt_or_eq_of_lt_succ j.isLt with hlt | heq
    · let j' : Fin (n + 1) := ⟨j.val, hlt⟩
      have hCast : ∀ i : Fin n, skipFin j (castSuccFin i) = castSuccFin (skipFin j' i) := by
        intro i; apply fin_eq_of_val_eq
        change (skipFin j (castSuccFin i)).val = (skipFin j' i).val
        rw [skipFin_val, skipFin_val]
        by_cases hi : i.val < j.val
        · have hi' : (castSuccFin i).val < j.val := hi
          rw [if_pos hi', if_pos hi]; rfl
        · have hi' : ¬ (castSuccFin i).val < j.val := hi
          rw [if_neg hi', if_neg hi]; rfl
      have hLast : skipFin j (lastFin n) = lastFin (n + 1) := by
        apply fin_eq_of_val_eq
        rw [skipFin_val]
        change (if n < j.val then n else n + 1) = n + 1
        rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt_succ hlt))]
      have hNotEq : lastFin (n + 1) ≠ j := fun h =>
        Nat.ne_of_gt hlt (congrArg Fin.val h)
      change finSum n (fun i => g (skipFin j (castSuccFin i))) + g (skipFin j (lastFin n)) =
        finSum (n + 1) (fun i => if castSuccFin i = j then 0 else g (castSuccFin i)) +
          (if lastFin (n + 1) = j then 0 else g (lastFin (n + 1)))
      rw [hLast, if_neg hNotEq]
      have hLHS : finSum n (fun i => g (skipFin j (castSuccFin i))) =
          finSum n (fun i => g (castSuccFin (skipFin j' i))) :=
        finSum_congr (fun i => congrArg g (hCast i))
      rw [hLHS, finSum_skipFin j' (fun i => g (castSuccFin i))]
      have hRHS : finSum (n + 1) (fun i => if i = j' then 0 else g (castSuccFin i)) =
          finSum (n + 1) (fun i => if castSuccFin i = j then 0 else g (castSuccFin i)) :=
        finSum_congr (fun i => by
          by_cases h : i = j'
          · have h' : castSuccFin i = j := fin_eq_of_val_eq (by
              change i.val = j.val; rw [h])
            rw [if_pos h, if_pos h']
          · have h' : castSuccFin i ≠ j := fun hc => h (fin_eq_of_val_eq (by
              have hv : (castSuccFin i).val = j.val := congrArg Fin.val hc
              exact hv))
            rw [if_neg h, if_neg h'])
      rw [hRHS]
    · have hj : j = lastFin (n + 1) := fin_eq_of_val_eq heq
      rw [hj]
      have hCast : ∀ i : Fin (n + 1), skipFin (lastFin (n + 1)) i = castSuccFin i := by
        intro i; apply fin_eq_of_val_eq
        rw [skipFin_val]
        change (if i.val < n + 1 then i.val else i.val + 1) = i.val
        rw [if_pos i.isLt]
      change finSum (n + 1) (fun i => g (skipFin (lastFin (n + 1)) i)) =
        finSum (n + 1) (fun i => if castSuccFin i = lastFin (n + 1) then 0 else g (castSuccFin i)) +
          (if lastFin (n + 1) = lastFin (n + 1) then 0 else g (lastFin (n + 1)))
      rw [if_pos rfl, add_zero]
      exact finSum_congr (fun i => by
        rw [hCast i, if_neg (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))])

private theorem finSum_comm {F : Type u} [OrderedField F] :
    ∀ {m n : Nat} (f : Fin m → Fin n → F),
      finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => by
    change (0 : F) = finSum n (fun _ => 0)
    exact (finSum_zero n).symm
  | m + 1, n, f => by
    change finSum m (fun i => finSum n (fun j => f (castSuccFin i) j)) +
        finSum n (fun j => f (lastFin m) j) =
      finSum n (fun j => finSum m (fun i => f (castSuccFin i) j) + f (lastFin m) j)
    rw [finSum_comm (fun i j => f (castSuccFin i) j)]
    exact (finSum_add n (fun j => finSum m (fun i => f (castSuccFin i) j))
      (fun j => f (lastFin m) j)).symm

/-- Order-preserving embedding `Fin m → Fin (m + 2)` skipping two distinct indices `a` and `b`. -/
private def skipTwoFin {m : Nat} (a b : Fin (m + 2)) (s : Fin m) : Fin (m + 2) :=
  let lo := if a.val ≤ b.val then a else b
  let hi := if a.val ≤ b.val then b else a
  if _h1 : s.val < lo.val then
    ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))⟩
  else if _h2 : s.val + 1 < hi.val then
    ⟨s.val + 1, Nat.lt_trans (Nat.succ_lt_succ s.isLt) (Nat.lt_succ_self (m + 1))⟩
  else
    ⟨s.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ s.isLt)⟩

private theorem skipTwoFin_symm {m : Nat} (a b : Fin (m + 2)) (s : Fin m) :
    skipTwoFin a b s = skipTwoFin b a s := by
  unfold skipTwoFin
  by_cases h1 : a.val ≤ b.val
  · by_cases h2 : b.val ≤ a.val
    · have hab : a = b := fin_eq_of_val_eq (Nat.le_antisymm h1 h2)
      rw [hab]
    · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2]
  · have h2 : b.val ≤ a.val := Nat.le_of_not_le h1
    rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]

private theorem skipFin_skipFin_eq_skipTwoFin {m : Nat} (j : Fin (m + 2)) (c : Fin (m + 1)) (s : Fin m) :
    skipFin j (skipFin c s) = skipTwoFin j (skipFin j c) s := by
  apply fin_eq_of_val_eq
  unfold skipTwoFin
  by_cases hc : c.val < j.val
  · have hkVal : (skipFin j c).val = c.val := by rw [skipFin_val, if_pos hc]
    have hNotLe : ¬ j.val ≤ (skipFin j c).val := by rw [hkVal]; exact Nat.not_le_of_gt hc
    rw [if_neg hNotLe, if_neg hNotLe]
    by_cases hs1 : s.val < c.val
    · have hsj : s.val < j.val := Nat.lt_trans hs1 hc
      rw [skipFin_val, skipFin_val, if_pos hs1, if_pos hsj]
      rw [dif_pos (hkVal ▸ hs1)]
    · have hsc : ¬ s.val < (skipFin j c).val := by rw [hkVal]; exact hs1
      rw [dif_neg hsc]
      by_cases hs2 : s.val + 1 < j.val
      · rw [dif_pos hs2, skipFin_val, skipFin_val, if_neg hs1, if_pos hs2]
      · rw [dif_neg hs2, skipFin_val, skipFin_val, if_neg hs1, if_neg hs2]
  · have hjc : j.val ≤ c.val := Nat.le_of_not_lt hc
    have hkVal : (skipFin j c).val = c.val + 1 := by rw [skipFin_val, if_neg hc]
    have hLe : j.val ≤ (skipFin j c).val := by rw [hkVal]; exact Nat.le_trans hjc (Nat.le_succ _)
    rw [if_pos hLe, if_pos hLe]
    by_cases hs1 : s.val < j.val
    · rw [dif_pos hs1]
      have hsc : s.val < c.val := Nat.lt_of_lt_of_le hs1 hjc
      rw [skipFin_val, skipFin_val, if_pos hsc, if_pos hs1]
    · rw [dif_neg hs1]
      by_cases hs2 : s.val + 1 < (skipFin j c).val
      · rw [dif_pos hs2]
        have hsc : s.val < c.val := Nat.lt_of_succ_lt_succ (show s.val + 1 < c.val + 1 by rw [← hkVal]; exact hs2)
        rw [skipFin_val, skipFin_val, if_pos hsc, if_neg hs1]
      · rw [dif_neg hs2]
        have hsc : ¬ s.val < c.val := by
          intro h; exact hs2 (by rw [hkVal]; exact Nat.succ_lt_succ h)
        have hsj : ¬ s.val + 1 < j.val :=
          Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_lt hs1) (Nat.le_succ _))
        rw [skipFin_val, skipFin_val, if_neg hsc, if_neg hsj]

private def pairSign {F : Type u} [OrderedField F] {n : Nat} (j k : Fin n) : F :=
  if j.val < k.val then altSign j.val * altSign (k.val - 1)
  else altSign j.val * altSign k.val

private theorem pairSign_swap {F : Type u} [OrderedField F] {n : Nat}
    (j k : Fin n) (hNe : j ≠ k) :
    pairSign (F := F) k j = -(pairSign (F := F) j k) := by
  unfold pairSign
  by_cases hlt : j.val < k.val
  · have hNot : ¬ k.val < j.val := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
    rw [if_pos hlt, if_neg hNot]
    have hS : (altSign k.val : F) = -(altSign (k.val - 1)) := by
      have hk1 : k.val - 1 + 1 = k.val :=
        cwNat_sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
      calc (altSign k.val : F) = altSign (k.val - 1 + 1) := by rw [hk1]
        _ = -(altSign (k.val - 1)) := altSign_succ (k.val - 1)
    rw [hS, neg_mul, mul_comm (altSign (k.val - 1)) (altSign j.val)]
  · have hgt : k.val < j.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hNe (fin_eq_of_val_eq h.symm))
    rw [if_neg hlt, if_pos hgt]
    have hS : (altSign j.val : F) = -(altSign (j.val - 1)) := by
      have hj1 : j.val - 1 + 1 = j.val :=
        cwNat_sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt))
      calc (altSign j.val : F) = altSign (j.val - 1 + 1) := by rw [hj1]
        _ = -(altSign (j.val - 1)) := altSign_succ (j.val - 1)
    rw [hS, mul_comm (altSign k.val) (altSign (j.val - 1)), neg_mul]
    exact (neg_neg _).symm

private theorem detMat_expand_two_rows {F : Type u} [OrderedField F] {m : Nat}
    (A : Fin (m + 2) → Fin (m + 2) → F) :
    detMat (m + 2) A =
      finSum (m + 2) (fun j =>
        finSum (m + 2) (fun k =>
          if k = j then 0 else
            pairSign j k *
            A ⟨0, Nat.succ_pos _⟩ j *
            A ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ k *
            detMat m (fun r s =>
              A ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩
                (skipTwoFin j k s)))) := by
  change finSum (m + 2) (fun j =>
      altSign j.val * A ⟨0, Nat.succ_pos _⟩ j *
        detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos _⟩ j)) = _
  refine finSum_congr (fun j => ?_)
  have hDetStep : detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos _⟩ j) =
      finSum (m + 1) (fun c =>
        altSign c.val * subMatrix A ⟨0, Nat.succ_pos _⟩ j ⟨0, Nat.succ_pos m⟩ c *
        detMat m (subMatrix (subMatrix A ⟨0, Nat.succ_pos _⟩ j) ⟨0, Nat.succ_pos m⟩ c)) := rfl
  rw [hDetStep, finSum_mul_left]
  have hSkipRhs := finSum_skipFin j (fun k =>
    pairSign j k *
    A ⟨0, Nat.succ_pos _⟩ j *
    A ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ k *
    detMat m (fun r s =>
      A ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩
        (skipTwoFin j k s)))
  have hLhs : finSum (m + 1) (fun c =>
      altSign j.val * A ⟨0, Nat.succ_pos _⟩ j *
        (altSign c.val * subMatrix A ⟨0, Nat.succ_pos _⟩ j ⟨0, Nat.succ_pos m⟩ c *
          detMat m (subMatrix (subMatrix A ⟨0, Nat.succ_pos _⟩ j) ⟨0, Nat.succ_pos m⟩ c))) =
      finSum (m + 1) (fun c =>
        pairSign j (skipFin j c) *
        A ⟨0, Nat.succ_pos _⟩ j *
        A ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ (skipFin j c) *
        detMat m (fun r s =>
          A ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩
            (skipTwoFin j (skipFin j c) s))) := by
    refine finSum_congr (fun c => ?_)
    have hRow1 : skipFin ⟨0, Nat.succ_pos (m + 1)⟩ ⟨0, Nat.succ_pos m⟩ =
        ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ :=
      fin_eq_of_val_eq (congrArg Fin.val (skipFin_zero ⟨0, Nat.succ_pos m⟩))
    have hSub : detMat m (subMatrix (subMatrix A ⟨0, Nat.succ_pos _⟩ j) ⟨0, Nat.succ_pos m⟩ c) =
        detMat m (fun r s =>
          A ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩
            (skipTwoFin j (skipFin j c) s)) :=
      detMat_congr m (fun r s => by
        dsimp only [subMatrix]
        have hr : skipFin ⟨0, Nat.succ_pos (m + 1)⟩ (skipFin ⟨0, Nat.succ_pos m⟩ r) =
            ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩ := by
          apply fin_eq_of_val_eq; rw [skipFin_zero, skipFin_zero]
        rw [hr, skipFin_skipFin_eq_skipTwoFin])
    have hSign : (altSign j.val : F) * altSign c.val = pairSign j (skipFin j c) := by
      unfold pairSign
      by_cases hc : c.val < j.val
      · have hkVal : (skipFin j c).val = c.val := by rw [skipFin_val, if_pos hc]
        have hNot : ¬ j.val < (skipFin j c).val := by rw [hkVal]; exact Nat.not_lt_of_ge (Nat.le_of_lt hc)
        rw [if_neg hNot, hkVal]
      · have hjc : j.val ≤ c.val := Nat.le_of_not_lt hc
        have hkVal : (skipFin j c).val = c.val + 1 := by rw [skipFin_val, if_neg hc]
        have hLt : j.val < (skipFin j c).val := by rw [hkVal]; exact Nat.lt_succ_of_le hjc
        rw [if_pos hLt, hkVal]
        rfl
    dsimp only [subMatrix]
    rw [hRow1, hSub]
    let a0 : F := A ⟨0, Nat.succ_pos _⟩ j
    let a1 : F := A ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ (skipFin j c)
    let dm : F := detMat m (fun r s =>
      A ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩
        (skipTwoFin j (skipFin j c) s))
    calc (altSign j.val * a0) * ((altSign c.val * a1) * dm)
        = (altSign j.val * a0 * altSign c.val) * a1 * dm := by
            rw [← mul_assoc (altSign j.val * a0) (altSign c.val * a1) dm,
                ← mul_assoc (altSign j.val * a0) (altSign c.val) a1]
      _ = ((altSign j.val * altSign c.val) * a0) * a1 * dm := by
            rw [mul_assoc (altSign j.val) a0 (altSign c.val),
                mul_comm a0 (altSign c.val),
                ← mul_assoc (altSign j.val) (altSign c.val) a0]
      _ = pairSign j (skipFin j c) * a0 * a1 * dm := by rw [hSign]
  exact hLhs.trans hSkipRhs

/-- Swapping adjacent rows `k` and `k + 1` negates `detMat`. -/
theorem detMat_swapAdjRow {F : Type u} [OrderedField F] :
    ∀ {n : Nat} (k : Fin n) (A : Fin (n + 1) → Fin (n + 1) → F),
      detMat (n + 1) (fun i j => A (swapAdjFin k i) j) = -(detMat (n + 1) A)
  | 0, k, _ => False.elim (not_lt_zero k.isLt)
  | m + 1, k, A => by
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, Nat.succ_pos m⟩ := fin_eq_of_val_eq hk0
      rw [hk, detMat_expand_two_rows, detMat_expand_two_rows]
      have h0 : swapAdjFin ⟨0, Nat.succ_pos m⟩ ⟨0, Nat.succ_pos (m + 1)⟩ =
          ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ := swapAdjFin_at_k ⟨0, Nat.succ_pos m⟩
      have h1 : swapAdjFin ⟨0, Nat.succ_pos m⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ =
          ⟨0, Nat.succ_pos (m + 1)⟩ := swapAdjFin_at_k1 ⟨0, Nat.succ_pos m⟩
      have h2 : ∀ r : Fin m,
          swapAdjFin ⟨0, Nat.succ_pos m⟩ ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩ =
          ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩ := fun r =>
        swapAdjFin_of_ne ⟨0, Nat.succ_pos m⟩ _
          (Nat.ne_of_gt (Nat.succ_pos _))
          (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.succ_pos _)))
      rw [finSum_comm, ← finSum_neg]
      refine finSum_congr (fun c => ?_)
      rw [← finSum_neg]
      refine finSum_congr (fun j => ?_)
      by_cases hEq : c = j
      · rw [if_pos hEq, if_pos hEq.symm, neg_zero]
      · have hNe : j ≠ c := fun h => hEq h.symm
        rw [if_neg hEq, if_neg hNe, h0, h1]
        have hSub : detMat m (fun r s =>
            A (swapAdjFin ⟨0, Nat.succ_pos m⟩ ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩)
              (skipTwoFin j c s)) =
          detMat m (fun r s =>
            A ⟨r.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.isLt)⟩
              (skipTwoFin c j s)) :=
          detMat_congr m (fun r s => by rw [h2 r, skipTwoFin_symm])
        rw [hSub, pairSign_swap c j hEq]
        rw [neg_mul, neg_mul, neg_mul, mul_assoc (pairSign c j),
            mul_comm (A ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ j) (A ⟨0, Nat.succ_pos (m + 1)⟩ c),
            ← mul_assoc]
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      let km : Fin m := ⟨k.val - 1, cwNat_sub_one_lt hkpos k.isLt⟩
      unfold detMat
      rw [← finSum_neg]
      refine finSum_congr (fun j => ?_)
      have h0 : swapAdjFin k ⟨0, Nat.succ_pos (m + 1)⟩ = ⟨0, Nat.succ_pos (m + 1)⟩ :=
        swapAdjFin_of_ne k ⟨0, Nat.succ_pos (m + 1)⟩ (Ne.symm hk0) (Nat.ne_of_lt (Nat.succ_pos k.val))
      dsimp only []
      rw [h0]
      have hSub : detMat (m + 1) (subMatrix (fun i c => A (swapAdjFin k i) c) ⟨0, Nat.succ_pos _⟩ j) =
          -(detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos _⟩ j)) := by
        have hEqM : detMat (m + 1) (subMatrix (fun i c => A (swapAdjFin k i) c) ⟨0, Nat.succ_pos _⟩ j) =
            detMat (m + 1) (fun r c => subMatrix A ⟨0, Nat.succ_pos _⟩ j (swapAdjFin km r) c) :=
          detMat_congr (m + 1) (fun r c =>
            congrArg (fun x => A x (skipFin j c))
              (skipFin_swap_lt k ⟨0, Nat.succ_pos (m + 1)⟩ hkpos r).symm)
        rw [hEqM]
        exact detMat_swapAdjRow km (subMatrix A ⟨0, Nat.succ_pos _⟩ j)
      rw [hSub, mul_neg]

/-- Move index `p` to position `0`, preserving the relative order of all other indices. -/
def moveFrontFin {n : Nat} (p : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val = 0 then p else skipFin p ⟨i.val - 1, cwNat_sub_one_lt (Nat.pos_of_ne_zero h) i.isLt⟩

private theorem moveFrontFin_zero {n : Nat} (p : Fin (n + 1)) :
    moveFrontFin p ⟨0, Nat.succ_pos n⟩ = p := rfl

private theorem moveFrontFin_succ {n : Nat} (p : Fin (n + 1)) (r : Fin n) :
    moveFrontFin p ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ = skipFin p r := by
  unfold moveFrontFin
  rw [dif_neg (Nat.ne_of_gt (Nat.succ_pos r.val))]
  exact congrArg (skipFin p) (fin_eq_of_val_eq rfl)

private theorem detMat_moveRowFront_go {F : Type u} [OrderedField F] {n : Nat} :
    ∀ (k : Nat) (hk : k < n + 1) (B : Fin (n + 1) → Fin (n + 1) → F),
      detMat (n + 1) (fun i j => B (moveFrontFin ⟨k, hk⟩ i) j) = altSign k * detMat (n + 1) B
  | 0, hk, B => by
    have hId : ∀ i : Fin (n + 1), moveFrontFin ⟨0, hk⟩ i = i := fun i => by
      apply fin_eq_of_val_eq
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, Nat.succ_pos n⟩ := fin_eq_of_val_eq h0
        rw [hi, moveFrontFin_zero]
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
        let r : Fin n := ⟨i.val - 1, cwNat_sub_one_lt hpos i.isLt⟩
        have hi : i = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
          fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
        rw [hi, moveFrontFin_succ, skipFin_val, if_neg (fun h => not_lt_zero h)]
    rw [detMat_congr (n + 1) (fun i j => congrArg (fun r => B r j) (hId i))]
    exact (one_mul _).symm
  | k + 1, hk, B => by
    cases n with
    | zero =>
      exact False.elim (not_lt_zero (Nat.lt_of_succ_lt_succ hk))
    | succ m =>
      let pk : Fin (m + 1) := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hStep : ∀ i : Fin (m + 2),
          moveFrontFin ⟨k + 1, hk⟩ i = swapAdjFin pk (moveFrontFin ⟨k, Nat.lt_trans pk.isLt (Nat.lt_succ_self (m + 1))⟩ i) := by
        intro i
        apply fin_eq_of_val_eq
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, Nat.succ_pos (m + 1)⟩ := fin_eq_of_val_eq h0
          rw [hi, moveFrontFin_zero, moveFrontFin_zero, swapAdjFin_at_k pk]
        · have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
          let r : Fin (m + 1) := ⟨i.val - 1, cwNat_sub_one_lt hpos i.isLt⟩
          have hi : i = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
            fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
          rw [hi, moveFrontFin_succ, moveFrontFin_succ, skipFin_swap_at_k pk r]
      rw [detMat_congr (m + 2) (fun i j => congrArg (fun r => B r j) (hStep i))]
      have hIH := detMat_moveRowFront_go k (Nat.lt_trans pk.isLt (Nat.lt_succ_self (m + 1))) (fun i j => B (swapAdjFin pk i) j)
      rw [hIH, detMat_swapAdjRow pk B, altSign_succ, neg_mul]
      exact mul_neg (altSign k) (detMat (m + 2) B)

/-- Moving index `p` to position `0` via `p.val` adjacent swaps. -/
private theorem detMat_moveRowFront {F : Type u} [OrderedField F] {n : Nat}
    (p : Fin (n + 1)) (A : Fin (n + 1) → Fin (n + 1) → F) :
    detMat (n + 1) (fun i j => A (moveFrontFin p i) j) = altSign p.val * detMat (n + 1) A :=
  detMat_moveRowFront_go p.val p.isLt A

private theorem detMat_moveColFront_go {F : Type u} [OrderedField F] {n : Nat} :
    ∀ (k : Nat) (hk : k < n + 1) (B : Fin (n + 1) → Fin (n + 1) → F),
      detMat (n + 1) (fun i j => B i (moveFrontFin ⟨k, hk⟩ j)) = altSign k * detMat (n + 1) B
  | 0, hk, B => by
    have hId : ∀ j : Fin (n + 1), moveFrontFin ⟨0, hk⟩ j = j := fun j => by
      apply fin_eq_of_val_eq
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, Nat.succ_pos n⟩ := fin_eq_of_val_eq h0
        rw [hj, moveFrontFin_zero]
      · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
        let r : Fin n := ⟨j.val - 1, cwNat_sub_one_lt hpos j.isLt⟩
        have hj : j = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
          fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
        rw [hj, moveFrontFin_succ, skipFin_val, if_neg (fun h => not_lt_zero h)]
    rw [detMat_congr (n + 1) (fun i j => congrArg (B i) (hId j))]
    exact (one_mul _).symm
  | k + 1, hk, B => by
    cases n with
    | zero =>
      exact False.elim (not_lt_zero (Nat.lt_of_succ_lt_succ hk))
    | succ m =>
      let pk : Fin (m + 1) := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hStep : ∀ j : Fin (m + 2),
          moveFrontFin ⟨k + 1, hk⟩ j = swapAdjFin pk (moveFrontFin ⟨k, Nat.lt_trans pk.isLt (Nat.lt_succ_self (m + 1))⟩ j) := by
        intro j
        apply fin_eq_of_val_eq
        by_cases h0 : j.val = 0
        · have hj : j = ⟨0, Nat.succ_pos (m + 1)⟩ := fin_eq_of_val_eq h0
          rw [hj, moveFrontFin_zero, moveFrontFin_zero, swapAdjFin_at_k pk]
        · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
          let r : Fin (m + 1) := ⟨j.val - 1, cwNat_sub_one_lt hpos j.isLt⟩
          have hj : j = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
            fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
          rw [hj, moveFrontFin_succ, moveFrontFin_succ, skipFin_swap_at_k pk r]
      rw [detMat_congr (m + 2) (fun i j => congrArg (B i) (hStep j))]
      have hIH := detMat_moveColFront_go k (Nat.lt_trans pk.isLt (Nat.lt_succ_self (m + 1))) (fun i j => B i (swapAdjFin pk j))
      rw [hIH, detMat_swapAdjCol pk B, altSign_succ, neg_mul]
      exact mul_neg (altSign k) (detMat (m + 2) B)

private theorem detMat_moveColFront {F : Type u} [OrderedField F] {n : Nat}
    (p : Fin (n + 1)) (A : Fin (n + 1) → Fin (n + 1) → F) :
    detMat (n + 1) (fun i j => A i (moveFrontFin p j)) = altSign p.val * detMat (n + 1) A :=
  detMat_moveColFront_go p.val p.isLt A

/-- Moving both row `p` and column `p` to `(0, 0)` preserves `detMat` exactly. -/
theorem detMat_moveRowColFront {F : Type u} [OrderedField F] {n : Nat}
    (p : Fin (n + 1)) (A : Fin (n + 1) → Fin (n + 1) → F) :
    detMat (n + 1) (fun i j => A (moveFrontFin p i) (moveFrontFin p j)) = detMat (n + 1) A := by
  rw [detMat_moveRowFront p (fun i j => A i (moveFrontFin p j)),
      detMat_moveColFront p A, ← mul_assoc, altSign_mul_self, one_mul]

private theorem subMatrix_moveRowColFront {F : Type u} {n : Nat}
    (p : Fin (n + 1)) (A : Fin (n + 1) → Fin (n + 1) → F) :
    ∀ r c : Fin n,
      subMatrix (fun i j => A (moveFrontFin p i) (moveFrontFin p j)) ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ r c =
        subMatrix A p p r c := by
  intro r c
  dsimp only [subMatrix]
  rw [skipFin_zero, skipFin_zero, moveFrontFin_succ, moveFrontFin_succ]

/-- Additivity of `detMat` in row `0` (`0 funext`). -/
private theorem detMat_add_row0 {F : Type u} [OrderedField F] {n : Nat}
    (r1 r2 : Fin (n + 1) → F) (rest : Fin (n + 1) → Fin (n + 1) → F) :
    detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then r1 j + r2 j else rest i j) =
      detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then r1 j else rest i j) +
      detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then r2 j else rest i j) := by
  change finSum (n + 1) (fun j =>
      altSign j.val * (if (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ then r1 j + r2 j else rest _ j) *
      detMat n (subMatrix (fun i c => if i = ⟨0, Nat.succ_pos n⟩ then r1 c + r2 c else rest i c) ⟨0, Nat.succ_pos n⟩ j)) =
    finSum (n + 1) (fun j =>
      altSign j.val * (if (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ then r1 j else rest _ j) *
      detMat n (subMatrix (fun i c => if i = ⟨0, Nat.succ_pos n⟩ then r1 c else rest i c) ⟨0, Nat.succ_pos n⟩ j)) +
    finSum (n + 1) (fun j =>
      altSign j.val * (if (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ then r2 j else rest _ j) *
      detMat n (subMatrix (fun i c => if i = ⟨0, Nat.succ_pos n⟩ then r2 c else rest i c) ⟨0, Nat.succ_pos n⟩ j))
  rw [← finSum_add]
  refine finSum_congr (fun j => ?_)
  have hSub : ∀ f : Fin (n + 1) → F,
      detMat n (subMatrix (fun i c => if i = ⟨0, Nat.succ_pos n⟩ then f c else rest i c) ⟨0, Nat.succ_pos n⟩ j) =
      detMat n (subMatrix rest ⟨0, Nat.succ_pos n⟩ j) := fun f =>
    detMat_congr n (fun a b => by
      dsimp only [subMatrix]
      have hNe : skipFin ⟨0, Nat.succ_pos n⟩ a ≠ ⟨0, Nat.succ_pos n⟩ := by
        rw [skipFin_zero]; intro h; exact Nat.noConfusion (congrArg Fin.val h)
      rw [if_neg hNe])
  rw [if_pos rfl, if_pos rfl, if_pos rfl,
      hSub (fun c => r1 c + r2 c), hSub r1, hSub r2, mul_add, add_mul]

/-- Scaling row `0` by `c` scales `detMat` by `c` (`0 funext`). -/
private theorem detMat_smul_row0 {F : Type u} [OrderedField F] {n : Nat}
    (c : F) (r : Fin (n + 1) → F) (rest : Fin (n + 1) → Fin (n + 1) → F) :
    detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then c * r j else rest i j) =
      c * detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then r j else rest i j) := by
  change finSum (n + 1) (fun j =>
      altSign j.val * (if (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ then c * r j else rest _ j) *
      detMat n (subMatrix (fun i k => if i = ⟨0, Nat.succ_pos n⟩ then c * r k else rest i k) ⟨0, Nat.succ_pos n⟩ j)) =
    c * finSum (n + 1) (fun j =>
      altSign j.val * (if (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ then r j else rest _ j) *
      detMat n (subMatrix (fun i k => if i = ⟨0, Nat.succ_pos n⟩ then r k else rest i k) ⟨0, Nat.succ_pos n⟩ j))
  rw [finSum_mul_left]
  refine finSum_congr (fun j => ?_)
  have hSub : ∀ f : Fin (n + 1) → F,
      detMat n (subMatrix (fun i k => if i = ⟨0, Nat.succ_pos n⟩ then f k else rest i k) ⟨0, Nat.succ_pos n⟩ j) =
      detMat n (subMatrix rest ⟨0, Nat.succ_pos n⟩ j) := fun f =>
    detMat_congr n (fun a b => by
      dsimp only [subMatrix]
      have hNe : skipFin ⟨0, Nat.succ_pos n⟩ a ≠ ⟨0, Nat.succ_pos n⟩ := by
        rw [skipFin_zero]; intro h; exact Nat.noConfusion (congrArg Fin.val h)
      rw [if_neg hNe])
  rw [if_pos rfl, if_pos rfl, hSub (fun k => c * r k), hSub r]
  rw [← mul_assoc (altSign j.val), mul_comm (altSign j.val) c, mul_assoc c, mul_assoc c]

/-- Two equal distinct rows force `detMat = 0` (uses `2 ≠ 0` in `[OrderedField F]`). -/
private theorem detMat_eq_zero_of_eq_rows {F : Type u} [OrderedField F] {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → F) (p q : Fin (n + 1)) (hNe : p ≠ q)
    (hRow : ∀ j : Fin (n + 1), A p j = A q j) :
    detMat (n + 1) A = 0 := by
  have hTwoNz : (1 : F) + 1 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (le_of_lt OrderedField.zero_lt_one) OrderedField.zero_lt_one)
  have hMulCancel : ∀ {a b : F}, a * b = 0 → a ≠ 0 → b = 0 := fun {a b} hab ha => by
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel ha]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [hab]
      _ = 0 := mul_zero _
  have hZeroOfNeg : ∀ d : F, d = -d → d = 0 := fun d hd => by
    have h2d : ((1 : F) + 1) * d = 0 := by
      calc ((1 : F) + 1) * d = d + d := by rw [add_mul, one_mul]
        _ = d + (-d) := congrArg (d + ·) hd
        _ = 0 := add_neg_cancel d
    exact hMulCancel h2d hTwoNz
  -- Move row p to 0, then move row q (at index r+1) to 1, and swap rows 0 and 1!
  let B : Fin (n + 1) → Fin (n + 1) → F := fun i j => A (moveFrontFin p i) j
  have hB : detMat (n + 1) B = altSign p.val * detMat (n + 1) A := detMat_moveRowFront p A
  have hEqB : detMat (n + 1) B = 0 := by
    cases n with
    | zero =>
      exact False.elim (hNe (fin_eq_of_val_eq
        ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.isLt)).trans
         (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ q.isLt)).symm)))
    | succ m =>
      have hEx : ∃ r : Fin (m + 1), skipFin p r = q := by
        by_cases hlt : q.val < p.val
        · refine ⟨⟨q.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩, ?_⟩
          apply fin_eq_of_val_eq; rw [skipFin_val, if_pos hlt]
        · have hgt : p.val < q.val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hNe (fin_eq_of_val_eq h))
          have hpos : 0 < q.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
          refine ⟨⟨q.val - 1, cwNat_sub_one_lt hpos q.isLt⟩, ?_⟩
          apply fin_eq_of_val_eq; rw [skipFin_val]
          have hge : ¬ q.val - 1 < p.val := by
            intro hc
            have hle : q.val - 1 + 1 ≤ p.val := Nat.succ_le_of_lt hc
            rw [cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)] at hle
            exact Nat.not_lt_of_ge hle hgt
          rw [if_neg hge, cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)]
      obtain ⟨r, hr⟩ := hEx
      have hSame : ∀ j : Fin (m + 2), B ⟨0, Nat.succ_pos _⟩ j = B ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ j := by
        intro j
        dsimp only [B]
        rw [moveFrontFin_zero, moveFrontFin_succ, hr]
        exact hRow j
      let rec pushUp : ∀ (t : Nat) (ht : t < m + 1) (M : Fin (m + 2) → Fin (m + 2) → F),
          (∀ j : Fin (m + 2), M ⟨0, Nat.succ_pos _⟩ j = M ⟨t + 1, Nat.succ_lt_succ ht⟩ j) →
          detMat (m + 2) M = 0
        | 0, ht, M, hM => by
          have hSwap := detMat_swapAdjRow ⟨0, Nat.succ_pos m⟩ M
          have hEqM : detMat (m + 2) (fun i j => M (swapAdjFin ⟨0, Nat.succ_pos m⟩ i) j) = detMat (m + 2) M :=
            detMat_congr (m + 2) (fun i j => by
              by_cases h0 : i.val = 0
              · have hi : i = ⟨0, Nat.succ_pos (m + 1)⟩ := fin_eq_of_val_eq h0
                rw [hi, swapAdjFin_at_k ⟨0, Nat.succ_pos m⟩]; exact (hM j).symm
              · by_cases h1 : i.val = 1
                · have hi : i = ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ := fin_eq_of_val_eq h1
                  rw [hi, swapAdjFin_at_k1 ⟨0, Nat.succ_pos m⟩]; exact hM j
                · rw [swapAdjFin_of_ne ⟨0, Nat.succ_pos m⟩ i h0 h1])
          rw [hEqM] at hSwap
          exact hZeroOfNeg _ hSwap
        | t + 1, ht, M, hM => by
          let kt : Fin (m + 1) := ⟨t + 1, ht⟩
          have hSwap := detMat_swapAdjRow kt M
          have hEq0 : ∀ j, M (swapAdjFin kt ⟨0, Nat.succ_pos _⟩) j =
              M (swapAdjFin kt ⟨t + 1, Nat.succ_lt_succ (Nat.lt_trans (Nat.lt_succ_self t) ht)⟩) j := by
            intro j
            rw [swapAdjFin_of_ne kt _ (Nat.ne_of_lt (Nat.succ_pos t)) (Nat.ne_of_lt (Nat.succ_pos (t + 1))),
                swapAdjFin_at_k kt]
            exact hM j
          have h0 := pushUp t (Nat.lt_trans (Nat.lt_succ_self t) ht)
            (fun i j => M (swapAdjFin kt i) j) hEq0
          rw [hSwap] at h0
          have := congrArg Neg.neg h0
          rw [neg_neg, neg_zero] at this
          exact this
      exact pushUp r.val r.isLt B hSame
  rw [hEqB] at hB
  have hSignNz : (altSign p.val : F) ≠ 0 := fun h0 => by
    have h1 := altSign_mul_self (F := F) p.val
    rw [h0, zero_mul] at h1
    exact ne_of_gt OrderedField.zero_lt_one h1.symm
  exact hMulCancel hB.symm hSignNz

/-- Adding row `p` to row `q` (`p ≠ q`) preserves `detMat`. -/
theorem detMat_addRowToRow {F : Type u} [OrderedField F] {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → F) (p q : Fin (n + 1)) (hNe : p ≠ q) :
    detMat (n + 1) (fun i j => if i = q then A q j + A p j else A i j) = detMat (n + 1) A := by
  let B : Fin (n + 1) → Fin (n + 1) → F := fun i j => A (moveFrontFin q i) j
  let rest : Fin (n + 1) → Fin (n + 1) → F := fun i j => A (moveFrontFin q i) j
  have hL : detMat (n + 1) (fun i j =>
      (fun r c => if r = q then A q c + A p c else A r c) (moveFrontFin q i) j) =
      altSign q.val * detMat (n + 1) (fun i j => if i = q then A q j + A p j else A i j) :=
    detMat_moveRowFront q (fun r c => if r = q then A q c + A p c else A r c)
  have hSplit : detMat (n + 1) (fun i j =>
      (fun r c => if r = q then A q c + A p c else A r c) (moveFrontFin q i) j) =
      detMat (n + 1) B +
      detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then A p j else rest i j) := by
    have hEq1 : detMat (n + 1) (fun i j => (fun r c => if r = q then A q c + A p c else A r c) (moveFrontFin q i) j) =
        detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then A q j + A p j else rest i j) :=
      detMat_congr (n + 1) (fun i j => by
        by_cases h0 : i = ⟨0, Nat.succ_pos n⟩
        · dsimp only []
          rw [h0, moveFrontFin_zero, if_pos rfl, if_pos rfl]
        · have hNotQ : moveFrontFin q i ≠ q := by
            have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun hv => h0 (fin_eq_of_val_eq hv))
            let r : Fin n := ⟨i.val - 1, cwNat_sub_one_lt hpos i.isLt⟩
            have hi : i = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
              fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
            rw [hi, moveFrontFin_succ]
            intro hEq
            have hv := congrArg Fin.val hEq
            rw [skipFin_val] at hv
            by_cases hlt : r.val < q.val
            · rw [if_pos hlt] at hv; exact Nat.ne_of_lt hlt hv
            · rw [if_neg hlt] at hv; exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)) hv
          dsimp only []
          rw [if_neg h0, if_neg hNotQ])
    have hEq2 : detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then A q j else rest i j) =
        detMat (n + 1) B :=
      detMat_congr (n + 1) (fun i j => by
        by_cases h0 : i = ⟨0, Nat.succ_pos n⟩
        · dsimp only [B, rest]; rw [h0, if_pos rfl, moveFrontFin_zero]
        · dsimp only [B, rest]; rw [if_neg h0])
    rw [hEq1, detMat_add_row0, hEq2]
  have hZero : detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then A p j else rest i j) = 0 := by
    have hEx : ∃ k : Fin (n + 1), k ≠ ⟨0, Nat.succ_pos n⟩ ∧ moveFrontFin q k = p := by
      by_cases hlt : p.val < q.val
      · let rp : Fin n := ⟨p.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ q.isLt)⟩
        refine ⟨⟨rp.val + 1, Nat.succ_lt_succ rp.isLt⟩,
          fun h => Nat.noConfusion (congrArg Fin.val h), ?_⟩
        rw [moveFrontFin_succ q rp]; apply fin_eq_of_val_eq; rw [skipFin_val, if_pos hlt]
      · have hgt : q.val < p.val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hNe (fin_eq_of_val_eq h.symm))
        have hpos : 0 < p.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        let r : Fin n := ⟨p.val - 1, cwNat_sub_one_lt hpos p.isLt⟩
        refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, fun h => Nat.noConfusion (congrArg Fin.val h), ?_⟩
        rw [moveFrontFin_succ]; apply fin_eq_of_val_eq; rw [skipFin_val]
        have hge : ¬ r.val < q.val := by
          intro hc
          have hle : r.val + 1 ≤ q.val := Nat.succ_le_of_lt hc
          dsimp only [r] at hle
          rw [cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)] at hle
          exact Nat.not_lt_of_ge hle hgt
        rw [if_neg hge]
        exact cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)
    obtain ⟨k, hkNe, hkEq⟩ := hEx
    exact detMat_eq_zero_of_eq_rows _ ⟨0, Nat.succ_pos n⟩ k hkNe.symm (fun j => by
      dsimp only [rest]; rw [if_pos rfl, if_neg hkNe, hkEq])
  rw [hSplit, hZero, add_zero] at hL
  have hB : detMat (n + 1) B = altSign q.val * detMat (n + 1) A := detMat_moveRowFront q A
  rw [hB] at hL
  calc detMat (n + 1) (fun i j => if i = q then A q j + A p j else A i j)
      = 1 * detMat (n + 1) (fun i j => if i = q then A q j + A p j else A i j) := (one_mul _).symm
    _ = (altSign q.val * altSign q.val) * detMat (n + 1) (fun i j => if i = q then A q j + A p j else A i j) := by
        rw [altSign_mul_self]
    _ = altSign q.val * (altSign q.val * detMat (n + 1) (fun i j => if i = q then A q j + A p j else A i j)) :=
        mul_assoc _ _ _
    _ = altSign q.val * (altSign q.val * detMat (n + 1) A) := congrArg (altSign q.val * ·) hL.symm
    _ = (altSign q.val * altSign q.val) * detMat (n + 1) A := (mul_assoc _ _ _).symm
    _ = 1 * detMat (n + 1) A := by rw [altSign_mul_self]
    _ = detMat (n + 1) A := one_mul _

private theorem finSum_eq_single {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin (n + 1) → F) (k : Fin (n + 1)),
      (∀ j : Fin (n + 1), j ≠ k → f j = 0) →
      finSum (n + 1) f = f k
  | 0, f, k, _ => by
    change (0 : F) + f ⟨0, Nat.succ_pos 0⟩ = f k
    have hk : k = ⟨0, Nat.succ_pos 0⟩ :=
      fin_eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
    rw [zero_add, hk]
  | n + 1, f, k, hZero => by
    change finSum (n + 1) (fun i => f (castSuccFin i)) + f (lastFin (n + 1)) = f k
    rcases lt_or_eq_of_lt_succ k.isLt with hkLt | hkEq
    · let km : Fin (n + 1) := ⟨k.val, hkLt⟩
      have hLast : f (lastFin (n + 1)) = 0 :=
        hZero (lastFin (n + 1)) (fun h => Nat.ne_of_gt hkLt (congrArg Fin.val h))
      have hInit := finSum_eq_single n (fun i => f (castSuccFin i)) km (fun j hj =>
        hZero (castSuccFin j) (fun h => hj (fin_eq_of_val_eq (by
          have hv := congrArg Fin.val h
          exact hv))))
      rw [hInit, hLast, add_zero]
      exact congrArg f (fin_eq_of_val_eq rfl)
    · have hkLast : k = lastFin (n + 1) := fin_eq_of_val_eq hkEq
      have hSumZero : finSum (n + 1) (fun i => f (castSuccFin i)) = 0 := by
        calc finSum (n + 1) (fun i => f (castSuccFin i))
            = finSum (n + 1) (fun _ => (0 : F)) :=
                finSum_congr (fun i =>
                  hZero (castSuccFin i) (fun h => Nat.ne_of_lt i.isLt (by
                    have hv := congrArg Fin.val h
                    change i.val = k.val at hv
                    rw [hkEq] at hv; exact hv)))
          _ = 0 := finSum_zero (n + 1)
      rw [hSumZero, zero_add, hkLast]

/-- Rank-1 diagonal update at `(p, p)` splits linearly into `det B + w * det (B_{p,p})`. -/
theorem detMat_add_diag_at {F : Type u} [OrderedField F] {n : Nat}
    (B : Fin (n + 1) → Fin (n + 1) → F) (p : Fin (n + 1)) (w : F) :
    detMat (n + 1) (fun i j => B i j + if i = p ∧ j = p then w else 0) =
      detMat (n + 1) B + w * detMat n (subMatrix B p p) := by
  let B' : Fin (n + 1) → Fin (n + 1) → F := fun i j => B (moveFrontFin p i) (moveFrontFin p j)
  have hL : detMat (n + 1) (fun i j => B i j + if i = p ∧ j = p then w else 0) =
      detMat (n + 1) (fun i j =>
        if i = ⟨0, Nat.succ_pos n⟩
        then B' ⟨0, Nat.succ_pos n⟩ j + (if j = ⟨0, Nat.succ_pos n⟩ then w else 0)
        else B' i j) := by
    rw [← detMat_moveRowColFront p (fun i j => B i j + if i = p ∧ j = p then w else 0)]
    refine detMat_congr (n + 1) (fun i j => ?_)
    have hInj : ∀ x : Fin (n + 1), moveFrontFin p x = p ↔ x = ⟨0, Nat.succ_pos n⟩ := fun x =>
      ⟨fun hx => by
        by_cases h0 : x = ⟨0, Nat.succ_pos n⟩
        · exact h0
        · have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun hv => h0 (fin_eq_of_val_eq hv))
          let r : Fin n := ⟨x.val - 1, cwNat_sub_one_lt hpos x.isLt⟩
          have hi : x = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
            fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
          rw [hi, moveFrontFin_succ] at hx
          have hv := congrArg Fin.val hx
          rw [skipFin_val] at hv
          by_cases hlt : r.val < p.val
          · rw [if_pos hlt] at hv; exact False.elim (Nat.ne_of_lt hlt hv)
          · rw [if_neg hlt] at hv; exact False.elim (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)) hv),
       fun hx => by rw [hx, moveFrontFin_zero]⟩
    by_cases h0 : i = ⟨0, Nat.succ_pos n⟩
    · rw [h0, if_pos rfl, moveFrontFin_zero]
      by_cases hj0 : j = ⟨0, Nat.succ_pos n⟩
      · rw [hj0, moveFrontFin_zero, if_pos ⟨rfl, rfl⟩, if_pos rfl]
        change B p p + w = B (moveFrontFin p ⟨0, Nat.succ_pos n⟩) (moveFrontFin p ⟨0, Nat.succ_pos n⟩) + w
        rw [moveFrontFin_zero]
      · have hNotP : moveFrontFin p j ≠ p := fun hc => hj0 ((hInj j).mp hc)
        rw [if_neg (fun hc => hNotP hc.2), if_neg hj0]
        change B p (moveFrontFin p j) + 0 = B (moveFrontFin p ⟨0, Nat.succ_pos n⟩) (moveFrontFin p j) + 0
        rw [moveFrontFin_zero]
    · have hNotP : moveFrontFin p i ≠ p := fun hc => h0 ((hInj i).mp hc)
      rw [if_neg h0, if_neg (fun hc => hNotP hc.1), add_zero]
  rw [hL, detMat_add_row0]
  have h1 : detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then B' ⟨0, Nat.succ_pos n⟩ j else B' i j) =
      detMat (n + 1) B := by
    rw [← detMat_moveRowColFront p B]
    exact detMat_congr (n + 1) (fun i j => by
      by_cases h0 : i = ⟨0, Nat.succ_pos n⟩
      · rw [h0, if_pos rfl]
      · rw [if_neg h0])
  have h2 : detMat (n + 1) (fun i j =>
      if i = ⟨0, Nat.succ_pos n⟩ then (if j = ⟨0, Nat.succ_pos n⟩ then w else 0) else B' i j) =
      w * detMat n (subMatrix B p p) := by
    change finSum (n + 1) (fun j =>
      altSign j.val * (if (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ then
        (if j = ⟨0, Nat.succ_pos n⟩ then w else 0) else B' ⟨0, Nat.succ_pos n⟩ j) *
      detMat n (subMatrix (fun i k =>
        if i = ⟨0, Nat.succ_pos n⟩ then (if k = ⟨0, Nat.succ_pos n⟩ then w else 0) else B' i k)
        ⟨0, Nat.succ_pos n⟩ j)) = w * detMat n (subMatrix B p p)
    rw [finSum_eq_single n (fun j =>
      altSign j.val * (if (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ then
        (if j = ⟨0, Nat.succ_pos n⟩ then w else 0) else B' ⟨0, Nat.succ_pos n⟩ j) *
      detMat n (subMatrix (fun i k =>
        if i = ⟨0, Nat.succ_pos n⟩ then (if k = ⟨0, Nat.succ_pos n⟩ then w else 0) else B' i k)
        ⟨0, Nat.succ_pos n⟩ j)) ⟨0, Nat.succ_pos n⟩ (fun j hj => by
      dsimp only []
      rw [if_pos rfl, if_neg hj, mul_zero, zero_mul])]
    dsimp only []
    rw [if_pos rfl, if_pos rfl]
    have hSign0 : (altSign 0 : F) = 1 := rfl
    rw [hSign0, one_mul]
    refine congrArg (w * ·) (detMat_congr n (fun r c => ?_))
    have hNe : skipFin ⟨0, Nat.succ_pos n⟩ r ≠ ⟨0, Nat.succ_pos n⟩ := by
      rw [skipFin_zero]; intro h; exact Nat.noConfusion (congrArg Fin.val h)
    change (if skipFin ⟨0, Nat.succ_pos n⟩ r = ⟨0, Nat.succ_pos n⟩
        then (if skipFin ⟨0, Nat.succ_pos n⟩ c = ⟨0, Nat.succ_pos n⟩ then w else 0)
        else B' (skipFin ⟨0, Nat.succ_pos n⟩ r) (skipFin ⟨0, Nat.succ_pos n⟩ c)) =
      subMatrix B p p r c
    rw [if_neg hNe]
    exact subMatrix_moveRowColFront p B r c
  rw [h1, h2]

/-- Split a `finSum (n + 1)` into its `0`-th term plus the tail over `Fin n`. -/
private theorem finSum_succ_head {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin (n + 1) → F),
      finSum (n + 1) f =
        f ⟨0, Nat.succ_pos n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f => by
    change (0 : F) + f ⟨0, Nat.succ_pos 0⟩ = f ⟨0, Nat.succ_pos 0⟩ + 0
    rw [zero_add, add_zero]
  | n + 1, f => by
    change finSum (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
           f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
           f ⟨0, Nat.succ_pos (n + 1)⟩ +
           (finSum n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
            f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [finSum_succ_head n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), add_assoc]

/-- Helper: `skipFin (i+1) ⟨0, _⟩ = ⟨0, _⟩`. -/
private theorem skipFin_succ_zero {n : Nat} (i : Fin (n + 1)) :
    skipFin ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos n⟩ =
      ⟨0, Nat.succ_pos (n + 1)⟩ := by
  apply fin_eq_of_val_eq
  rw [skipFin_val, if_pos (Nat.succ_pos i.val)]

/-- Helper: `skipFin (i+1) (j+1) = (skipFin i j) + 1`. -/
private theorem skipFin_succ_succ {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    skipFin ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
      ⟨(skipFin i j).val + 1, Nat.succ_lt_succ (skipFin i j).isLt⟩ := by
  apply fin_eq_of_val_eq
  have hL := skipFin_val ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hR := skipFin_val i j
  dsimp only [] at hL hR ⊢
  by_cases h : j.val < i.val
  · rw [if_pos (Nat.succ_lt_succ h)] at hL
    rw [if_pos h] at hR
    rw [hL, hR]
  · rw [if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))] at hL
    rw [if_neg h] at hR
    rw [hL, hR]

/-- Cofactor expansion of `detMat` along column `0`. -/
theorem detMat_expand_col0 {F : Type u} [OrderedField F] :
    ∀ {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → F),
      detMat (n + 1) A =
        finSum (n + 1) (fun i => altSign i.val * A i ⟨0, Nat.succ_pos n⟩ *
          detMat n (subMatrix A i ⟨0, Nat.succ_pos n⟩))
  | 0, _ => rfl
  | m + 1, A => by
    let f0 : Fin (m + 2) → F := fun j =>
      altSign j.val * A ⟨0, Nat.succ_pos (m + 1)⟩ j *
        detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos (m + 1)⟩ j)
    have hL : detMat (m + 2) A = finSum (m + 2) f0 := rfl
    rw [hL, finSum_succ_head (m + 1) f0, finSum_succ_head (m + 1)]
    refine congrArg (f0 ⟨0, Nat.succ_pos (m + 1)⟩ + ·) ?_
    have hExpand : ∀ j : Fin (m + 1),
        f0 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
          finSum (m + 1) (fun i =>
            altSign (j.val + 1) * A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
            (altSign i.val * A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩ *
             detMat m (subMatrix (subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩)
               ⟨0, Nat.succ_pos m⟩ j))) := by
      intro j
      dsimp only [f0]
      rw [detMat_expand_col0 (subMatrix A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
      rw [finSum_mul_left]
      refine finSum_congr (fun i => ?_)
      refine congrArg ((altSign (j.val + 1) * A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) * ·) ?_
      have hEnt : subMatrix A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i
          ⟨0, Nat.succ_pos m⟩ =
          A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩ := by
        dsimp only [subMatrix]
        rw [skipFin_zero, skipFin_succ_zero]
      rw [hEnt]
      refine congrArg ((altSign i.val * A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩) * ·) ?_
      refine detMat_congr m (fun r c => ?_)
      dsimp only [subMatrix]
      rw [skipFin_zero, skipFin_zero, skipFin_succ_succ,
          skipFin_zero r, skipFin_succ_succ i r, skipFin_zero (skipFin j c)]
    calc finSum (m + 1) (fun j => f0 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        = finSum (m + 1) (fun j => finSum (m + 1) (fun i =>
            altSign (j.val + 1) * A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
            (altSign i.val * A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩ *
             detMat m (subMatrix (subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩)
               ⟨0, Nat.succ_pos m⟩ j)))) := finSum_congr hExpand
      _ = finSum (m + 1) (fun i => finSum (m + 1) (fun j =>
            altSign (j.val + 1) * A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
            (altSign i.val * A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩ *
             detMat m (subMatrix (subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩)
               ⟨0, Nat.succ_pos m⟩ j)))) := finSum_comm _
      _ = finSum (m + 1) (fun i =>
            altSign (i.val + 1) * A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩ *
            detMat (m + 1) (subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩)) := by
          refine finSum_congr (fun i => ?_)
          change _ = altSign (i.val + 1) * A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩ *
            finSum (m + 1) (fun j => altSign j.val *
              subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩ ⟨0, Nat.succ_pos m⟩ j *
              detMat m (subMatrix (subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩)
                ⟨0, Nat.succ_pos m⟩ j))
          rw [finSum_mul_left]
          refine finSum_congr (fun j => ?_)
          have hSub0 : subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩
              ⟨0, Nat.succ_pos m⟩ j =
              A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
            dsimp only [subMatrix]
            rw [skipFin_succ_zero, skipFin_zero]
          rw [hSub0]
          have hS : (altSign (j.val + 1) : F) * altSign i.val = altSign (i.val + 1) * altSign j.val := by
            rw [altSign_succ, altSign_succ, neg_mul, neg_mul, mul_comm (altSign j.val) (altSign i.val)]
          let a0j : F := A ⟨0, Nat.succ_pos (m + 1)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          let ai0 : F := A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩
          let dm : F := detMat m (subMatrix (subMatrix A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.succ_pos (m + 1)⟩)
            ⟨0, Nat.succ_pos m⟩ j)
          calc altSign (j.val + 1) * a0j * (altSign i.val * ai0 * dm)
              = altSign (j.val + 1) * (a0j * (altSign i.val * (ai0 * dm))) := by
                  rw [mul_assoc (altSign i.val) ai0 dm, mul_assoc (altSign (j.val + 1)) a0j]
            _ = (altSign (j.val + 1) * altSign i.val) * (a0j * (ai0 * dm)) := by
                  rw [← mul_assoc a0j (altSign i.val) (ai0 * dm),
                      mul_comm a0j (altSign i.val),
                      mul_assoc (altSign i.val) a0j (ai0 * dm),
                      ← mul_assoc (altSign (j.val + 1)) (altSign i.val)]
            _ = (altSign (i.val + 1) * altSign j.val) * (ai0 * (a0j * dm)) := by
                  rw [hS, ← mul_assoc a0j ai0 dm, mul_comm a0j ai0, mul_assoc ai0 a0j dm]
            _ = altSign (i.val + 1) * (altSign j.val * (ai0 * (a0j * dm))) :=
                  mul_assoc (altSign (i.val + 1)) (altSign j.val) (ai0 * (a0j * dm))
            _ = altSign (i.val + 1) * (ai0 * (altSign j.val * (a0j * dm))) := by
                  rw [← mul_assoc (altSign j.val) ai0 (a0j * dm),
                      mul_comm (altSign j.val) ai0,
                      mul_assoc ai0 (altSign j.val) (a0j * dm)]
            _ = altSign (i.val + 1) * ai0 * (altSign j.val * a0j * dm) := by
                  rw [← mul_assoc (altSign j.val) a0j dm,
                      ← mul_assoc (altSign (i.val + 1)) ai0 (altSign j.val * a0j * dm)]

/-- **Transpose invariance of `detMat`**: `detMat n Aᵀ = detMat n A`. -/
theorem detMat_transpose {F : Type u} [OrderedField F] :
    ∀ {n : Nat} (A : Fin n → Fin n → F),
      detMat n (fun i j => A j i) = detMat n A
  | 0, _ => rfl
  | m + 1, A => by
    rw [detMat_expand_col0 (fun i j => A j i)]
    change finSum (m + 1) _ = finSum (m + 1) _
    refine finSum_congr (fun i => ?_)
    exact congrArg ((altSign i.val * A ⟨0, Nat.succ_pos m⟩ i) * ·)
      (detMat_transpose (subMatrix A ⟨0, Nat.succ_pos m⟩ i))

/-- Adding column `p` to column `q` (`p ≠ q`) preserves `detMat`. -/
theorem detMat_addColToCol {F : Type u} [OrderedField F] {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → F) (p q : Fin (n + 1)) (hNe : p ≠ q) :
    detMat (n + 1) (fun i j => if j = q then A i q + A i p else A i j) = detMat (n + 1) A := by
  rw [← detMat_transpose (fun i j => if j = q then A i q + A i p else A i j),
      ← detMat_transpose A]
  exact detMat_addRowToRow (fun i j => A j i) p q hNe

/-- Adding `c` times row `p` to row `q` (`p ≠ q`) preserves `detMat`. -/
theorem detMat_addRowScaledToRow {F : Type u} [OrderedField F] {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → F) (c : F) (p q : Fin (n + 1)) (hNe : p ≠ q) :
    detMat (n + 1) (fun i j => if i = q then A q j + c * A p j else A i j) = detMat (n + 1) A := by
  let B : Fin (n + 1) → Fin (n + 1) → F := fun i j => A (moveFrontFin q i) j
  let rest : Fin (n + 1) → Fin (n + 1) → F := fun i j => A (moveFrontFin q i) j
  have hL : detMat (n + 1) (fun i j =>
      (fun r k => if r = q then A q k + c * A p k else A r k) (moveFrontFin q i) j) =
      altSign q.val * detMat (n + 1) (fun i j => if i = q then A q j + c * A p j else A i j) :=
    detMat_moveRowFront q (fun r k => if r = q then A q k + c * A p k else A r k)
  have hEq1 : detMat (n + 1) (fun i j =>
      (fun r k => if r = q then A q k + c * A p k else A r k) (moveFrontFin q i) j) =
      detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then A q j + c * A p j else rest i j) :=
    detMat_congr (n + 1) (fun i j => by
      by_cases h0 : i = ⟨0, Nat.succ_pos n⟩
      · dsimp only []; rw [h0, moveFrontFin_zero, if_pos rfl, if_pos rfl]
      · have hNotQ : moveFrontFin q i ≠ q := by
          have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun hv => h0 (fin_eq_of_val_eq hv))
          let r : Fin n := ⟨i.val - 1, cwNat_sub_one_lt hpos i.isLt⟩
          have hi : i = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
            fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
          rw [hi, moveFrontFin_succ]
          intro hEq
          have hv := congrArg Fin.val hEq
          rw [skipFin_val] at hv
          by_cases hlt : r.val < q.val
          · rw [if_pos hlt] at hv; exact Nat.ne_of_lt hlt hv
          · rw [if_neg hlt] at hv; exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)) hv
        dsimp only []; rw [if_neg h0, if_neg hNotQ])
  have hEq2 : detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then A q j else rest i j) =
      detMat (n + 1) B :=
    detMat_congr (n + 1) (fun i j => by
      by_cases h0 : i = ⟨0, Nat.succ_pos n⟩
      · dsimp only [B, rest]; rw [if_pos h0, h0, moveFrontFin_zero]
      · dsimp only [B, rest]; rw [if_neg h0])
  have hPZero : detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then A p j else rest i j) = 0 := by
    let rp : Fin n := ⟨if p.val < q.val then p.val else p.val - 1, by
      by_cases hlt : p.val < q.val
      · rw [if_pos hlt]; exact Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ q.isLt)
      · rw [if_neg hlt]
        have hgt : q.val < p.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun he => hNe (fin_eq_of_val_eq he.symm))
        exact cwNat_sub_one_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) p.isLt⟩
    have hSkipRp : skipFin q rp = p := by
      apply fin_eq_of_val_eq; rw [skipFin_val]
      by_cases hlt : p.val < q.val
      · have hrp : rp.val = p.val := by dsimp only [rp]; rw [if_pos hlt]
        rw [hrp, if_pos hlt]
      · have hgt : q.val < p.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun he => hNe (fin_eq_of_val_eq he.symm))
        have hrp : rp.val = p.val - 1 := by dsimp only [rp]; rw [if_neg hlt]
        have hNotLt : ¬ rp.val < q.val := by
          rw [hrp]
          exact Nat.not_lt_of_ge (by
            have h1 : q.val + 1 ≤ p.val - 1 + 1 := by
              rw [cwNat_sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt))]
              exact Nat.succ_le_of_lt hgt
            exact Nat.le_of_succ_le_succ h1)
        rw [if_neg hNotLt, hrp,
            cwNat_sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt))]
    let idxP : Fin (n + 1) := ⟨rp.val + 1, Nat.succ_lt_succ rp.isLt⟩
    have hNe0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ≠ idxP :=
      fun hc => Nat.noConfusion (congrArg Fin.val hc)
    exact detMat_eq_zero_of_eq_rows _ ⟨0, Nat.succ_pos n⟩ idxP hNe0 (fun j => by
      rw [if_pos rfl, if_neg hNe0.symm]
      change A p j = A (moveFrontFin q ⟨rp.val + 1, Nat.succ_lt_succ rp.isLt⟩) j
      rw [moveFrontFin_succ q rp, hSkipRp])
  have hB : detMat (n + 1) B = altSign q.val * detMat (n + 1) A := detMat_moveRowFront q A
  calc detMat (n + 1) (fun i j => if i = q then A q j + c * A p j else A i j)
      = altSign q.val * (altSign q.val * detMat (n + 1) (fun i j => if i = q then A q j + c * A p j else A i j)) := by
          rw [← mul_assoc, altSign_mul_self, one_mul]
    _ = altSign q.val * (detMat (n + 1) B + c * 0) := by
          rw [← hL, hEq1, detMat_add_row0, hEq2, detMat_smul_row0, hPZero]
    _ = altSign q.val * (altSign q.val * detMat (n + 1) A) := by
          rw [mul_zero, add_zero, hB]
    _ = detMat (n + 1) A := by rw [← mul_assoc, altSign_mul_self, one_mul]

/-- Adding `c` times column `p` to column `q` (`p ≠ q`) preserves `detMat`. -/
theorem detMat_addColScaledToCol {F : Type u} [OrderedField F] {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → F) (c : F) (p q : Fin (n + 1)) (hNe : p ≠ q) :
    detMat (n + 1) (fun i j => if j = q then A i q + c * A i p else A i j) = detMat (n + 1) A := by
  rw [← detMat_transpose (fun i j => if j = q then A i q + c * A i p else A i j),
      ← detMat_transpose A]
  exact detMat_addRowScaledToRow (fun i j => A j i) c p q hNe

/-- Replacing row `0` by a linear combination of rows `1..n` and row `0`:
    `det (∑_{k < m} x_k * r_k ; rest) = ∑_{k < m} x_k * det (r_k ; rest)`. -/
private theorem detMat_row0_finSum {F : Type u} [OrderedField F] {n : Nat} :
    ∀ (m : Nat) (x : Fin m → F) (r : Fin m → Fin (n + 1) → F)
      (rest : Fin (n + 1) → Fin (n + 1) → F),
      detMat (n + 1) (fun i j =>
        if i = ⟨0, Nat.succ_pos n⟩ then finSum m (fun k => x k * r k j) else rest i j) =
        finSum m (fun k => x k *
          detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then r k j else rest i j))
  | 0, _, _, rest => by
    let M0 : Fin (n + 1) → Fin (n + 1) → F :=
      fun i j => if i = ⟨0, Nat.succ_pos n⟩ then (0 : F) else rest i j
    change finSum (n + 1) (fun j =>
        altSign j.val * M0 ⟨0, Nat.succ_pos n⟩ j * detMat n (subMatrix M0 ⟨0, Nat.succ_pos n⟩ j)) = 0
    have hZ : ∀ j : Fin (n + 1),
        altSign j.val * M0 ⟨0, Nat.succ_pos n⟩ j * detMat n (subMatrix M0 ⟨0, Nat.succ_pos n⟩ j) = 0 :=
      fun j => by
        have hM0 : M0 ⟨0, Nat.succ_pos n⟩ j = 0 := if_pos rfl
        rw [hM0, mul_zero, zero_mul]
    exact (finSum_congr hZ).trans (finSum_zero (n + 1))
  | m + 1, x, r, rest => by
    change detMat (n + 1) (fun i j =>
      if i = ⟨0, Nat.succ_pos n⟩ then
        finSum m (fun k => x (castSuccFin k) * r (castSuccFin k) j) + x (lastFin m) * r (lastFin m) j
      else rest i j) =
      finSum m (fun k => x (castSuccFin k) *
        detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then r (castSuccFin k) j else rest i j)) +
      x (lastFin m) *
        detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then r (lastFin m) j else rest i j)
    rw [detMat_add_row0, detMat_row0_finSum m (fun k => x (castSuccFin k)) (fun k => r (castSuccFin k)) rest,
        detMat_smul_row0]

/-- Moving index `s` to position `0` permutes `finSum (n + 1)`. -/
private theorem finSum_moveFrontFin {F : Type u} [OrderedField F] {n : Nat}
    (s : Fin (n + 1)) (f : Fin (n + 1) → F) :
    finSum (n + 1) (fun k => f (moveFrontFin s k)) = finSum (n + 1) f := by
  rw [finSum_succ_head n (fun k => f (moveFrontFin s k)), moveFrontFin_zero]
  have hTail : finSum n (fun r => f (moveFrontFin s ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)) =
      finSum n (fun r => f (skipFin s r)) :=
    finSum_congr (fun r => by rw [moveFrontFin_succ])
  rw [hTail]
  have hSplit : finSum (n + 1) f = f s + finSum n (fun r => f (skipFin s r)) := by
    have h1 : finSum (n + 1) f =
        finSum (n + 1) (fun k => if k = s then f k else 0) +
        finSum (n + 1) (fun k => if k = s then 0 else f k) := by
      rw [← finSum_add]
      refine finSum_congr (fun k => ?_)
      by_cases hk : k = s
      · rw [if_pos hk, if_pos hk, add_zero]
      · rw [if_neg hk, if_neg hk, zero_add]
    rw [h1, ckh_finSum_ite_right (n + 1) s f]
    exact congrArg (f s + ·) (finSum_skipFin s f).symm
  exact hSplit.symm

/-- **Cramer's Rule (single entry)**: if `matVecOp A x = e_s`, then
    `detMat (n + 1) A * x s = detMat n (subMatrix A s s)`. -/
theorem detMat_cramer_col {F : Type u} [OrderedField F] {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → F) (x : Fin (n + 1) → F) (s : Fin (n + 1))
    (hAx : VecEq (matVecOp A x) (fun i => if i = s then (1 : F) else 0)) :
    detMat (n + 1) A * x s = detMat n (subMatrix A s s) := by
  let B : Fin (n + 1) → Fin (n + 1) → F := fun i j => A (moveFrontFin s j) (moveFrontFin s i)
  have hDetB : detMat (n + 1) B = detMat (n + 1) A := by
    calc detMat (n + 1) B
        = detMat (n + 1) (fun i j => A (moveFrontFin s i) (moveFrontFin s j)) :=
            detMat_transpose (fun i j => A (moveFrontFin s i) (moveFrontFin s j))
      _ = detMat (n + 1) A := detMat_moveRowColFront s A
  let y : Fin (n + 1) → F := fun k => x (moveFrontFin s k)
  let M : Fin (n + 1) → Fin (n + 1) → F := fun i j =>
    if i = ⟨0, Nat.succ_pos n⟩ then finSum (n + 1) (fun k => y k * B k j) else B i j
  have hLHS : detMat (n + 1) M = detMat (n + 1) A * x s := by
    rw [detMat_row0_finSum (n + 1) y B B]
    rw [finSum_eq_single n (fun k =>
      y k * detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then B k j else B i j))
      ⟨0, Nat.succ_pos n⟩ (fun k hk => by
        dsimp only []
        have hZero : detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then B k j else B i j) = 0 :=
          detMat_eq_zero_of_eq_rows _ ⟨0, Nat.succ_pos n⟩ k hk.symm (fun j => by
            rw [if_pos rfl, if_neg hk])
        rw [hZero, mul_zero])]
    dsimp only [y]
    rw [moveFrontFin_zero]
    have hEqB : detMat (n + 1) (fun i j => if i = ⟨0, Nat.succ_pos n⟩ then B ⟨0, Nat.succ_pos n⟩ j else B i j) =
        detMat (n + 1) B :=
      detMat_congr (n + 1) (fun i j => by
        by_cases h0 : i = ⟨0, Nat.succ_pos n⟩
        · rw [h0, if_pos rfl]
        · rw [if_neg h0])
    rw [hEqB, hDetB, mul_comm]
  have hRow0 : ∀ j : Fin (n + 1),
      finSum (n + 1) (fun k => y k * B k j) = if j = ⟨0, Nat.succ_pos n⟩ then (1 : F) else 0 := by
    intro j
    calc finSum (n + 1) (fun k => y k * B k j)
        = finSum (n + 1) (fun k => A (moveFrontFin s j) (moveFrontFin s k) * x (moveFrontFin s k)) :=
            finSum_congr (fun k => by dsimp only [y, B]; rw [mul_comm])
      _ = matVecOp A x (moveFrontFin s j) := by
            unfold matVecOp
            exact finSum_moveFrontFin s (fun k => A (moveFrontFin s j) k * x k)
      _ = if moveFrontFin s j = s then (1 : F) else 0 := hAx (moveFrontFin s j)
      _ = if j = ⟨0, Nat.succ_pos n⟩ then (1 : F) else 0 := by
            by_cases h0 : j = ⟨0, Nat.succ_pos n⟩
            · rw [h0, moveFrontFin_zero, if_pos rfl, if_pos rfl]
            · have hNotS : moveFrontFin s j ≠ s := by
                have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => h0 (fin_eq_of_val_eq hv))
                let r : Fin n := ⟨j.val - 1, cwNat_sub_one_lt hpos j.isLt⟩
                have hj : j = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
                  fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
                rw [hj, moveFrontFin_succ]
                intro hEq
                have hv := congrArg Fin.val hEq
                rw [skipFin_val] at hv
                by_cases hlt : r.val < s.val
                · rw [if_pos hlt] at hv; exact Nat.ne_of_lt hlt hv
                · rw [if_neg hlt] at hv; exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)) hv
              rw [if_neg h0, if_neg hNotS]
  have hRHS : detMat (n + 1) M = detMat n (subMatrix A s s) := by
    change finSum (n + 1) (fun j => altSign j.val * M ⟨0, Nat.succ_pos n⟩ j *
        detMat n (subMatrix M ⟨0, Nat.succ_pos n⟩ j)) = detMat n (subMatrix A s s)
    rw [finSum_eq_single n (fun j => altSign j.val * M ⟨0, Nat.succ_pos n⟩ j *
      detMat n (subMatrix M ⟨0, Nat.succ_pos n⟩ j)) ⟨0, Nat.succ_pos n⟩ (fun j hj => by
        dsimp only [M]; rw [if_pos rfl, hRow0 j, if_neg hj, mul_zero, zero_mul])]
    change altSign 0 * M ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ *
        detMat n (subMatrix M ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩) =
      detMat n (subMatrix A s s)
    have hM00 : M ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ = 1 := by
      dsimp only [M]; rw [if_pos rfl, hRow0 ⟨0, Nat.succ_pos n⟩, if_pos rfl]
    have hS0 : (altSign 0 : F) = 1 := rfl
    rw [hS0, hM00, one_mul, one_mul]
    calc detMat n (subMatrix M ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩)
        = detMat n (fun r c => subMatrix A s s c r) :=
            detMat_congr n (fun r c => by
              dsimp only [subMatrix, M, B]
              rw [skipFin_zero, skipFin_zero]
              have hNe : (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (n + 1)) ≠ ⟨0, Nat.succ_pos n⟩ :=
                fun h => Nat.noConfusion (congrArg Fin.val h)
              rw [if_neg hNe, moveFrontFin_succ, moveFrontFin_succ])
      _ = detMat n (subMatrix A s s) := detMat_transpose (subMatrix A s s)
  exact hLHS.symm.trans hRHS

/-- Adding `c_k * row (lastFin m)` to `row k` for all `k < t ≤ m` preserves `detMat (m + 1)`. -/
private theorem detMat_elimLastRow_go {F : Type u} [OrderedField F] {m : Nat}
    (c : Fin m → F) :
    ∀ (t : Nat) (_ht : t ≤ m) (A : Fin (m + 1) → Fin (m + 1) → F),
      detMat (m + 1) (fun i j =>
        if h : i.val < t then A i j + c ⟨i.val, Nat.lt_of_lt_of_le h _ht⟩ * A (lastFin m) j
        else A i j) = detMat (m + 1) A
  | 0, _, A => detMat_congr (m + 1) (fun i _ => by
      rw [dif_neg (fun h => not_lt_zero h)])
  | t + 1, ht, A => by
    let prev : Fin (m + 1) → Fin (m + 1) → F := fun i j =>
      if h : i.val < t then A i j + c ⟨i.val, Nat.lt_of_lt_of_le h (Nat.le_of_succ_le ht)⟩ * A (lastFin m) j
      else A i j
    let q : Fin (m + 1) := ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩
    have hNe : lastFin m ≠ q := fun hc =>
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht) (congrArg Fin.val hc)
    have hPrevLast : ∀ j : Fin (m + 1), prev (lastFin m) j = A (lastFin m) j := fun j => by
      dsimp only [prev]
      have hNot : ¬ (lastFin m).val < t :=
        Nat.not_lt_of_ge (Nat.le_of_succ_le ht)
      rw [dif_neg hNot]
    have hPrevQ : ∀ j : Fin (m + 1), prev q j = A q j := fun j => by
      dsimp only [prev, q]
      rw [dif_neg (Nat.lt_irrefl t)]
    have hEq : detMat (m + 1) (fun i j =>
        if h : i.val < t + 1 then A i j + c ⟨i.val, Nat.lt_of_lt_of_le h ht⟩ * A (lastFin m) j
        else A i j) =
        detMat (m + 1) (fun i j =>
          if i = q then prev q j + c ⟨t, ht⟩ * prev (lastFin m) j else prev i j) :=
      detMat_congr (m + 1) (fun i j => by
        by_cases hiq : i = q
        · dsimp only []; rw [hiq, if_pos rfl, hPrevQ j, hPrevLast j, dif_pos (Nat.lt_succ_self t)]
        · dsimp only []; rw [if_neg hiq]
          by_cases hlt : i.val < t
          · dsimp only [prev]; rw [dif_pos (Nat.lt_succ_of_lt hlt), dif_pos hlt]
          · have hNotSucc : ¬ i.val < t + 1 := fun hs => by
              rcases lt_or_eq_of_lt_succ hs with hl | he
              · exact hlt hl
              · exact hiq (fin_eq_of_val_eq he)
            dsimp only [prev]; rw [dif_neg hNotSucc, dif_neg hlt])
    rw [hEq, detMat_addRowScaledToRow prev (c ⟨t, ht⟩) (lastFin m) q hNe]
    exact detMat_elimLastRow_go c t (Nat.le_of_succ_le ht) A

/-- **Determinant Positivity for SPD Matrices (Schur Complement Induction)**:
    For every symmetric positive-definite `n × n` matrix `A` over an ordered field `F`,
    `0 < detMat n A`. -/
theorem detMat_pos_of_isSymPosDef {F : Type u} [OrderedField F] :
    ∀ {n : Nat} {A : Fin n → Fin n → F}, IsSymPosDef n A → (0 : F) < detMat n A
  | 0, _, _ => OrderedField.zero_lt_one
  | m + 1, A, hA => by
    let p := lastFin m
    have hAppPos : (0 : F) < A p p := isSymPosDef_pivot_pos hA
    have hAppNe : A p p ≠ 0 := ne_of_gt hAppPos
    let c : Fin m → F := fun i => -(A (castSuccFin i) p * inv (A p p))
    let E : Fin (m + 1) → Fin (m + 1) → F := fun i j =>
      if h : i.val < m then A i j + c ⟨i.val, h⟩ * A p j else A i j
    have hDetE : detMat (m + 1) E = detMat (m + 1) A :=
      detMat_elimLastRow_go c m (Nat.le_refl m) A
    have hDetSchur : detMat (m + 1) A = A p p * detMat m (kronReduceMat m A) := by
      rw [← hDetE, ← detMat_moveRowColFront p E, detMat_expand_col0]
      rw [finSum_eq_single m (fun i =>
        altSign i.val * E (moveFrontFin p i) (moveFrontFin p ⟨0, Nat.succ_pos m⟩) *
        detMat m (subMatrix (fun r k => E (moveFrontFin p r) (moveFrontFin p k)) i ⟨0, Nat.succ_pos m⟩))
        ⟨0, Nat.succ_pos m⟩ (fun i hi => by
          dsimp only []
          have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun hv => hi (fin_eq_of_val_eq hv))
          let r : Fin m := ⟨i.val - 1, cwNat_sub_one_lt hpos i.isLt⟩
          have hiEq : i = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
            fin_eq_of_val_eq (cwNat_sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
          have hrLtP : r.val < p.val := r.isLt
          have hMoveI : (moveFrontFin p i).val < m := by
            rw [hiEq, moveFrontFin_succ, skipFin_val, if_pos hrLtP]; exact r.isLt
          have hE0 : E (moveFrontFin p i) p = 0 := by
            dsimp only [E, c]
            rw [dif_pos hMoveI, neg_mul, mul_assoc, inv_mul_cancel hAppNe, mul_one]
            have hCastEq : castSuccFin ⟨(moveFrontFin p i).val, hMoveI⟩ = moveFrontFin p i :=
              fin_eq_of_val_eq rfl
            rw [hCastEq, add_neg_cancel]
          rw [moveFrontFin_zero, hE0, mul_zero, zero_mul])]
      dsimp only []
      rw [moveFrontFin_zero]
      have hS0 : (altSign 0 : F) = 1 := rfl
      have hEpp : E p p = A p p := by
        dsimp only [E]
        have hNotP : ¬ p.val < m := Nat.lt_irrefl m
        rw [dif_neg hNotP]
      rw [hS0, one_mul, hEpp]
      refine congrArg (A p p * ·) (detMat_congr m (fun r k => ?_))
      dsimp only [subMatrix, E, c, kronReduceMat]
      rw [skipFin_zero, skipFin_zero, moveFrontFin_succ, moveFrontFin_succ]
      have hrLtP : r.val < p.val := r.isLt
      have hkLtP : k.val < p.val := k.isLt
      have hSr : skipFin p r = castSuccFin r := by
        apply fin_eq_of_val_eq; rw [skipFin_val, if_pos hrLtP]; rfl
      have hSk : skipFin p k = castSuccFin k := by
        apply fin_eq_of_val_eq; rw [skipFin_val, if_pos hkLtP]; rfl
      have hCastLt : (castSuccFin r).val < m := r.isLt
      rw [hSr, hSk, dif_pos hCastLt]
      change A (castSuccFin r) (castSuccFin k) +
          (-(A (castSuccFin r) p * inv (A p p))) * A p (castSuccFin k) =
        A (castSuccFin r) (castSuccFin k) -
          (A (castSuccFin r) p * A p (castSuccFin k)) * inv (A p p)
      rw [sub_eq_add_neg, neg_mul]
      refine congrArg (A (castSuccFin r) (castSuccFin k) + ·) (congrArg Neg.neg ?_)
      rw [mul_assoc (A (castSuccFin r) p) (inv (A p p)) (A p (castSuccFin k)),
          mul_comm (inv (A p p)) (A p (castSuccFin k)),
          ← mul_assoc (A (castSuccFin r) p) (A p (castSuccFin k)) (inv (A p p))]
    rw [hDetSchur]
    exact OrderedField.mul_pos hAppPos (detMat_pos_of_isSymPosDef (kronReduceMat_preserves_symPosDef m hA))

/-! ### 10.3 General-`(n, E)` Kirchhoff Matrix-Tree Theorem -/

/-- Exact matrix entry of `groundedLaplacian G g` decomposed over the edges. -/
private theorem groundedLaplacian_deleteLastEdge {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) (E + 1)) (g : Fin (E + 1) → F) (i j : Fin n) :
    groundedLaplacian G g i j =
      groundedLaplacian (deleteLastEdge G) (fun e => g (castSuccFin e)) i j +
      g (lastFin E) * (coboundary G (groundedBasisPot i) (lastFin E) *
                       coboundary G (groundedBasisPot j) (lastFin E)) := by
  change finSum E (fun e => g (castSuccFin e) *
        (coboundary G (groundedBasisPot i) (castSuccFin e) *
         coboundary G (groundedBasisPot j) (castSuccFin e))) +
      g (lastFin E) *
        (coboundary G (groundedBasisPot i) (lastFin E) *
         coboundary G (groundedBasisPot j) (lastFin E)) = _
  rfl

private theorem groundedBasisPot_val {F : Type u} [OrderedField F] {n : Nat}
    (i : Fin n) (v : Fin (n + 1)) :
    groundedBasisPot (F := F) i v = if v = castSuccFin i then 1 else 0 := by
  unfold groundedBasisPot
  rcases lt_or_eq_of_lt_succ v.isLt with hvLt | hvEq
  · let w : Fin n := ⟨v.val, hvLt⟩
    have hv : v = castSuccFin w := fin_eq_of_val_eq rfl
    rw [hv, extendVec_castSucc]
    by_cases hwi : w = i
    · have hc : castSuccFin w = castSuccFin i := congrArg castSuccFin hwi
      rw [if_pos hwi, if_pos hc]
    · have hc : castSuccFin w ≠ castSuccFin i := fun h => hwi (fin_eq_of_val_eq (by
        have hval : (castSuccFin w).val = (castSuccFin i).val := congrArg Fin.val h
        exact hval))
      rw [if_neg hwi, if_neg hc]
  · have hv : v = lastFin n := fin_eq_of_val_eq hvEq
    rw [hv, extendVec_last]
    have hNe : lastFin n ≠ castSuccFin i := fun hc =>
      Nat.ne_of_gt i.isLt (by
        have hval : (lastFin n).val = (castSuccFin i).val := congrArg Fin.val hc
        exact hval)
    rw [if_neg hNe]

private theorem groundedLaplacian_loop_eq_del {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) (E + 1)) (hLoop : G.src (lastFin E) = G.dst (lastFin E))
    (g : Fin (E + 1) → F) (i j : Fin n) :
    groundedLaplacian G g i j =
      groundedLaplacian (deleteLastEdge G) (fun e => g (castSuccFin e)) i j := by
  rw [groundedLaplacian_deleteLastEdge]
  have hCob : coboundary G (groundedBasisPot (F := F) i) (lastFin E) = 0 := by
    unfold coboundary; rw [hLoop, sub_self]
  rw [hCob, zero_mul, mul_zero, add_zero]

private theorem contractVertexMap_congr {n : Nat}
    {d1 d2 k1 k2 : Fin (n + 2)} (h1 : d1.val < n + 1) (h2 : d2.val < n + 1)
    (hd : d1 = d2) (hk : k1 = k2) (x : Fin (n + 2)) :
    contractVertexMap d1 k1 h1 x = contractVertexMap d2 k2 h2 x := by
  subst hd; subst hk; rfl

private theorem contractVertexMap_ground_val {m : Nat} (s : Fin (m + 1)) (v : Fin (m + 2)) :
    (contractVertexMap (castSuccFin s) (lastFin (m + 1)) s.isLt v).val =
      if v.val < s.val then v.val else if v.val = s.val then m else v.val - 1 := by
  unfold contractVertexMap
  by_cases hlt : v.val < s.val
  · rw [if_pos hlt]
    rw [dif_pos (show v.val < (castSuccFin s).val from hlt)]
  · rw [if_neg hlt]
    by_cases heq : v.val = s.val
    · rw [if_pos heq]
      rw [dif_neg (show ¬ v.val < (castSuccFin s).val from hlt),
          dif_pos (show v.val = (castSuccFin s).val from heq)]
      have hNotLt : ¬ (lastFin (m + 1)).val < (castSuccFin s).val :=
        Nat.not_lt_of_ge (Nat.le_of_lt s.isLt)
      rw [dif_neg hNotLt]
      rfl
    · rw [if_neg heq]
      rw [dif_neg (show ¬ v.val < (castSuccFin s).val from hlt),
          dif_neg (show v.val ≠ (castSuccFin s).val from heq)]

/-- **Submatrix of `groundedLaplacian G g` at `(s, s)` equals `groundedLaplacian (G / s~gnd) g`.** -/
theorem subMatrix_groundedLaplacian_eq_contractVertexToGround {F : Type u} [OrderedField F]
    {m E : Nat} (G : CircuitGraph (m + 2) E) (g : Fin E → F) (s : Fin (m + 1)) :
    ∀ i j : Fin m,
      subMatrix (groundedLaplacian G g) s s i j =
        groundedLaplacian (contractVertexToGround G s) g i j := by
  intro i j
  let q := contractVertexMap (castSuccFin s) (lastFin (m + 1)) s.isLt
  have hBasis : ∀ (a : Fin m) (v : Fin (m + 2)),
      groundedBasisPot (F := F) (skipFin s a) v = groundedBasisPot a (q v) := by
    intro a v
    rw [groundedBasisPot_val, groundedBasisPot_val]
    have hIff : v = castSuccFin (skipFin s a) ↔ q v = castSuccFin a := by
      constructor
      · intro hv; rw [hv]
        apply fin_eq_of_val_eq
        dsimp only [q]
        rw [contractVertexMap_ground_val]
        by_cases hlt : a.val < s.val
        · have hvVal : (castSuccFin (skipFin s a)).val = a.val := by
            change (skipFin s a).val = a.val; rw [skipFin_val, if_pos hlt]
          rw [hvVal, if_pos hlt]; rfl
        · have hvVal : (castSuccFin (skipFin s a)).val = a.val + 1 := by
            change (skipFin s a).val = a.val + 1; rw [skipFin_val, if_neg hlt]
          have hge : ¬ a.val + 1 < s.val :=
            Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ _))
          have hne : a.val + 1 ≠ s.val :=
            Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hlt))
          rw [hvVal, if_neg hge, if_neg hne]
          rfl
      · intro hqv
        have hqvVal : (q v).val = a.val := congrArg Fin.val hqv
        dsimp only [q] at hqvVal
        rw [contractVertexMap_ground_val] at hqvVal
        by_cases hlt : v.val < s.val
        · rw [if_pos hlt] at hqvVal
          have haLt : a.val < s.val := hqvVal ▸ hlt
          apply fin_eq_of_val_eq
          change v.val = (skipFin s a).val
          rw [skipFin_val, if_pos haLt]; exact hqvVal
        · by_cases heq : v.val = s.val
          · rw [if_neg hlt, if_pos heq] at hqvVal
            exact False.elim (Nat.ne_of_gt a.isLt hqvVal)
          · rw [if_neg hlt, if_neg heq] at hqvVal
            have hgt : s.val < v.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
            have haGe : ¬ a.val < s.val := by
              rw [← hqvVal]; intro hc
              have hle : v.val - 1 + 1 ≤ s.val := Nat.succ_le_of_lt hc
              rw [cwNat_sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt))] at hle
              exact Nat.not_lt_of_ge hle hgt
            apply fin_eq_of_val_eq
            change v.val = (skipFin s a).val
            rw [skipFin_val, if_neg haGe, ← hqvVal,
                cwNat_sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt))]
    by_cases h : v = castSuccFin (skipFin s a)
    · rw [if_pos h, if_pos (hIff.mp h)]
    · rw [if_neg h, if_neg (fun hc => h (hIff.mpr hc))]
  exact finSum_congr (fun e => by
    unfold coboundary contractVertexToGround
    dsimp only []
    rw [hBasis i (G.src e), hBasis i (G.dst e), hBasis j (G.src e), hBasis j (G.dst e)])

/-- **General-`(n, E)` Kirchhoff Matrix-Tree Theorem**:
    For EVERY finite circuit graph `G : CircuitGraph (n + 1) E` and conductance vector `g : Fin E → F`
    over any ordered field `F` (zero axioms, zero `simp`, zero `funext`):
    $$\det(L_{\text{grounded}}(G, g)) = \sum_{\substack{T \subseteq E \\ T \text{ spanning tree of } G}} \prod_{e \in T} g(e).$$ -/
theorem kirchhoff_matrix_tree_det_groundedLaplacian {F : Type u} [OrderedField F] :
    ∀ (E n : Nat) (G : CircuitGraph (n + 1) E) (g : Fin E → F),
      detMat n (groundedLaplacian G g) = kirchhoffTreePoly E (isGraphSpanningTree G) g
  | 0, 0, G, g => (kirchhoffTreePoly_one_vertex 0 G g).symm
  | 0, m + 1, G, g => by
    have hZero : groundedLaplacian G g = fun _ _ => (0 : F) := rfl
    rw [hZero, detMat_zero_mat m, kirchhoffTreePoly_empty_edges m G g]
  | E + 1, 0, G, g => (kirchhoffTreePoly_one_vertex (E + 1) G g).symm
  | E + 1, m + 1, G, g => by
    let gInit : Fin E → F := fun i => g (castSuccFin i)
    by_cases hLoop : G.src (lastFin E) = G.dst (lastFin E)
    · -- Self-loop: Laplacian unchanged, tree poly unchanged
      have hDetEq : detMat (m + 1) (groundedLaplacian G g) =
          detMat (m + 1) (groundedLaplacian (deleteLastEdge G) gInit) :=
        detMat_congr (m + 1) (fun i j => groundedLaplacian_loop_eq_del G hLoop g i j)
      have hTreeEq : kirchhoffTreePoly (E + 1) (isGraphSpanningTree G) g =
          kirchhoffTreePoly E (isGraphSpanningTree (deleteLastEdge G)) gInit := by
        change sumSubsets E (fun mask =>
              if isGraphSpanningTree G (extendMask mask false) = true
              then maskWeightProd (E + 1) g (extendMask mask false) else 0) +
            sumSubsets E (fun mask =>
              if isGraphSpanningTree G (extendMask mask true) = true
              then maskWeightProd (E + 1) g (extendMask mask true) else 0) =
            kirchhoffTreePoly E (isGraphSpanningTree (deleteLastEdge G)) gInit
        have h0 : sumSubsets E (fun mask =>
            if isGraphSpanningTree G (extendMask mask false) = true
            then maskWeightProd (E + 1) g (extendMask mask false) else 0) =
            kirchhoffTreePoly E (isGraphSpanningTree (deleteLastEdge G)) gInit :=
          sumSubsets_congr E (fun mask => by
            rw [isGraphSpanningTree_extend_false G mask, maskWeightProd_ext_false])
        have hSumZero : ∀ k : Nat, sumSubsets k (fun _ => (0 : F)) = 0 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih =>
            change sumSubsets k (fun _ => (0 : F)) + sumSubsets k (fun _ => (0 : F)) = 0
            rw [ih, add_zero]
        have h1 : sumSubsets E (fun mask =>
            if isGraphSpanningTree G (extendMask mask true) = true
            then maskWeightProd (E + 1) g (extendMask mask true) else 0) = 0 := by
          calc _ = sumSubsets E (fun _ => (0 : F)) :=
                  sumSubsets_congr E (fun mask => by
                    rw [isGraphSpanningTree_extend_true_loop G hLoop mask, if_neg Bool.false_ne_true])
            _ = 0 := hSumZero E
        rw [h0, h1, add_zero]
      rw [hDetEq, hTreeEq]
      exact kirchhoff_matrix_tree_det_groundedLaplacian E (m + 1) (deleteLastEdge G) gInit
    · -- Non-loop edge: deletion-contraction via rank-1 diagonal update
      rw [kirchhoff_graphTreePoly_deletion_contraction G hLoop g]
      rw [← kirchhoff_matrix_tree_det_groundedLaplacian E (m + 1) (deleteLastEdge G) gInit]
      rw [← kirchhoff_matrix_tree_det_groundedLaplacian E m (contractLastEdge G hLoop) gInit]
      let u := G.src (lastFin E)
      let v := G.dst (lastFin E)
      let pDrop := if u.val < m + 1 then u else v
      let pKeep := if u.val < m + 1 then v else u
      have hDropLt : pDrop.val < m + 1 := by
        by_cases hu : u.val < m + 1
        · dsimp only [pDrop]; rw [if_pos hu]; exact hu
        · dsimp only [pDrop]; rw [if_neg hu]
          have huEq : u.val = m + 1 := Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.le_of_not_lt hu)
          rcases lt_or_eq_of_lt_succ v.isLt with hvLt | hvEq
          · exact hvLt
          · exact False.elim (hLoop (fin_eq_of_val_eq (huEq.trans hvEq.symm)))
      let p : Fin (m + 1) := ⟨pDrop.val, hDropLt⟩
      let LDel := groundedLaplacian (deleteLastEdge G) gInit
      let w := g (lastFin E)
      -- Case split on whether pKeep is ground (lastFin (m + 1)) or a non-ground vertex (castSuccFin q)
      rcases lt_or_eq_of_lt_succ pKeep.isLt with hKeepLt | hKeepEq
      · -- pKeep is non-ground: row/col ops reduce the rank-1 update to diagonal at (p, p)
        let q : Fin (m + 1) := ⟨pKeep.val, hKeepLt⟩
        have hpNeQ : p ≠ q := by
          intro hpq
          have hv : pDrop.val = pKeep.val := congrArg (@Fin.val (m + 1)) hpq
          by_cases hu : u.val < m + 1
          · have hpD : pDrop = u := if_pos hu
            have hpK : pKeep = v := if_pos hu
            rw [hpD, hpK] at hv
            exact hLoop (fin_eq_of_val_eq hv)
          · have hpD : pDrop = v := if_neg hu
            have hpK : pKeep = u := if_neg hu
            rw [hpD, hpK] at hv
            exact hLoop (fin_eq_of_val_eq hv.symm)
        let δ : Fin (m + 1) → F := fun a =>
          (if a = p then (1 : F) else 0) - (if a = q then (1 : F) else 0)
        have hCobProd : ∀ i j : Fin (m + 1),
            coboundary G (groundedBasisPot (F := F) i) (lastFin E) *
            coboundary G (groundedBasisPot (F := F) j) (lastFin E) = δ i * δ j := by
          intro i j
          by_cases hu : u.val < m + 1
          · have hC : ∀ a : Fin (m + 1),
                coboundary G (groundedBasisPot (F := F) a) (lastFin E) = δ a := fun a => by
              unfold coboundary
              rw [groundedBasisPot_val, groundedBasisPot_val]
              have hpD : pDrop = u := if_pos hu
              have hpK : pKeep = v := if_pos hu
              have hSrc : G.src (lastFin E) = castSuccFin p :=
                fin_eq_of_val_eq ((congrArg Fin.val hpD).symm)
              have hDst : G.dst (lastFin E) = castSuccFin q :=
                fin_eq_of_val_eq ((congrArg Fin.val hpK).symm)
              rw [hSrc, hDst]
              have hEq1 : (castSuccFin p = castSuccFin a) ↔ (a = p) :=
                ⟨fun h => fin_eq_of_val_eq (congrArg Fin.val h).symm,
                 fun h => congrArg castSuccFin h.symm⟩
              have hEq2 : (castSuccFin q = castSuccFin a) ↔ (a = q) :=
                ⟨fun h => fin_eq_of_val_eq (congrArg Fin.val h).symm,
                 fun h => congrArg castSuccFin h.symm⟩
              dsimp only [δ]
              by_cases hap : a = p
              · rw [if_pos (hEq1.mpr hap), if_pos hap]
                by_cases haq : a = q
                · rw [if_pos (hEq2.mpr haq), if_pos haq]
                · rw [if_neg (fun h => haq (hEq2.mp h)), if_neg haq]
              · rw [if_neg (fun h => hap (hEq1.mp h)), if_neg hap]
                by_cases haq : a = q
                · rw [if_pos (hEq2.mpr haq), if_pos haq]
                · rw [if_neg (fun h => haq (hEq2.mp h)), if_neg haq]
            rw [hC i, hC j]
          · have hC : ∀ a : Fin (m + 1),
                coboundary G (groundedBasisPot (F := F) a) (lastFin E) = -(δ a) := fun a => by
              unfold coboundary
              rw [groundedBasisPot_val, groundedBasisPot_val]
              have hpD : pDrop = v := if_neg hu
              have hpK : pKeep = u := if_neg hu
              have hSrc : G.src (lastFin E) = castSuccFin q :=
                fin_eq_of_val_eq ((congrArg Fin.val hpK).symm)
              have hDst : G.dst (lastFin E) = castSuccFin p :=
                fin_eq_of_val_eq ((congrArg Fin.val hpD).symm)
              rw [hSrc, hDst]
              have hEq1 : (castSuccFin p = castSuccFin a) ↔ (a = p) :=
                ⟨fun h => fin_eq_of_val_eq (congrArg Fin.val h).symm,
                 fun h => congrArg castSuccFin h.symm⟩
              have hEq2 : (castSuccFin q = castSuccFin a) ↔ (a = q) :=
                ⟨fun h => fin_eq_of_val_eq (congrArg Fin.val h).symm,
                 fun h => congrArg castSuccFin h.symm⟩
              dsimp only [δ]
              rw [neg_sub]
              by_cases hap : a = p
              · rw [if_pos (hEq1.mpr hap), if_pos hap]
                by_cases haq : a = q
                · rw [if_pos (hEq2.mpr haq), if_pos haq]
                · rw [if_neg (fun h => haq (hEq2.mp h)), if_neg haq]
              · rw [if_neg (fun h => hap (hEq1.mp h)), if_neg hap]
                by_cases haq : a = q
                · rw [if_pos (hEq2.mpr haq), if_pos haq]
                · rw [if_neg (fun h => haq (hEq2.mp h)), if_neg haq]
            rw [hC i, hC j, neg_mul_neg]
        let addRow : (Fin (m + 1) → Fin (m + 1) → F) → Fin (m + 1) → Fin (m + 1) → F :=
          fun M i j => if i = q then M q j + M p j else M i j
        let addRC : (Fin (m + 1) → Fin (m + 1) → F) → Fin (m + 1) → Fin (m + 1) → F :=
          fun M i j => if j = q then addRow M i q + addRow M i p else addRow M i j
        have hDetAddRC : ∀ M : Fin (m + 1) → Fin (m + 1) → F,
            detMat (m + 1) (addRC M) = detMat (m + 1) M := fun M =>
          (detMat_addColToCol (addRow M) p q hpNeQ).trans (detMat_addRowToRow M p q hpNeQ)
        have hDeltaSum : δ q + δ p = 0 := by
          dsimp only [δ]
          rw [if_neg hpNeQ.symm, if_pos rfl, if_pos rfl, if_neg hpNeQ]
          rw [sub_eq_add_neg, zero_add, sub_zero, neg_add_cancel]
        let δ' : Fin (m + 1) → F := fun a => if a = q then δ q + δ p else δ a
        have hDeltaPrime : ∀ a : Fin (m + 1), δ' a = if a = p then (1 : F) else 0 := fun a => by
          dsimp only [δ']
          by_cases haq : a = q
          · rw [if_pos haq, hDeltaSum, haq, if_neg hpNeQ.symm]
          · rw [if_neg haq]
            dsimp only [δ]
            rw [if_neg haq, sub_zero]
        have hAddRC_LG : ∀ i j : Fin (m + 1),
            addRC (groundedLaplacian G g) i j =
              addRC LDel i j + if i = p ∧ j = p then w else 0 := by
          intro i j
          have hEntry : ∀ a b : Fin (m + 1),
              groundedLaplacian G g a b = LDel a b + w * (δ a * δ b) := fun a b => by
            rw [groundedLaplacian_deleteLastEdge, hCobProd a b]
          have hRow : ∀ a b : Fin (m + 1),
              addRow (groundedLaplacian G g) a b = addRow LDel a b + w * (δ' a * δ b) := fun a b => by
            dsimp only [addRow, δ']
            by_cases haq : a = q
            · rw [if_pos haq, if_pos haq, if_pos haq, hEntry q b, hEntry p b]
              calc (LDel q b + w * (δ q * δ b)) + (LDel p b + w * (δ p * δ b))
                  = (LDel q b + LDel p b) + (w * (δ q * δ b) + w * (δ p * δ b)) :=
                      add_add_add_comm _ _ _ _
                _ = (LDel q b + LDel p b) + w * (δ q * δ b + δ p * δ b) := by rw [← mul_add]
                _ = (LDel q b + LDel p b) + w * ((δ q + δ p) * δ b) := by rw [← add_mul]
            · rw [if_neg haq, if_neg haq, if_neg haq, hEntry a b]
          have hCol : addRC (groundedLaplacian G g) i j = addRC LDel i j + w * (δ' i * δ' j) := by
            dsimp only [addRC]
            by_cases hjq : j = q
            · rw [if_pos hjq, if_pos hjq, hRow i q, hRow i p]
              have hDq : δ' j = δ q + δ p := by dsimp only [δ']; rw [if_pos hjq]
              rw [hDq]
              calc (addRow LDel i q + w * (δ' i * δ q)) + (addRow LDel i p + w * (δ' i * δ p))
                  = (addRow LDel i q + addRow LDel i p) + (w * (δ' i * δ q) + w * (δ' i * δ p)) :=
                      add_add_add_comm _ _ _ _
                _ = (addRow LDel i q + addRow LDel i p) + w * (δ' i * δ q + δ' i * δ p) := by
                      rw [← mul_add]
                _ = (addRow LDel i q + addRow LDel i p) + w * (δ' i * (δ q + δ p)) := by
                      rw [← mul_add (δ' i)]
            · rw [if_neg hjq, if_neg hjq, hRow i j]
              have hDj : δ' j = δ j := by dsimp only [δ']; rw [if_neg hjq]
              rw [hDj]
          rw [hCol, hDeltaPrime i, hDeltaPrime j]
          refine congrArg (addRC LDel i j + ·) ?_
          by_cases hip : i = p
          · by_cases hjp : j = p
            · rw [if_pos hip, if_pos hjp, if_pos ⟨hip, hjp⟩, mul_one, mul_one]
            · have hNot : ¬ (i = p ∧ j = p) := fun hc => hjp hc.2
              rw [if_pos hip, if_neg hjp, if_neg hNot, mul_zero, mul_zero]
          · have hNot : ¬ (i = p ∧ j = p) := fun hc => hip hc.1
            rw [if_neg hip, if_neg hNot, zero_mul, mul_zero]
        rw [← hDetAddRC (groundedLaplacian G g),
            detMat_congr (m + 1) hAddRC_LG,
            detMat_add_diag_at (addRC LDel) p w,
            hDetAddRC LDel]
        refine congrArg (detMat (m + 1) LDel + ·) (congrArg (w * ·) ?_)
        refine detMat_congr m (fun r c => ?_)
        let qMap := contractVertexMap pDrop pKeep hDropLt
        let potRC : Fin m → Fin (m + 2) → F := fun a x =>
          if skipFin p a = q then
            groundedBasisPot (F := F) q x + groundedBasisPot (F := F) p x
          else
            groundedBasisPot (F := F) (skipFin p a) x
        have hSubEq : subMatrix (addRC LDel) p p r c =
            finSum E (fun e => gInit e *
              (coboundary (deleteLastEdge G) (potRC r) e *
               coboundary (deleteLastEdge G) (potRC c) e)) := by
          have hRowPot : ∀ (a : Fin (m + 1)) (b : Fin (m + 1)),
              addRow LDel a b =
              finSum E (fun e => gInit e *
                (coboundary (deleteLastEdge G)
                  (fun x => if a = q then groundedBasisPot q x + groundedBasisPot p x
                            else groundedBasisPot a x) e *
                 coboundary (deleteLastEdge G) (groundedBasisPot b) e)) := fun a b => by
            dsimp only [addRow, LDel, groundedLaplacian, weightedEdgeInner]
            by_cases haq : a = q
            · rw [if_pos haq, ← finSum_add]
              refine finSum_congr (fun e => ?_)
              unfold coboundary
              dsimp only []
              rw [if_pos haq, if_pos haq]
              have hSubAdd : (groundedBasisPot (F := F) q ((deleteLastEdge G).src e) +
                    groundedBasisPot p ((deleteLastEdge G).src e)) -
                  (groundedBasisPot q ((deleteLastEdge G).dst e) +
                    groundedBasisPot p ((deleteLastEdge G).dst e)) =
                  (groundedBasisPot q ((deleteLastEdge G).src e) -
                    groundedBasisPot q ((deleteLastEdge G).dst e)) +
                  (groundedBasisPot p ((deleteLastEdge G).src e) -
                    groundedBasisPot p ((deleteLastEdge G).dst e)) := by
                rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
              rw [hSubAdd, add_mul, mul_add]
            · rw [if_neg haq]
              refine finSum_congr (fun e => ?_)
              unfold coboundary
              dsimp only []
              rw [if_neg haq, if_neg haq]
          change addRC LDel (skipFin p r) (skipFin p c) = _
          dsimp only [addRC]
          by_cases hcq : skipFin p c = q
          · rw [if_pos hcq, hRowPot (skipFin p r) q, hRowPot (skipFin p r) p, ← finSum_add]
            refine finSum_congr (fun e => ?_)
            change gInit e * (coboundary (deleteLastEdge G) (potRC r) e * coboundary (deleteLastEdge G) (groundedBasisPot q) e) +
                gInit e * (coboundary (deleteLastEdge G) (potRC r) e * coboundary (deleteLastEdge G) (groundedBasisPot p) e) =
              gInit e * (coboundary (deleteLastEdge G) (potRC r) e * coboundary (deleteLastEdge G) (potRC c) e)
            have hCobC : coboundary (deleteLastEdge G) (potRC c) e =
                coboundary (deleteLastEdge G) (groundedBasisPot q) e +
                coboundary (deleteLastEdge G) (groundedBasisPot p) e := by
              unfold coboundary; dsimp only [potRC]
              rw [if_pos hcq, if_pos hcq]
              rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
            rw [hCobC, mul_add, mul_add]
          · rw [if_neg hcq, hRowPot (skipFin p r) (skipFin p c)]
            refine finSum_congr (fun e => ?_)
            change gInit e * (coboundary (deleteLastEdge G) (potRC r) e * coboundary (deleteLastEdge G) (groundedBasisPot (skipFin p c)) e) =
              gInit e * (coboundary (deleteLastEdge G) (potRC r) e * coboundary (deleteLastEdge G) (potRC c) e)
            have hCobC : coboundary (deleteLastEdge G) (potRC c) e =
                coboundary (deleteLastEdge G) (groundedBasisPot (skipFin p c)) e := by
              unfold coboundary; dsimp only [potRC]; rw [if_neg hcq, if_neg hcq]
            rw [hCobC]
        have hPotMatch : ∀ (a : Fin m) (x : Fin (m + 2)),
            potRC a x = groundedBasisPot (F := F) a (qMap x) := by
          intro a x
          have hMapSkip : ∀ b : Fin m, qMap (castSuccFin (skipFin p b)) = castSuccFin b := fun b => by
            apply fin_eq_of_val_eq
            dsimp only [qMap]
            unfold contractVertexMap
            by_cases hlt : b.val < p.val
            · have hsVal : (castSuccFin (skipFin p b)).val = b.val := by
                change (skipFin p b).val = b.val; rw [skipFin_val, if_pos hlt]
              have hLtD : (castSuccFin (skipFin p b)).val < pDrop.val := by
                rw [hsVal]; exact hlt
              rw [dif_pos hLtD]; exact hsVal
            · have hsVal : (castSuccFin (skipFin p b)).val = b.val + 1 := by
                change (skipFin p b).val = b.val + 1; rw [skipFin_val, if_neg hlt]
              have hNotLt : ¬ (castSuccFin (skipFin p b)).val < pDrop.val := by
                rw [hsVal]
                exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ _))
              have hNotEq : (castSuccFin (skipFin p b)).val ≠ pDrop.val := by
                rw [hsVal]
                exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hlt))
              rw [dif_neg hNotLt, dif_neg hNotEq]
              dsimp only []
              rw [hsVal]; rfl
          have hDiffDK : pDrop ≠ pKeep := fun he =>
            hpNeQ (fin_eq_of_val_eq (congrArg (@Fin.val (m + 2)) he))
          have hCastP : castSuccFin p = pDrop := fin_eq_of_val_eq rfl
          have hCastQ : castSuccFin q = pKeep := fin_eq_of_val_eq rfl
          dsimp only [potRC]
          rw [groundedBasisPot_val a (qMap x)]
          have hQa : qMap x = castSuccFin a ↔
              (x = castSuccFin (skipFin p a) ∨ (skipFin p a = q ∧ x = castSuccFin p)) := by
            have hSkipNeP : castSuccFin (skipFin p a) ≠ castSuccFin p := by
              intro hc
              have hv : (skipFin p a).val = p.val := congrArg (@Fin.val (m + 2)) hc
              rw [skipFin_val] at hv
              by_cases hlt : a.val < p.val
              · rw [if_pos hlt] at hv; exact Nat.ne_of_lt hlt hv
              · rw [if_neg hlt] at hv
                exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)) hv
            have hIff := contractVertexMap_eq_iff pDrop pKeep hDiffDK hDropLt x (castSuccFin (skipFin p a))
            constructor
            · intro hqx
              have hqx' : qMap x = qMap (castSuccFin (skipFin p a)) := hqx.trans (hMapSkip a).symm
              rcases hIff.mp hqx' with h1 | ⟨h1, h2⟩ | ⟨_, h2⟩
              · exact Or.inl h1
              · rw [← hCastP] at h1
                rw [← hCastQ] at h2
                have hsq : skipFin p a = q := fin_eq_of_val_eq (congrArg (@Fin.val (m + 2)) h2)
                exact Or.inr ⟨hsq, h1⟩
              · rw [← hCastP] at h2
                exact False.elim (hSkipNeP h2)
            · intro hOr
              have hqx' : qMap x = qMap (castSuccFin (skipFin p a)) := by
                rcases hOr with h1 | ⟨hsq, hxp⟩
                · exact hIff.mpr (Or.inl h1)
                · exact hIff.mpr (Or.inr (Or.inl ⟨hxp.trans hCastP, (congrArg castSuccFin hsq).trans hCastQ⟩))
              exact hqx'.trans (hMapSkip a)
          by_cases hsq : skipFin p a = q
          · rw [if_pos hsq, groundedBasisPot_val, groundedBasisPot_val]
            by_cases hxq : x = castSuccFin q
            · have hxp : x ≠ castSuccFin p := fun hc =>
                hpNeQ (fin_eq_of_val_eq ((congrArg (@Fin.val (m + 2)) hc).symm.trans (congrArg (@Fin.val (m + 2)) hxq)))
              have hqx : qMap x = castSuccFin a :=
                hQa.mpr (Or.inl (hxq.trans (congrArg castSuccFin hsq.symm)))
              rw [if_pos hxq, if_neg hxp, add_zero, if_pos hqx]
            · by_cases hxp : x = castSuccFin p
              · have hqx : qMap x = castSuccFin a := hQa.mpr (Or.inr ⟨hsq, hxp⟩)
                rw [if_neg hxq, if_pos hxp, zero_add, if_pos hqx]
              · have hqx : qMap x ≠ castSuccFin a := fun hc => by
                  rcases hQa.mp hc with h1 | ⟨_, h2⟩
                  · exact hxq (h1.trans (congrArg castSuccFin hsq))
                  · exact hxp h2
                rw [if_neg hxq, if_neg hxp, add_zero, if_neg hqx]
          · rw [if_neg hsq, groundedBasisPot_val]
            by_cases hxs : x = castSuccFin (skipFin p a)
            · rw [if_pos hxs, if_pos (hQa.mpr (Or.inl hxs))]
            · have hqx : qMap x ≠ castSuccFin a := fun hc => by
                rcases hQa.mp hc with h1 | ⟨h1, _⟩
                · exact hxs h1
                · exact hsq h1
              rw [if_neg hxs, if_neg hqx]
        rw [hSubEq]
        exact finSum_congr (fun e => by
          unfold coboundary contractLastEdge deleteLastEdge
          dsimp only []
          rw [hPotMatch r (G.src (castSuccFin e)),
              hPotMatch r (G.dst (castSuccFin e)),
              hPotMatch c (G.src (castSuccFin e)),
              hPotMatch c (G.dst (castSuccFin e))])
      · -- pKeep is ground: last edge contributes pure rank-1 diagonal `w` at `(p, p)`!
        have hLG : ∀ i j : Fin (m + 1),
            groundedLaplacian G g i j = LDel i j + if i = p ∧ j = p then w else 0 := by
          intro i j
          rw [groundedLaplacian_deleteLastEdge]
          refine congrArg (LDel i j + ·) ?_
          have hCob : ∀ a : Fin (m + 1),
              coboundary G (groundedBasisPot (F := F) a) (lastFin E) =
                if a = p then (if u.val < m + 1 then (1 : F) else -1) else 0 := by
            intro a
            unfold coboundary
            rw [groundedBasisPot_val, groundedBasisPot_val]
            by_cases hu : u.val < m + 1
            · have hpD : pDrop = u := if_pos hu
              have hpK : pKeep = v := if_pos hu
              have hvG : v = lastFin (m + 1) := fin_eq_of_val_eq (hpK ▸ hKeepEq)
              have hvNe : G.dst (lastFin E) ≠ castSuccFin a := by
                change v ≠ castSuccFin a; rw [hvG]
                exact fun h => Nat.ne_of_gt a.isLt (congrArg Fin.val h)
              rw [if_neg hvNe, sub_zero, if_pos hu]
              by_cases hap : a = p
              · have huEq : G.src (lastFin E) = castSuccFin a :=
                  fin_eq_of_val_eq ((congrArg Fin.val hpD).symm.trans (by rw [hap]; rfl))
                rw [if_pos hap, if_pos huEq]
              · have huNe : G.src (lastFin E) ≠ castSuccFin a := fun hc =>
                  hap (fin_eq_of_val_eq ((congrArg Fin.val hc).symm.trans (congrArg Fin.val hpD.symm)))
                rw [if_neg hap, if_neg huNe]
            · have hpD : pDrop = v := if_neg hu
              have hpK : pKeep = u := if_neg hu
              have huG : u = lastFin (m + 1) := fin_eq_of_val_eq (hpK ▸ hKeepEq)
              have huNe : G.src (lastFin E) ≠ castSuccFin a := by
                change u ≠ castSuccFin a; rw [huG]
                exact fun h => Nat.ne_of_gt a.isLt (congrArg Fin.val h)
              rw [if_neg huNe, sub_eq_add_neg, zero_add, if_neg hu]
              by_cases hap : a = p
              · have hvEq : G.dst (lastFin E) = castSuccFin a :=
                  fin_eq_of_val_eq ((congrArg Fin.val hpD).symm.trans (by rw [hap]; rfl))
                rw [if_pos hap, if_pos hvEq]
              · have hvNe : G.dst (lastFin E) ≠ castSuccFin a := fun hc =>
                  hap (fin_eq_of_val_eq ((congrArg Fin.val hc).symm.trans (congrArg Fin.val hpD.symm)))
                rw [if_neg hap, if_neg hvNe, neg_zero]
          rw [hCob i, hCob j]
          by_cases hip : i = p
          · by_cases hjp : j = p
            · rw [if_pos hip, if_pos hjp, if_pos (And.intro hip hjp)]
              by_cases hu : u.val < m + 1
              · rw [if_pos hu, mul_one, mul_one]
              · rw [if_neg hu, neg_mul_neg, mul_one, mul_one]
            · have hNot : ¬ (i = p ∧ j = p) := fun hc => hjp hc.2
              rw [if_pos hip, if_neg hjp, if_neg hNot, mul_zero, mul_zero]
          · by_cases hjp : j = p
            · have hNot : ¬ (i = p ∧ j = p) := fun hc => hip hc.1
              rw [if_neg hip, if_pos hjp, if_neg hNot, zero_mul, mul_zero]
            · have hNot : ¬ (i = p ∧ j = p) := fun hc => hip hc.1
              rw [if_neg hip, if_neg hjp, if_neg hNot, zero_mul, mul_zero]
        rw [detMat_congr (m + 1) hLG, detMat_add_diag_at LDel p w]
        refine congrArg (detMat (m + 1) LDel + ·) (congrArg (w * ·) ?_)
        exact detMat_congr m (fun r c => by
          rw [subMatrix_groundedLaplacian_eq_contractVertexToGround (deleteLastEdge G) gInit p r c]
          exact finSum_congr (fun e => by
            have hMap : ∀ x : Fin (m + 2),
                contractVertexMap (castSuccFin p) (lastFin (m + 1)) p.isLt x =
                contractVertexMap pDrop pKeep hDropLt x := fun x =>
              contractVertexMap_congr p.isLt hDropLt (fin_eq_of_val_eq rfl) (fin_eq_of_val_eq hKeepEq.symm) x
            unfold coboundary contractVertexToGround contractLastEdge deleteLastEdge
            dsimp only []
            rw [hMap (G.src (castSuccFin e)), hMap (G.dst (castSuccFin e))]))

/-! ### 10.4 Cramer's Rule & General Two-Tree Effective-Resistance Formula -/

/-- **General Two-Tree Effective-Resistance Theorem**:
    For any connected graph `G : CircuitGraph (m + 2) E`, strictly positive conductances `g`,
    and non-ground terminal `s : Fin (m + 1)`:
    1. `detMat (m + 1) (groundedLaplacian G g) * effectiveResistance G g s = kirchhoffTreePoly E (isGraphSpanningTree (contractVertexToGround G s)) g`;
    2. `0 < kirchhoffTreePoly E (isGraphSpanningTree G) g`;
    3. `effectiveResistance G g s = kirchhoffTreePoly E (isGraphSpanningTree (contractVertexToGround G s)) g / kirchhoffTreePoly E (isGraphSpanningTree G) g`. -/
theorem kirchhoff_effectiveResistance_eq_treePoly_ratio {F : Type u} [OrderedField F]
    {m E : Nat} (G : CircuitGraph (m + 2) E) (hConn : IsConnectedToGround G)
    (g : Fin E → F) (hg : ∀ e : Fin E, (0 : F) < g e) (s : Fin (m + 1)) :
    detMat (m + 1) (groundedLaplacian G g) * effectiveResistance G g s =
      kirchhoffTreePoly E (isGraphSpanningTree (contractVertexToGround G s)) g ∧
    (0 : F) < kirchhoffTreePoly E (isGraphSpanningTree G) g ∧
    effectiveResistance G g s =
      kirchhoffTreePoly E (isGraphSpanningTree (contractVertexToGround G s)) g /
        kirchhoffTreePoly E (isGraphSpanningTree G) g := by
  let L := groundedLaplacian G g
  let e_s : Fin (m + 1) → F := fun i => if i = s then (1 : F) else 0
  let x := kronSolve (m + 1) L e_s
  have hSpd := groundedLaplacian_isSymPosDef G hConn g hg
  have hLx : VecEq (matVecOp L x) e_s := (kronSolve_spec_and_unique (m + 1) L hSpd e_s).1
  have hDetG : detMat (m + 1) L = kirchhoffTreePoly E (isGraphSpanningTree G) g :=
    kirchhoff_matrix_tree_det_groundedLaplacian E (m + 1) G g
  have hDetC : detMat m (subMatrix L s s) =
      kirchhoffTreePoly E (isGraphSpanningTree (contractVertexToGround G s)) g := by
    rw [detMat_congr m (subMatrix_groundedLaplacian_eq_contractVertexToGround G g s)]
    exact kirchhoff_matrix_tree_det_groundedLaplacian E m (contractVertexToGround G s) g
  have hReffEq : effectiveResistance G g s = x s := by
    unfold effectiveResistance effectiveResistancePot
    exact extendVec_castSucc x 0 s
  have hDetMul : detMat (m + 1) L * x s = detMat m (subMatrix L s s) :=
    detMat_cramer_col L x s hLx
  have hRatio : detMat (m + 1) L * effectiveResistance G g s =
      kirchhoffTreePoly E (isGraphSpanningTree (contractVertexToGround G s)) g := by
    rw [hReffEq, ← hDetC]
    exact hDetMul
  have hPos : (0 : F) < kirchhoffTreePoly E (isGraphSpanningTree G) g := by
    rw [← hDetG]
    exact detMat_pos_of_isSymPosDef hSpd
  refine ⟨hRatio, hPos, ?_⟩
  have hNe : kirchhoffTreePoly E (isGraphSpanningTree G) g ≠ 0 := ne_of_gt hPos
  rw [hDetG] at hRatio
  calc effectiveResistance G g s
      = (effectiveResistance G g s * kirchhoffTreePoly E (isGraphSpanningTree G) g) /
          kirchhoffTreePoly E (isGraphSpanningTree G) g :=
          (mul_div_cancel_right (effectiveResistance G g s) hNe).symm
    _ = (kirchhoffTreePoly E (isGraphSpanningTree G) g * effectiveResistance G g s) /
          kirchhoffTreePoly E (isGraphSpanningTree G) g := by rw [mul_comm]
    _ = kirchhoffTreePoly E (isGraphSpanningTree (contractVertexToGround G s)) g /
          kirchhoffTreePoly E (isGraphSpanningTree G) g := by rw [hRatio]

end CwKirchhoffHodge
end AxiomaticCircuits
