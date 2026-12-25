import FieldLean.Core
import FieldLean.RationalModel

set_option autoImplicit false

/-!
# FieldLean.CwKirchhoffHodge — All-Degree CW Chain-Homotopy/Subdivision Homology Invariance & General Finite-Graph Hodge / Kirchhoff Effective Resistance

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`)
unification of general cellular algebraic topology and arbitrary-size finite network theory over
any `[OrderedField F]`:

1. **All-Degree Cellular CW Chain Complexes, Chain-Homotopy Equivalence & Subdivision Towers**:
   - `ChainComplex F`, `ChainMap C D`, `ChainHomotopy f g`, `ChainHomotopyEquiv C D`, and
     `ChainEquivTower C D` (arbitrary finite towers of elementary cellular subdivisions).
   - Quotient-free Setoid homology relations `Homologous0` and `HomologousSucc` (`0 Quot.sound`)
     in degree `0` and all positive degrees `k + 1`.
   - `chainHomotopyEquiv_induces_homology_bijection` and
     `chainEquivTower_induces_homology_bijection`: proves cycle preservation, homology congruence,
     and round-trip Setoid homology bijections across all degrees `0` and `k + 1`.
   - Concrete non-orientable 2-dimensional CW witness: minimal cellular $\mathbb{RP}^2$
     (`rp2CwChainComplex`, $\partial_2(f_0) = 2 e_0$) and edge-subdivided $\widetilde{\mathbb{RP}}^2$
     (`rp2SubdivChainComplex`) linked by `rp2SubdivHomotopyEquiv` and `rp2SubdividedTower`.

2. **Inductive Schur/Kron SPD Linear Solver, General Connected-Multigraph Hodge Decomposition,
   Kirchhoff Deletion–Contraction & Universal Thomson–Rayleigh Effective Resistance**:
   - `IsSymPosDef n A`, `kronReduceMat`, `kronSolve`: constructive $n \times n$ symmetric
     positive-definite Schur-complement / Kron-elimination solver (`kronSolve_spec_and_unique`).
   - `EdgePathToGround`, `IsConnectedToGround`, `groundedLaplacian_isSymPosDef`, and
     `finGraph_hodge_cut_cycle_orthogonal_decomposition`: unique $g$-weighted orthogonal splitting
     $\omega = d^0 \phi + c$ ($\phi(\text{ref}) = 0$, $\partial_1(g \odot c) = 0$) with Pythagorean
     energy conservation on ANY connected finite multigraph `CircuitGraph (n + 1) E`.
   - `kirchhoff_maskPoly_deletion_contraction`: boolean-mask Kirchhoff spanning-tree enumerator
     deletion–contraction identity $\mathcal{T}(G; g) = \mathcal{T}(G \setminus e; g') + g_e \mathcal{T}(G / e; g')$,
     with concrete 8-tree 5-edge Wheatstone bridge verification (`wheatstone_kirchhoff_eight_trees`).
   - `kirchhoff_universal_effective_resistance_and_thomson_rayleigh`: proves $R_{\text{eff}} > 0$,
     Dirichlet dual potential variational bound, Thomson's minimum-energy principle with exact
     quadratic gap identity, and Rayleigh's conductance monotonicity law on ANY connected multigraph.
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

/-- Pointwise linear operator law between finite-dimensional chain spaces (`0 funext`). -/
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

/-- Concrete 2-step subdivision tower $C(\mathbb{RP}^2) \to C(\widetilde{\mathbb{RP}}^2) \to C(\mathbb{RP}^2)$. -/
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

/-- **Theorem 4D (Boolean-Mask Kirchhoff Spanning-Tree Polynomial Deletion–Contraction)**:
    For ANY $(E + 1)$-edge multigraph spanning-tree indicator `isTree` whose restriction at pivot
    edge `eLast := lastFin E` decomposes into `isTreeDel` (spanning trees of $G \setminus e_{\text{last}}$)
    and `isTreeCon` (spanning trees of $G / e_{\text{last}}$),
    $$\mathcal{T}_{E+1}(\text{isTree}; g) =
      \mathcal{T}_E(\text{isTreeDel}; g_{\text{init}}) +
      g(e_{\text{last}}) \cdot \mathcal{T}_E(\text{isTreeCon}; g_{\text{init}}).$$ -/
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

/-- Concrete Wheatstone bridge Kirchhoff deletion–contraction & Thomson–Rayleigh witness:
    1. Deletion–contraction splits the 8 spanning trees into $4 + 1 \cdot 4 = 8$, and
    2. `effectiveResistance wheatstoneGraph wheatstoneUnitCond ⟨0, _⟩ > 0` with Rayleigh bound. -/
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

end CwKirchhoffHodge
end AxiomaticCircuits
