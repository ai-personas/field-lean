import FieldLean.Core.Meta.SetoidSIP
import FieldLean.Core.Meta.CategoriesAndDuality
import FieldLean.Core.Meta.TransferCalculus
import FieldLean.Core.Theories.Lattice
import FieldLean.Core.Functors.GrothendieckAndLocalization
import FieldLean.Core.Normalizers
import FieldLean.Core.Functors.QuotientAndFiniteFields
import FieldLean.Core.Functors.CayleyDicksonAndJets
import FieldLean.Core.Functors.TropicalAndPadic
import FieldLean.Core.DiracSheafTheory
import FieldLean.Algebra.OrderedAndFiniteFields
import FieldLean.Algebra.SymmetricMonoidalCategory
import FieldLean.Algebra.MultivariatePolynomial
import FieldLean.Algebra.HochschildAndMultiSystem

set_option autoImplicit false

/-!
# Setoid Categories, Karoubi Splittings, Comaximal CRT, Galois Frobenius, Spin(3), Tropical, p-Adic & Ring Normalizer Foundations

Zero-axiom constructive algebraic and categorical theorems spanning Setoid adjoint preservation,
Karoubi split-idempotent universal factorizations, Vandermonde binomial convolution, comaximal
ideal Chinese Remainder isomorphisms, `GF(4)`/`GF(9)` Frobenius automorphisms, pure-quaternion
Clifford anticommutators and `Spin(3)` norm invariance, `2×2` min-plus tropical semiring & Bellman
fixed points, `p`-adic ultrametric isosceles triangles, matrix trace cyclic invariance, dagger
unitary closure, binary-squaring/Horner evaluation, and DAG let-sharing ring reflection (`0` axioms).
-/

set_option autoImplicit false
universe u v u1 v1 u2 v2

namespace AxiomaticCircuits

open FieldLean.Core

/-- Right adjoints in any Setoid-enriched `UAdjunction` preserve monomorphisms (`IsUMono`),
    and every `UFunctor` preserves constructive isomorphisms (`UIso`). -/
theorem uRightAdjoint_preserves_isUMono_and_isomorphisms
    {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    {F : UFunctor C D} {G : UFunctor D C} (adj : UAdjunction F G) :
    (∀ {X Y : ObjD} (f : D.Hom X Y), IsUMono D f → IsUMono C (G.map f)) ∧
    (∀ {Obj1 : Type u1} {Obj2 : Type u2}
       {C1 : UCategory.{u1, v1} Obj1} {C2 : UCategory.{u2, v2} Obj2} {A B : Obj1}
       (H : UFunctor C1 C2) (e : UIso C1 A B),
       ∃ e' : UIso C2 (H.obj A) (H.obj B), e'.hom = H.map e.hom ∧ e'.inv = H.map e.inv) :=
  ⟨fun {X Y} f hf => fun {Z : ObjC} (g1 g2 : C.Hom Z (G.obj X))
       (hg : C.equiv (C.comp g1 (G.map f)) (C.comp g2 (G.map f))) =>
    have hNat : ∀ g : C.Hom Z (G.obj X),
        D.equiv (D.comp (F.map (C.comp g (G.map f))) (adj.counit.app Y))
                (D.comp (D.comp (F.map g) (adj.counit.app X)) f) := fun g =>
      D.equiv_trans
        (D.comp_congr (F.map_comp g (G.map f)) (D.equiv_refl (adj.counit.app Y)))
        (D.equiv_trans (D.assoc (F.map g) (F.map (G.map f)) (adj.counit.app Y))
          (D.equiv_trans (D.comp_congr (D.equiv_refl (F.map g)) (adj.counit.naturality f))
            (D.equiv_symm (D.assoc (F.map g) (adj.counit.app X) f))))
    have hMid : D.equiv (D.comp (F.map (C.comp g1 (G.map f))) (adj.counit.app Y))
                        (D.comp (F.map (C.comp g2 (G.map f))) (adj.counit.app Y)) :=
      D.comp_congr (F.map_congr hg) (D.equiv_refl (adj.counit.app Y))
    have hAdj : D.equiv (D.comp (F.map g1) (adj.counit.app X))
                        (D.comp (F.map g2) (adj.counit.app X)) :=
      hf (D.comp (F.map g1) (adj.counit.app X)) (D.comp (F.map g2) (adj.counit.app X))
        (D.equiv_trans (D.equiv_symm (hNat g1)) (D.equiv_trans hMid (hNat g2)))
    have hFwd : C.equiv (C.comp (adj.unit.app Z) (G.map (D.comp (F.map g1) (adj.counit.app X))))
                        (C.comp (adj.unit.app Z) (G.map (D.comp (F.map g2) (adj.counit.app X)))) :=
      C.comp_congr (C.equiv_refl (adj.unit.app Z)) (G.map_congr hAdj)
    C.equiv_trans (C.equiv_symm ((uAdjunction_homSetoid_iso adj Z X).right_inv g1))
      (C.equiv_trans hFwd ((uAdjunction_homSetoid_iso adj Z X).right_inv g2)),
   fun H e => ⟨H.mapIso e, rfl, rfl⟩⟩

/-- Left adjoints in any Setoid-enriched `UAdjunction` preserve epimorphisms (`IsUEpi`),
    and the left adjoint `F` is faithful if and only if every unit component `adj.unit.app X`
    is a monomorphism (`IsUMono`). -/
theorem uLeftAdjoint_preserves_isUEpi_and_faithful_unit_mono
    {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    {F : UFunctor C D} {G : UFunctor D C} (adj : UAdjunction F G) :
    (∀ {X Y : ObjC} (g : C.Hom X Y), IsUEpi C g → IsUEpi D (F.map g)) ∧
    ((∀ {X Y : ObjC} (f1 f2 : C.Hom X Y), D.equiv (F.map f1) (F.map f2) → C.equiv f1 f2) ↔
     (∀ X : ObjC, IsUMono C (adj.unit.app X))) :=
  ⟨fun {X Y} g hg => fun {Z : ObjD} (h1 h2 : D.Hom (F.obj Y) Z)
       (hh : D.equiv (D.comp (F.map g) h1) (D.comp (F.map g) h2)) =>
    have hNat : ∀ h : D.Hom (F.obj Y) Z,
        C.equiv (C.comp (adj.unit.app X) (G.map (D.comp (F.map g) h)))
                (C.comp g (C.comp (adj.unit.app Y) (G.map h))) := fun h =>
      C.equiv_trans
        (C.comp_congr (C.equiv_refl (adj.unit.app X)) (G.map_comp (F.map g) h))
        (C.equiv_trans (C.equiv_symm (C.assoc (adj.unit.app X) (G.map (F.map g)) (G.map h)))
          (C.equiv_trans (C.comp_congr (C.equiv_symm (adj.unit.naturality g)) (C.equiv_refl (G.map h)))
            (C.assoc g (adj.unit.app Y) (G.map h))))
    have hMid : C.equiv (C.comp (adj.unit.app X) (G.map (D.comp (F.map g) h1)))
                        (C.comp (adj.unit.app X) (G.map (D.comp (F.map g) h2))) :=
      C.comp_congr (C.equiv_refl (adj.unit.app X)) (G.map_congr hh)
    have hAdj : C.equiv (C.comp (adj.unit.app Y) (G.map h1))
                        (C.comp (adj.unit.app Y) (G.map h2)) :=
      hg (C.comp (adj.unit.app Y) (G.map h1)) (C.comp (adj.unit.app Y) (G.map h2))
        (C.equiv_trans (C.equiv_symm (hNat h1)) (C.equiv_trans hMid (hNat h2)))
    have hBwd : D.equiv (D.comp (F.map (C.comp (adj.unit.app Y) (G.map h1))) (adj.counit.app Z))
                        (D.comp (F.map (C.comp (adj.unit.app Y) (G.map h2))) (adj.counit.app Z)) :=
      D.comp_congr (F.map_congr hAdj) (D.equiv_refl (adj.counit.app Z))
    D.equiv_trans (D.equiv_symm ((uAdjunction_homSetoid_iso adj Y Z).left_inv h1))
      (D.equiv_trans hBwd ((uAdjunction_homSetoid_iso adj Y Z).left_inv h2)),
   ⟨fun hFaithful X => fun {Z : ObjC} (g1 g2 : C.Hom Z X)
        (hg : C.equiv (C.comp g1 (adj.unit.app X)) (C.comp g2 (adj.unit.app X))) =>
      have hRetract : ∀ g : C.Hom Z X,
          D.equiv (D.comp (F.map (C.comp g (adj.unit.app X))) (adj.counit.app (F.obj X)))
                  (F.map g) := fun g =>
        D.equiv_trans
          (D.comp_congr (F.map_comp g (adj.unit.app X)) (D.equiv_refl (adj.counit.app (F.obj X))))
          (D.equiv_trans (D.assoc (F.map g) (F.map (adj.unit.app X)) (adj.counit.app (F.obj X)))
            (D.equiv_trans (D.comp_congr (D.equiv_refl (F.map g)) (adj.left_triangle X))
              (D.comp_id (F.map g))))
      have hMid : D.equiv (D.comp (F.map (C.comp g1 (adj.unit.app X))) (adj.counit.app (F.obj X)))
                          (D.comp (F.map (C.comp g2 (adj.unit.app X))) (adj.counit.app (F.obj X))) :=
        D.comp_congr (F.map_congr hg) (D.equiv_refl (adj.counit.app (F.obj X)))
      hFaithful g1 g2 (D.equiv_trans (D.equiv_symm (hRetract g1)) (D.equiv_trans hMid (hRetract g2))),
    fun hMono {X Y} f1 f2 hf =>
      have hUnit : C.equiv (C.comp f1 (adj.unit.app Y)) (C.comp f2 (adj.unit.app Y)) :=
        C.equiv_trans (adj.unit.naturality f1)
          (C.equiv_trans (C.comp_congr (C.equiv_refl (adj.unit.app X)) (G.map_congr hf))
            (C.equiv_symm (adj.unit.naturality f2)))
      hMono Y f1 f2 hUnit⟩⟩

end AxiomaticCircuits

set_option autoImplicit false

namespace AxiomaticCircuits

open FieldLean.Core

/-- Split section-retraction pair `(s, r)` in `C` (`s ≫ r ≈ id_A`). -/
def USplitPair.{uObj, uHom} {Obj : Type uObj} (C : UCategory.{uObj, uHom} Obj)
    {A B : Obj} (s : C.Hom A B) (r : C.Hom B A) : Prop :=
  C.equiv (C.comp s r) (C.id A)

/-- Cancellation and balanced-splitting isomorphism criterion for `USplitPair C s r`:
section `s` is monic, retraction `r` is epic (via Rule 4 `OppositeUCat` duality), and
either `IsUEpi C s` or `IsUMono C r` upgrades `(s, r)` directly into a `UIso C A B`. -/
theorem uSplitMono_and_uSplitEpi_cancellation_and_iso_criterion.{uObj, uHom}
    {Obj : Type uObj} (C : UCategory.{uObj, uHom} Obj) {A B : Obj}
    (s : C.Hom A B) (r : C.Hom B A) (h : USplitPair C s r) :
    IsUMono C s ∧ IsUEpi C r ∧
    (IsUEpi C s → ∃ iso : UIso C A B, iso.hom = s ∧ iso.inv = r) ∧
    (IsUMono C r → ∃ iso : UIso C A B, iso.hom = s ∧ iso.inv = r) :=
  have hMono : ∀ (D : UCategory.{uObj, uHom} Obj) {X Y : Obj}
      (s' : D.Hom X Y) (r' : D.Hom Y X), USplitPair D s' r' → IsUMono D s' :=
    fun D {X _} s' r' hsr {Z} g1 g2 hg =>
      have hCancel : ∀ g : D.Hom Z X, D.equiv (D.comp (D.comp g s') r') g := fun g =>
        D.equiv_trans (D.assoc g s' r')
          (D.equiv_trans (D.comp_congr (D.equiv_refl g) hsr) (D.comp_id g))
      D.equiv_trans (D.equiv_symm (hCancel g1))
        (D.equiv_trans (D.comp_congr hg (D.equiv_refl r')) (hCancel g2))
  have hBal : ∀ (D : UCategory.{uObj, uHom} Obj) {X Y : Obj} (s' : D.Hom X Y) (r' : D.Hom Y X),
      USplitPair D s' r' → IsUEpi D s' → D.equiv (D.comp r' s') (D.id Y) :=
    fun D {_ Y} s' r' hsr hepi =>
      hepi (D.comp r' s') (D.id Y)
        (D.equiv_trans (D.equiv_symm (D.assoc s' r' s'))
          (D.equiv_trans (D.comp_congr hsr (D.equiv_refl s'))
            (D.equiv_trans (D.id_comp s') (D.equiv_symm (D.comp_id s')))))
  ⟨hMono C (X := A) (Y := B) s r h,
   ⟨(rule4_mono_iff_opposite_epi C r).mpr (hMono (OppositeUCat C) (X := A) (Y := B) r s h),
    ⟨fun hs =>
       ⟨{ hom := s, inv := r, hom_inv_id := h, inv_hom_id := hBal C (X := A) (Y := B) s r h hs },
        ⟨rfl, rfl⟩⟩,
     fun hr =>
       have hOppEpi : IsUEpi (OppositeUCat C) (A := A) (B := B) r :=
         fun {Z} h1 h2 hcomp => hr (Z := Z) h1 h2 hcomp
       ⟨{ hom := s, inv := r, hom_inv_id := h,
          inv_hom_id := hBal (OppositeUCat C) (X := A) (Y := B) r s h hOppEpi },
        ⟨rfl, rfl⟩⟩⟩⟩⟩

/-- Karoubi idempotent generation and canonical retract uniqueness for `USplitPair`:
`(s1, r1)` induces an idempotent `e = r1 ≫ s1 : B ⟶ B` absorbing `s1` and `r1`, and any
splitting `(A2, s2, r2)` of the same idempotent (`r1 ≫ s1 ≈ r2 ≫ s2`) yields a canonical
section-intertwining `UIso C A1 A2` via `s1 ≫ r2` and `s2 ≫ r1`, unique up to `C.equiv`. -/
theorem uSplitPair_induces_karoubi_idempotent_and_unique_splitting_iso.{uObj, uHom}
    {Obj : Type uObj} (C : UCategory.{uObj, uHom} Obj) {A1 B : Obj}
    (s1 : C.Hom A1 B) (r1 : C.Hom B A1) (h1 : USplitPair C s1 r1) :
    C.equiv (C.comp (C.comp r1 s1) (C.comp r1 s1)) (C.comp r1 s1) ∧
    C.equiv (C.comp s1 (C.comp r1 s1)) s1 ∧
    C.equiv (C.comp (C.comp r1 s1) r1) r1 ∧
    (∀ {A2 : Obj} (s2 : C.Hom A2 B) (r2 : C.Hom B A2),
      USplitPair C s2 r2 → C.equiv (C.comp r1 s1) (C.comp r2 s2) →
      ∃ iso : UIso C A1 A2,
        iso.hom = C.comp s1 r2 ∧ iso.inv = C.comp s2 r1 ∧
        C.equiv (C.comp iso.hom s2) s1 ∧
        (∀ φ : C.Hom A1 A2, C.equiv (C.comp φ s2) s1 → C.equiv φ iso.hom)) :=
  have hAbsorbS : ∀ {X : Obj} (u : C.Hom X B) (v : C.Hom B X),
      USplitPair C u v → C.equiv (C.comp u (C.comp v u)) u := fun {_} u v huv =>
    C.equiv_trans (C.equiv_symm (C.assoc u v u))
      (C.equiv_trans (C.comp_congr huv (C.equiv_refl u)) (C.id_comp u))
  have hAbsorbR : ∀ {X : Obj} (u : C.Hom X B) (v : C.Hom B X),
      USplitPair C u v → C.equiv (C.comp (C.comp v u) v) v := fun {_} u v huv =>
    C.equiv_trans (C.assoc v u v)
      (C.equiv_trans (C.comp_congr (C.equiv_refl v) huv) (C.comp_id v))
  have hIdem : C.equiv (C.comp (C.comp r1 s1) (C.comp r1 s1)) (C.comp r1 s1) :=
    C.equiv_trans (C.assoc r1 s1 (C.comp r1 s1))
      (C.comp_congr (C.equiv_refl r1) (hAbsorbS s1 r1 h1))
  have hCross : ∀ {X1 X2 : Obj} (u1 : C.Hom X1 B) (v1 : C.Hom B X1)
      (u2 : C.Hom X2 B) (v2 : C.Hom B X2), USplitPair C u1 v1 →
      C.equiv (C.comp v2 u2) (C.comp v1 u1) →
      C.equiv (C.comp (C.comp u1 v2) (C.comp u2 v1)) (C.id X1) :=
    fun {_ _} u1 v1 u2 v2 hu1 hve =>
      have hInner : C.equiv (C.comp v2 (C.comp u2 v1)) v1 :=
        C.equiv_trans (C.equiv_symm (C.assoc v2 u2 v1))
          (C.equiv_trans (C.comp_congr hve (C.equiv_refl v1)) (hAbsorbR u1 v1 hu1))
      C.equiv_trans (C.assoc u1 v2 (C.comp u2 v1))
        (C.equiv_trans (C.comp_congr (C.equiv_refl u1) hInner) hu1)
  ⟨hIdem, ⟨hAbsorbS s1 r1 h1, ⟨hAbsorbR s1 r1 h1, fun {A2} s2 r2 h2 he =>
    let iso : UIso C A1 A2 :=
      { hom := C.comp s1 r2, inv := C.comp s2 r1,
        hom_inv_id := hCross s1 r1 s2 r2 h1 (C.equiv_symm he),
        inv_hom_id := hCross s2 r2 s1 r1 h2 he }
    have hIntertwine : C.equiv (C.comp iso.hom s2) s1 :=
      C.equiv_trans (C.assoc s1 r2 s2)
        (C.equiv_trans (C.comp_congr (C.equiv_refl s1) (C.equiv_symm he)) (hAbsorbS s1 r1 h1))
    have hUnique : ∀ φ : C.Hom A1 A2, C.equiv (C.comp φ s2) s1 → C.equiv φ iso.hom :=
      fun φ hφ =>
        C.equiv_trans (C.equiv_symm (C.comp_id φ))
          (C.equiv_trans (C.comp_congr (C.equiv_refl φ) (C.equiv_symm h2))
            (C.equiv_trans (C.equiv_symm (C.assoc φ s2 r2)) (C.comp_congr hφ (C.equiv_refl r2))))
    ⟨iso, ⟨rfl, ⟨rfl, ⟨hIntertwine, hUnique⟩⟩⟩⟩⟩⟩⟩

end AxiomaticCircuits

namespace AxiomaticCircuits
open FieldLean.Core

/-- Canonical zero-axiom finite sum `∑_{i=0}^n f i` on `Nat`. -/
def uBinomFinSum : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => uBinomFinSum n f + f (n + 1)

/-- Pascal binomial boundary values, reflection symmetry, and `2^n` row-sum identity. -/
theorem uChoose_pascal_symmetry_and_row_power_two_sum :
    (∀ n : Nat, uChoose n 0 = 1 ∧ uChoose n n = 1) ∧
    (∀ n k : Nat, n < k → uChoose n k = 0) ∧
    (∀ n k : Nat, k ≤ n → uChoose n k = uChoose n (n - k)) ∧
    (∀ n : Nat, uBinomFinSum n (fun k => uChoose n k) = 2 ^ n) := by
  have hAddAssoc : ∀ a b c : Nat, (a + b) + c = a + (b + c) := fun a b => Nat.rec (motive := fun c => (a + b) + c = a + (b + c)) rfl (fun _ ih => congrArg Nat.succ ih)
  have hAddComm : ∀ a b : Nat, a + b = b + a := fun a => Nat.rec (motive := fun b => a + b = b + a) (uNatSemiring.zero_add a).symm (fun b ih => (congrArg Nat.succ ih).trans (uNat_succ_add b a).symm)
  have hAddLeftComm : ∀ a b c : Nat, a + (b + c) = b + (a + c) := fun a b c => (hAddAssoc a b c).symm.trans ((congrArg (· + c) (hAddComm a b)).trans (hAddAssoc b a c))
  have hAddFour : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => (hAddAssoc a b (c + d)).trans ((congrArg (a + ·) (hAddLeftComm b c d)).trans (hAddAssoc a c (b + d)).symm)
  have hLeInv : ∀ {a m : Nat}, a + 1 ≤ m → match m with | 0 => False | b + 1 => a ≤ b := fun {_} {_} h => by
    induction h with
    | refl => exact Nat.le.refl
    | @step m' _ ih =>
      cases m' with
      | zero => exact False.elim ih
      | succ _ => exact Nat.le.step ih
  have hOneLeSucc : ∀ m : Nat, 1 ≤ m + 1 := Nat.rec (motive := fun m => 1 ≤ m + 1) Nat.le.refl (fun _ ih => Nat.le.step ih)
  have hSuccLeSucc : ∀ {a b : Nat}, a ≤ b → a + 1 ≤ b + 1 := fun {_} {_} h => by
    induction h with
    | refl => exact Nat.le.refl
    | step _ ih => exact Nat.le.step ih
  have hSubSucc : ∀ a b : Nat, (a + 1) - (b + 1) = a - b := fun a => Nat.rec (motive := fun b => (a + 1) - (b + 1) = a - b) rfl (fun _ ih => congrArg Nat.pred ih)
  have hSubSelf : ∀ a : Nat, a - a = 0 := Nat.rec (motive := fun a => a - a = 0) rfl (fun a ih => (hSubSucc a a).trans ih)
  have hSubDecomp : ∀ k n : Nat, k ≤ n → k = n ∨ (k + 1 ≤ n ∧ (n + 1) - (k + 1) = (n - (k + 1)) + 1) := Nat.rec (motive := fun k => ∀ n : Nat, k ≤ n → k = n ∨ (k + 1 ≤ n ∧ (n + 1) - (k + 1) = (n - (k + 1)) + 1))
    (Nat.rec (motive := fun n => 0 ≤ n → 0 = n ∨ (1 ≤ n ∧ (n + 1) - 1 = (n - 1) + 1)) (fun _ => Or.inl rfl) (fun m _ _ => Or.inr ⟨hOneLeSucc m, rfl⟩))
    (fun k ih => Nat.rec (motive := fun n => k + 1 ≤ n → k + 1 = n ∨ (k + 2 ≤ n ∧ (n + 1) - (k + 2) = (n - (k + 2)) + 1)) (fun hk => False.elim (hLeInv hk))
      (fun n _ hk => match ih n (hLeInv hk) with
        | Or.inl hEq => Or.inl (congrArg Nat.succ hEq)
        | Or.inr hP => Or.inr ⟨hSuccLeSucc hP.1, (hSubSucc (n + 1) (k + 1)).trans (hP.2.trans (congrArg (· + 1) (hSubSucc n (k + 1)).symm))⟩))
  have hZeroRight : ∀ n : Nat, uChoose n 0 = 1 := Nat.rec (motive := fun n => uChoose n 0 = 1) rfl (fun _ _ => rfl)
  have hGtZero : ∀ n k : Nat, n < k → uChoose n k = 0 := Nat.rec (motive := fun n => ∀ k : Nat, n < k → uChoose n k = 0)
    (Nat.rec (motive := fun k => 0 < k → uChoose 0 k = 0) (fun hk => False.elim (hLeInv hk)) (fun _ _ _ => rfl))
    (fun n ih => Nat.rec (motive := fun k => n + 1 < k → uChoose (n + 1) k = 0) (fun hk => False.elim (hLeInv hk)) (fun k _ hk => (congrArg (· + uChoose n (k + 1)) (ih k (hLeInv hk))).trans ((uNatSemiring.zero_add (uChoose n (k + 1))).trans (ih (k + 1) (Nat.le.step (hLeInv hk))))))
  have hDiag : ∀ n : Nat, uChoose n n = 1 := Nat.rec (motive := fun n => uChoose n n = 1) rfl (fun n ih => (congrArg (· + uChoose n (n + 1)) ih).trans (congrArg ((1 : Nat) + ·) (hGtZero n (n + 1) Nat.le.refl)))
  have hSymm : ∀ n k : Nat, k ≤ n → uChoose n k = uChoose n (n - k) := Nat.rec (motive := fun n => ∀ k : Nat, k ≤ n → uChoose n k = uChoose n (n - k))
    (Nat.rec (motive := fun k => k ≤ 0 → uChoose 0 k = uChoose 0 (0 - k)) (fun _ => rfl) (fun _ _ hk => False.elim (hLeInv hk)))
    (fun n ih => Nat.rec (motive := fun k => k ≤ n + 1 → uChoose (n + 1) k = uChoose (n + 1) ((n + 1) - k)) (fun _ => (hDiag (n + 1)).symm)
      (fun k _ hk => match hSubDecomp k n (hLeInv hk) with
        | Or.inl hEq => by rw [hEq, hDiag (n + 1), hSubSelf (n + 1), hZeroRight (n + 1)]
        | Or.inr hP =>
          let m := n - (k + 1)
          let h1 : uChoose n k = uChoose n (m + 1) := (ih k (hLeInv hk)).trans (congrArg (uChoose n) ((hSubSucc n k).symm.trans hP.2))
          (congrArg (· + uChoose n (k + 1)) h1).trans ((congrArg (uChoose n (m + 1) + ·) (ih (k + 1) hP.1)).trans ((hAddComm (uChoose n (m + 1)) (uChoose n m)).trans (congrArg (uChoose (n + 1)) hP.2.symm)))))
  have hSumSuccLeft : ∀ (m : Nat) (f : Nat → Nat), uBinomFinSum (m + 1) f = f 0 + uBinomFinSum m (fun k => f (k + 1)) := fun m f => Nat.rec (motive := fun r => uBinomFinSum (r + 1) f = f 0 + uBinomFinSum r (fun k => f (k + 1))) rfl (fun r ih => (congrArg (· + f (r + 2)) ih).trans (hAddAssoc (f 0) (uBinomFinSum r (fun k => f (k + 1))) (f (r + 2)))) m
  have hSumAdd : ∀ (m : Nat) (f g : Nat → Nat), uBinomFinSum m (fun k => f k + g k) = uBinomFinSum m f + uBinomFinSum m g := fun m f g => Nat.rec (motive := fun r => uBinomFinSum r (fun k => f k + g k) = uBinomFinSum r f + uBinomFinSum r g) rfl (fun r ih => (congrArg (· + (f (r + 1) + g (r + 1))) ih).trans (hAddFour (uBinomFinSum r f) (uBinomFinSum r g) (f (r + 1)) (g (r + 1)))) m
  have hRowSum : ∀ n : Nat, uBinomFinSum n (fun k => uChoose n k) = 2 ^ n := Nat.rec (motive := fun n => uBinomFinSum n (fun k => uChoose n k) = 2 ^ n) rfl (fun n ih =>
    let sB := uBinomFinSum n (fun k => uChoose n (k + 1))
    let sShift : 1 + sB = 2 ^ n := (congrArg (· + sB) (hZeroRight n)).symm.trans ((hSumSuccLeft n (fun k => uChoose n k)).symm.trans ((congrArg (· + uChoose n (n + 1)) ih).trans (congrArg (2 ^ n + ·) (hGtZero n (n + 1) Nat.le.refl))))
    (hSumSuccLeft n (fun k => uChoose (n + 1) k)).trans ((congrArg ((1 : Nat) + ·) (hSumAdd n (fun k => uChoose n k) (fun k => uChoose n (k + 1)))).trans ((hAddLeftComm 1 (uBinomFinSum n (fun k => uChoose n k)) sB).trans ((congrArg (· + (1 + sB)) ih).trans ((congrArg (2 ^ n + ·) sShift).trans (congrArg (· + 2 ^ n) (uNatSemiring.zero_add (2 ^ n))).symm)))))
  exact ⟨fun n => ⟨hZeroRight n, hDiag n⟩, hGtZero, hSymm, hRowSum⟩

/-- Binomial absorption law `(k+1) C(n+1, k+1) = (n+1) C(n, k)` and Chu–Vandermonde convolution. -/
theorem uChoose_absorption_and_vandermonde_convolution :
    (∀ n k : Nat, (k + 1) * uChoose (n + 1) (k + 1) = (n + 1) * uChoose n k) ∧
    (∀ m n k : Nat, uBinomFinSum k (fun j => uChoose m j * uChoose n (k - j)) = uChoose (m + n) k) := by
  have hZeroRight : ∀ n : Nat, uChoose n 0 = 1 := fun n => (uChoose_pascal_symmetry_and_row_power_two_sum.1 n).1
  have hAddAssoc : ∀ a b c : Nat, (a + b) + c = a + (b + c) := fun a b => Nat.rec (motive := fun c => (a + b) + c = a + (b + c)) rfl (fun _ ih => congrArg Nat.succ ih)
  have hAddComm : ∀ a b : Nat, a + b = b + a := fun a => Nat.rec (motive := fun b => a + b = b + a) (uNatSemiring.zero_add a).symm (fun b ih => (congrArg Nat.succ ih).trans (uNat_succ_add b a).symm)
  have hAddLeftComm : ∀ a b c : Nat, a + (b + c) = b + (a + c) := fun a b c => (hAddAssoc a b c).symm.trans ((congrArg (· + c) (hAddComm a b)).trans (hAddAssoc b a c))
  have hAddFour : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => (hAddAssoc a b (c + d)).trans ((congrArg (a + ·) (hAddLeftComm b c d)).trans (hAddAssoc a c (b + d)).symm)
  have hMulAdd : ∀ a b c : Nat, a * (b + c) = a * b + a * c := fun a b => Nat.rec (motive := fun c => a * (b + c) = a * b + a * c) rfl (fun c ih => (congrArg (· + a) ih).trans (hAddAssoc (a * b) (a * c) a))
  have hAddMul : ∀ a b c : Nat, (a + b) * c = a * c + b * c := fun a b c => (uNat_mul_comm (a + b) c).trans ((hMulAdd c a b).trans ((congrArg (· + c * b) (uNat_mul_comm c a)).trans (congrArg (a * c + ·) (uNat_mul_comm c b))))
  have hOneMul : ∀ a : Nat, 1 * a = a := fun a => (uNat_mul_comm 1 a).trans (uNatSemiring.zero_add a)
  have hSubSucc : ∀ a b : Nat, (a + 1) - (b + 1) = a - b := fun a => Nat.rec (motive := fun b => (a + 1) - (b + 1) = a - b) rfl (fun _ ih => congrArg Nat.pred ih)
  have hAbsorb : ∀ n k : Nat, (k + 1) * uChoose (n + 1) (k + 1) = (n + 1) * uChoose n k := Nat.rec (motive := fun n => ∀ k : Nat, (k + 1) * uChoose (n + 1) (k + 1) = (n + 1) * uChoose n k)
    (Nat.rec (motive := fun k => (k + 1) * uChoose 1 (k + 1) = 1 * uChoose 0 k) rfl (fun _ _ => rfl))
    (fun n ih => Nat.rec (motive := fun k => (k + 1) * uChoose (n + 2) (k + 1) = (n + 2) * uChoose (n + 1) k)
      (let hC1 : uChoose (n + 1) 1 = n + 1 := (hOneMul (uChoose (n + 1) 1)).symm.trans ((ih 0).trans ((congrArg ((n + 1) * ·) (hZeroRight n)).trans (uNatSemiring.zero_add (n + 1))))
       (hOneMul (1 + uChoose (n + 1) 1)).trans ((congrArg ((1 : Nat) + ·) hC1).trans ((hAddComm 1 (n + 1)).trans (uNatSemiring.zero_add (n + 2)).symm)))
      (fun k _ =>
        let x := uChoose (n + 1) (k + 1)
        let a := (n + 1) * uChoose n k
        let b := (n + 1) * uChoose n (k + 1)
        let p4 : (k + 2) * x + (k + 2) * uChoose (n + 1) (k + 2) = (a + x) + b := (congrArg (· + (k + 2) * uChoose (n + 1) (k + 2)) ((uNat_succ_mul (k + 1) x).trans (congrArg (· + x) (ih k)))).trans (congrArg ((a + x) + ·) (ih (k + 1)))
        let p5 : (a + x) + b = (n + 2) * x := (hAddAssoc a x b).trans ((congrArg (a + ·) (hAddComm x b)).trans ((hAddAssoc a b x).symm.trans ((congrArg (· + x) (hMulAdd (n + 1) (uChoose n k) (uChoose n (k + 1))).symm).trans (uNat_succ_mul (n + 1) x).symm)))
        (hMulAdd (k + 2) x (uChoose (n + 1) (k + 2))).trans (p4.trans p5)))
  have hSumSuccLeft : ∀ (r : Nat) (f : Nat → Nat), uBinomFinSum (r + 1) f = f 0 + uBinomFinSum r (fun j => f (j + 1)) := fun r f => Nat.rec (motive := fun s => uBinomFinSum (s + 1) f = f 0 + uBinomFinSum s (fun j => f (j + 1))) rfl (fun s ih => (congrArg (· + f (s + 2)) ih).trans (hAddAssoc (f 0) (uBinomFinSum s (fun j => f (j + 1))) (f (s + 2)))) r
  have hSumAdd : ∀ (r : Nat) (f g : Nat → Nat), uBinomFinSum r (fun j => f j + g j) = uBinomFinSum r f + uBinomFinSum r g := fun r f g => Nat.rec (motive := fun s => uBinomFinSum s (fun j => f j + g j) = uBinomFinSum s f + uBinomFinSum s g) rfl (fun s ih => (congrArg (· + (f (s + 1) + g (s + 1))) ih).trans (hAddFour (uBinomFinSum s f) (uBinomFinSum s g) (f (s + 1)) (g (s + 1)))) r
  have hSumCongr : ∀ (r : Nat) (f g : Nat → Nat), (∀ j, f j = g j) → uBinomFinSum r f = uBinomFinSum r g := fun r f g hfg => Nat.rec (motive := fun s => uBinomFinSum s f = uBinomFinSum s g) (hfg 0) (fun s ih => (congrArg (· + f (s + 1)) ih).trans (congrArg (uBinomFinSum s g + ·) (hfg (s + 1)))) r
  have hSumZero : ∀ r : Nat, uBinomFinSum r (fun _ => 0) = 0 := Nat.rec (motive := fun r => uBinomFinSum r (fun _ => 0) = 0) rfl (fun _ ih => congrArg (· + 0) ih)
  have hVandermonde : ∀ m n k : Nat, uBinomFinSum k (fun j => uChoose m j * uChoose n (k - j)) = uChoose (m + n) k := Nat.rec (motive := fun m => ∀ n k : Nat, uBinomFinSum k (fun j => uChoose m j * uChoose n (k - j)) = uChoose (m + n) k)
    (fun n => Nat.rec (motive := fun k => uBinomFinSum k (fun j => uChoose 0 j * uChoose n (k - j)) = uChoose (0 + n) k)
      ((hOneMul (uChoose n 0)).trans (congrArg (fun x => uChoose x 0) (uNatSemiring.zero_add n).symm))
      (fun k _ =>
        let zf := fun j => 0 * uChoose n ((k + 1) - (j + 1))
        let hTail : uBinomFinSum k zf = 0 := (hSumCongr k zf (fun _ => 0) (fun j => uNatSemiring.zero_mul (uChoose n ((k + 1) - (j + 1))))).trans (hSumZero k)
        (hSumSuccLeft k (fun j => uChoose 0 j * uChoose n ((k + 1) - j))).trans ((congrArg (· + uBinomFinSum k zf) (hOneMul (uChoose n (k + 1)))).trans ((congrArg (uChoose n (k + 1) + ·) hTail).trans (congrArg (fun x => uChoose x (k + 1)) (uNatSemiring.zero_add n).symm)))))
    (fun m ih n => Nat.rec (motive := fun k => uBinomFinSum k (fun j => uChoose (m + 1) j * uChoose n (k - j)) = uChoose ((m + 1) + n) k) ((hOneMul (uChoose n 0)).trans ((hZeroRight n).trans (hZeroRight ((m + 1) + n)).symm))
      (fun k _ =>
        let fA := fun j => uChoose m j * uChoose n (k - j)
        let fB := fun j => uChoose m (j + 1) * uChoose n ((k + 1) - (j + 1))
        let fAB := fun j => (uChoose m j + uChoose m (j + 1)) * uChoose n ((k + 1) - (j + 1))
        let vSplit : uBinomFinSum k fAB = uBinomFinSum k fA + uBinomFinSum k fB := (hSumCongr k fAB (fun j => fA j + fB j) (fun j => (hAddMul (uChoose m j) (uChoose m (j + 1)) (uChoose n ((k + 1) - (j + 1)))).trans (congrArg (fun x => uChoose m j * uChoose n x + fB j) (hSubSucc k j)))).trans (hSumAdd k fA fB)
        let vSec : 1 * uChoose n (k + 1) + uBinomFinSum k fB = uChoose (m + n) (k + 1) := (congrArg (fun x => x * uChoose n (k + 1) + uBinomFinSum k fB) (hZeroRight m).symm).trans ((hSumSuccLeft k (fun j => uChoose m j * uChoose n ((k + 1) - j))).symm.trans (ih n (k + 1)))
        (hSumSuccLeft k (fun j => uChoose (m + 1) j * uChoose n ((k + 1) - j))).trans ((congrArg (1 * uChoose n (k + 1) + ·) vSplit).trans ((hAddLeftComm (1 * uChoose n (k + 1)) (uBinomFinSum k fA) (uBinomFinSum k fB)).trans ((congrArg (· + (1 * uChoose n (k + 1) + uBinomFinSum k fB)) (ih n k)).trans ((congrArg (uChoose (m + n) k + ·) vSec).trans (congrArg (fun x => uChoose x (k + 1)) (uNat_succ_add m n).symm)))))))
  exact ⟨hAbsorb, hVandermonde⟩
end AxiomaticCircuits

namespace AxiomaticCircuits

open FieldLean.Core

/-- Intersection `I ∩ J` of two `UIdeal`s in a `USetoidCommRing`. -/
def uIdealInter {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (I J : UIdeal R) : UIdeal R where
  mem          := fun x => I.mem x ∧ J.mem x
  mem_congr    := fun h ⟨hi, hj⟩ => ⟨I.mem_congr h hi, J.mem_congr h hj⟩
  zero_mem     := ⟨I.zero_mem, J.zero_mem⟩
  add_mem      := fun ⟨hi1, hj1⟩ ⟨hi2, hj2⟩ => ⟨I.add_mem hi1 hi2, J.add_mem hj1 hj2⟩
  neg_mem      := fun ⟨hi, hj⟩ => ⟨I.neg_mem hi, J.neg_mem hj⟩
  mul_left_mem := fun r {_} ⟨hi, hj⟩ => ⟨I.mul_left_mem r hi, J.mul_left_mem r hj⟩

/-- Direct-product `SetoidCarrier` `S1 × S2` with componentwise equivalence. -/
def uProdSetoid (S1 S2 : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := S1.Carrier × S2.Carrier
  equiv   := fun p q => S1.equiv p.1 q.1 ∧ S2.equiv p.2 q.2
  refl    := fun p => ⟨S1.refl p.1, S2.refl p.2⟩
  symm    := fun ⟨h1, h2⟩ => ⟨S1.symm h1, S2.symm h2⟩
  trans   := fun ⟨h1, h2⟩ ⟨k1, k2⟩ => ⟨S1.trans h1 k1, S2.trans h2 k2⟩

/-- Direct-product commutative ring `R1 × R2` over `uProdSetoid S1 S2`. -/
def uProdCommRing {S1 S2 : SetoidCarrier.{u}} (R1 : USetoidCommRing S1) (R2 : USetoidCommRing S2) :
    USetoidCommRing (uProdSetoid S1 S2) :=
  { zero := (R1.zero, R2.zero), one := (R1.one, R2.one),
    add := fun p q => (R1.add p.1 q.1, R2.add p.2 q.2), neg := fun p => (R1.neg p.1, R2.neg p.2),
    sub := fun p q => (R1.sub p.1 q.1, R2.sub p.2 q.2), mul := fun p q => (R1.mul p.1 q.1, R2.mul p.2 q.2),
    add_congr := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨R1.add_congr hx1 hy1, R2.add_congr hx2 hy2⟩,
    mul_congr := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨R1.mul_congr hx1 hy1, R2.mul_congr hx2 hy2⟩,
    neg_congr := fun ⟨hx1, hx2⟩ => ⟨R1.neg_congr hx1, R2.neg_congr hx2⟩,
    sub_def := fun p q => ⟨R1.sub_def p.1 q.1, R2.sub_def p.2 q.2⟩,
    add_assoc := fun p q r => ⟨R1.add_assoc p.1 q.1 r.1, R2.add_assoc p.2 q.2 r.2⟩,
    mul_assoc := fun p q r => ⟨R1.mul_assoc p.1 q.1 r.1, R2.mul_assoc p.2 q.2 r.2⟩,
    add_comm := fun p q => ⟨R1.add_comm p.1 q.1, R2.add_comm p.2 q.2⟩, mul_comm := fun p q => ⟨R1.mul_comm p.1 q.1, R2.mul_comm p.2 q.2⟩,
    zero_add := fun p => ⟨R1.zero_add p.1, R2.zero_add p.2⟩, add_zero := fun p => ⟨R1.add_zero p.1, R2.add_zero p.2⟩,
    neg_add_cancel := fun p => ⟨R1.neg_add_cancel p.1, R2.neg_add_cancel p.2⟩, add_neg_cancel := fun p => ⟨R1.add_neg_cancel p.1, R2.add_neg_cancel p.2⟩,
    one_mul := fun p => ⟨R1.one_mul p.1, R2.one_mul p.2⟩, mul_one := fun p => ⟨R1.mul_one p.1, R2.mul_one p.2⟩,
    zero_mul := fun p => ⟨R1.zero_mul p.1, R2.zero_mul p.2⟩, mul_zero := fun p => ⟨R1.mul_zero p.1, R2.mul_zero p.2⟩,
    left_distrib := fun p q r => ⟨R1.left_distrib p.1 q.1 r.1, R2.left_distrib p.2 q.2 r.2⟩,
    right_distrib := fun p q r => ⟨R1.right_distrib p.1 q.1 r.1, R2.right_distrib p.2 q.2 r.2⟩ }

/-- Comaximal CRT lift congruences `x ≡ a (mod I)`, `x ≡ b (mod J)` and `I ∩ J ⊆ I · J`. -/
theorem uComaximalIdeals_intersection_equals_product_and_crt_surjective
    {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (I J : UIdeal R)
    (u v : S.Carrier) (hu : I.mem u) (hv : J.mem v) (huv : S.equiv (R.add u v) R.one) :
    (∀ a b : S.Carrier, I.mem (R.sub (R.add (R.mul a v) (R.mul b u)) a) ∧
                        J.mem (R.sub (R.add (R.mul a v) (R.mul b u)) b)) ∧
    (∀ z : S.Carrier, (uIdealInter R I J).mem z →
      S.equiv z (R.add (R.mul z u) (R.mul z v)) ∧ S.equiv z (R.add (R.mul u z) (R.mul z v)) ∧
      (I.mem u ∧ J.mem z) ∧ (I.mem z ∧ J.mem v)) :=
  have h_mod : ∀ (K : UIdeal R) (p q : S.Carrier), K.mem p → S.equiv (R.add p q) R.one →
      ∀ c d : S.Carrier, K.mem (R.sub (R.add (R.mul c q) (R.mul d p)) c) := fun K p q hp hpq c d =>
    have hc : S.equiv (R.add (R.mul c q) (R.mul c p)) c :=
      S.trans (R.add_comm (R.mul c q) (R.mul c p))
        (S.trans (S.symm (R.left_distrib c p q)) (S.trans (R.mul_congr (S.refl c) hpq) (R.mul_one c)))
    have h1 : S.equiv (R.mul (R.sub d c) p) (R.add (R.mul d p) (R.neg (R.mul c p))) :=
      S.trans (R.mul_congr (R.sub_def d c) (S.refl p))
        (S.trans (R.right_distrib d (R.neg c) p) (R.add_congr (S.refl (R.mul d p)) (uRing_neg_mul R.toUSetoidRing c p)))
    have h2 : S.equiv (R.add (R.mul d p) (R.neg (R.mul c p)))
        (R.add (R.add (R.mul c q) (R.mul d p)) (R.add (R.neg (R.mul c q)) (R.neg (R.mul c p)))) :=
      S.trans (S.symm (R.zero_add (R.add (R.mul d p) (R.neg (R.mul c p)))))
        (S.trans (R.add_congr (S.symm (R.add_neg_cancel (R.mul c q))) (S.refl (R.add (R.mul d p) (R.neg (R.mul c p)))))
          (uCommMonoid_add4_swap R.toUSetoidCommMonoid (R.mul c q) (R.neg (R.mul c q)) (R.mul d p) (R.neg (R.mul c p))))
    have h3 : S.equiv (R.add (R.add (R.mul c q) (R.mul d p)) (R.add (R.neg (R.mul c q)) (R.neg (R.mul c p))))
        (R.sub (R.add (R.mul c q) (R.mul d p)) c) :=
      S.trans (R.add_congr (S.refl (R.add (R.mul c q) (R.mul d p)))
          (S.trans (S.symm (uRing_neg_add R.toUSetoidRing (R.mul c q) (R.mul c p))) (R.neg_congr hc)))
        (S.symm (R.sub_def (R.add (R.mul c q) (R.mul d p)) c))
    K.mem_congr (S.trans h1 (S.trans h2 h3)) (K.mul_left_mem (R.sub d c) hp)
  ⟨fun a b => ⟨h_mod I u v hu huv a b,
    J.mem_congr (uRing_sub_congr R.toUSetoidRing (R.add_comm (R.mul b u) (R.mul a v)) (S.refl b))
      (h_mod J v u hv (S.trans (R.add_comm v u) huv) b a)⟩,
   fun z hz =>
    have hsum : S.equiv z (R.add (R.mul z u) (R.mul z v)) :=
      S.trans (S.symm (R.mul_one z)) (S.trans (R.mul_congr (S.refl z) (S.symm huv)) (R.left_distrib z u v))
    ⟨hsum, S.trans hsum (R.add_congr (R.mul_comm z u) (S.refl (R.mul z v))), ⟨hu, hz.2⟩, ⟨hz.1, hv⟩⟩⟩

/-- Canonical forward Chinese Remainder `URingHom` `R / (I ∩ J) → (R / I) × (R / J)`. -/
def uCRTForwardHom {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (I J : UIdeal R) :
    URingHom (UQuotientCommRing R (uIdealInter R I J)) (uProdCommRing (UQuotientCommRing R I) (UQuotientCommRing R J)) where
  map      := { toFun := fun x => (x, x), congr := fun ⟨hi, hj⟩ => ⟨hi, hj⟩ }
  map_zero := ⟨(UQuotientRingSetoid R I).refl R.zero, (UQuotientRingSetoid R J).refl R.zero⟩
  map_one  := ⟨(UQuotientRingSetoid R I).refl R.one, (UQuotientRingSetoid R J).refl R.one⟩
  map_add  := fun x y => ⟨(UQuotientRingSetoid R I).refl (R.add x y), (UQuotientRingSetoid R J).refl (R.add x y)⟩
  map_mul  := fun x y => ⟨(UQuotientRingSetoid R I).refl (R.mul x y), (UQuotientRingSetoid R J).refl (R.mul x y)⟩

/-- Comaximal backward Chinese Remainder `URingHom` `(R / I) × (R / J) → R / (I ∩ J)`. -/
def uCRTBackwardHom {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (I J : UIdeal R)
    (u v : S.Carrier) (hu : I.mem u) (hv : J.mem v) (huv : S.equiv (R.add u v) R.one) :
    URingHom (uProdCommRing (UQuotientCommRing R I) (UQuotientCommRing R J)) (UQuotientCommRing R (uIdealInter R I J)) where
  map := { toFun := fun p => R.add (R.mul p.1 v) (R.mul p.2 u),
           congr := fun {p q} ⟨hp1, hp2⟩ =>
             have h := (uComaximalIdeals_intersection_equals_product_and_crt_surjective R I J u v hu hv huv).1
             ⟨(UQuotientRingSetoid R I).trans (h p.1 p.2).1 ((UQuotientRingSetoid R I).trans hp1 ((UQuotientRingSetoid R I).symm (h q.1 q.2).1)),
              (UQuotientRingSetoid R J).trans (h p.1 p.2).2 ((UQuotientRingSetoid R J).trans hp2 ((UQuotientRingSetoid R J).symm (h q.1 q.2).2))⟩ }
  map_zero := (uComaximalIdeals_intersection_equals_product_and_crt_surjective R I J u v hu hv huv).1 R.zero R.zero
  map_one  := (uComaximalIdeals_intersection_equals_product_and_crt_surjective R I J u v hu hv huv).1 R.one R.one
  map_add  := fun p q =>
    have h := (uComaximalIdeals_intersection_equals_product_and_crt_surjective R I J u v hu hv huv).1
    ⟨(UQuotientRingSetoid R I).trans (h (R.add p.1 q.1) (R.add p.2 q.2)).1 ((UQuotientRingSetoid R I).symm ((UQuotientCommRing R I).add_congr (h p.1 p.2).1 (h q.1 q.2).1)),
     (UQuotientRingSetoid R J).trans (h (R.add p.1 q.1) (R.add p.2 q.2)).2 ((UQuotientRingSetoid R J).symm ((UQuotientCommRing R J).add_congr (h p.1 p.2).2 (h q.1 q.2).2))⟩
  map_mul  := fun p q =>
    have h := (uComaximalIdeals_intersection_equals_product_and_crt_surjective R I J u v hu hv huv).1
    ⟨(UQuotientRingSetoid R I).trans (h (R.mul p.1 q.1) (R.mul p.2 q.2)).1 ((UQuotientRingSetoid R I).symm ((UQuotientCommRing R I).mul_congr (h p.1 p.2).1 (h q.1 q.2).1)),
     (UQuotientRingSetoid R J).trans (h (R.mul p.1 q.1) (R.mul p.2 q.2)).2 ((UQuotientRingSetoid R J).symm ((UQuotientCommRing R J).mul_congr (h p.1 p.2).2 (h q.1 q.2).2))⟩

/-- Chinese Remainder `SetoidIso` + bidirectional `URingHom` between `R / (I ∩ J)` and `(R / I) × (R / J)`. -/
theorem uQuotientRing_comaximal_chinese_remainder_ring_iso
    {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (I J : UIdeal R)
    (u v : S.Carrier) (hu : I.mem u) (hv : J.mem v) (huv : S.equiv (R.add u v) R.one) :
    ∃ (fwd : URingHom (UQuotientCommRing R (uIdealInter R I J)) (uProdCommRing (UQuotientCommRing R I) (UQuotientCommRing R J)))
      (bwd : URingHom (uProdCommRing (UQuotientCommRing R I) (UQuotientCommRing R J)) (UQuotientCommRing R (uIdealInter R I J)))
      (_iso : SetoidIso (UQuotientRingSetoid R (uIdealInter R I J)) (uProdSetoid (UQuotientRingSetoid R I) (UQuotientRingSetoid R J))),
      (∀ x : S.Carrier, (UQuotientRingSetoid R (uIdealInter R I J)).equiv (bwd.map.toFun (fwd.map.toFun x)) x) ∧
      (∀ p : S.Carrier × S.Carrier, (uProdSetoid (UQuotientRingSetoid R I) (UQuotientRingSetoid R J)).equiv (fwd.map.toFun (bwd.map.toFun p)) p) :=
  have h := (uComaximalIdeals_intersection_equals_product_and_crt_surjective R I J u v hu hv huv).1
  ⟨uCRTForwardHom R I J, uCRTBackwardHom R I J u v hu hv huv, ⟨(uCRTForwardHom R I J).map, (uCRTBackwardHom R I J u v hu hv huv).map, fun x => h x x, fun p => h p.1 p.2⟩, fun x => h x x, fun p => h p.1 p.2⟩
end AxiomaticCircuits

namespace AxiomaticCircuits
open FieldLean.Core

/-- Frobenius squaring endomorphism `z ↦ z²` on `UGF4 = 𝔽₂[ω]/(ω² + ω + 1)`. -/
def ugf4Frobenius (z : (UZModSetoid 2).Carrier × (UZModSetoid 2).Carrier) :
    (UZModSetoid 2).Carrier × (UZModSetoid 2).Carrier := UGF4.mul z z

section Ugf4AndUgf9FrobeniusSection
set_option maxRecDepth 65536

/-- On `UGF4`, Frobenius squaring equals Galois conjugation, is an involutive automorphism, and `ω³ ≈ 1`. -/
theorem ugf4_frobenius_square_conjugation_and_multiplicative_order_three
    (z w : (UZModSetoid 2).Carrier × (UZModSetoid 2).Carrier) :
    (SetoidProd (UZModSetoid 2) (UZModSetoid 2)).equiv (ugf4Frobenius z) (uGaloisQuadConj (UZModCommRing 2) ⟨1, 0⟩ z) ∧
    (SetoidProd (UZModSetoid 2) (UZModSetoid 2)).equiv (ugf4Frobenius (ugf4Frobenius z)) z ∧
    ((SetoidProd (UZModSetoid 2) (UZModSetoid 2)).equiv
       (ugf4Frobenius (UGF4.add z w)) (UGF4.add (ugf4Frobenius z) (ugf4Frobenius w)) ∧
     (SetoidProd (UZModSetoid 2) (UZModSetoid 2)).equiv
       (ugf4Frobenius (UGF4.mul z w)) (UGF4.mul (ugf4Frobenius z) (ugf4Frobenius w))) ∧
    (SetoidProd (UZModSetoid 2) (UZModSetoid 2)).equiv
      (UGF4.mul (UGF4.mul (⟨0, 0⟩, ⟨1, 0⟩) (⟨0, 0⟩, ⟨1, 0⟩)) (⟨0, 0⟩, ⟨1, 0⟩)) UGF4.one := by
  let S2 := UZModSetoid 2; let S4 := SetoidProd S2 S2
  have hp : 0 < 2 := Nat.zero_lt_succ 1
  have eq2 : ∀ {a b : S2.Carrier}, uGrothModVal 2 a = uGrothModVal 2 b → S2.equiv a b := fun {a b} h =>
    S2.trans (Eq.ndrec (motive := fun v => S2.equiv a ⟨v, 0⟩) (uGroth_equiv_modVal hp a).1 h)
      (S2.symm (uGroth_equiv_modVal hp b).1)
  have eqP : ∀ {u v : S2.Carrier × S2.Carrier}, uGrothModVal 2 u.1 = uGrothModVal 2 v.1 →
      uGrothModVal 2 u.2 = uGrothModVal 2 v.2 → S4.equiv u v := fun h1 h2 => ⟨eq2 h1, eq2 h2⟩
  have all2 : ∀ {P : Nat → Prop}, P 0 → P 1 → ∀ n, n < 2 → P n := fun h0 h1 n hn =>
    match n, hn with
    | 0, _ => h0
    | 1, _ => h1
    | _ + 2, h => nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))
  have hz1 := uGroth_equiv_modVal hp z.1; have hz2 := uGroth_equiv_modVal hp z.2
  let z0 : S2.Carrier × S2.Carrier := (⟨uGrothModVal 2 z.1, 0⟩, ⟨uGrothModVal 2 z.2, 0⟩)
  have hz : S4.equiv z z0 := ⟨hz1.1, hz2.1⟩
  have hfz := UGF4.mul_congr hz hz
  have hcz : S4.equiv (uGaloisQuadConj (UZModCommRing 2) ⟨1, 0⟩ z) (uGaloisQuadConj (UZModCommRing 2) ⟨1, 0⟩ z0) :=
    ⟨UGF2.add_congr hz.1 (UGF2.mul_congr (S2.refl ⟨1, 0⟩) hz.2), UGF2.neg_congr hz.2⟩
  have hU0 : ∀ vx, vx < 2 → ∀ vy, vy < 2 →
      S4.equiv (ugf4Frobenius (⟨vx, 0⟩, ⟨vy, 0⟩)) (uGaloisQuadConj (UZModCommRing 2) ⟨1, 0⟩ (⟨vx, 0⟩, ⟨vy, 0⟩)) ∧
      S4.equiv (ugf4Frobenius (ugf4Frobenius (⟨vx, 0⟩, ⟨vy, 0⟩))) (⟨vx, 0⟩, ⟨vy, 0⟩) := by
    apply all2 <;> apply all2 <;> exact ⟨eqP rfl rfl, eqP rfl rfl⟩
  have hChar2_0 : ∀ vx, vx < 2 → ∀ vy, vy < 2 →
      S4.equiv (UGF4.add (⟨vx, 0⟩, ⟨vy, 0⟩) (⟨vx, 0⟩, ⟨vy, 0⟩)) UGF4.zero := by
    apply all2 <;> apply all2 <;> exact eqP rfl rfl
  have hChar2 : ∀ u : S2.Carrier × S2.Carrier, S4.equiv (UGF4.add u u) UGF4.zero := fun u =>
    let hu1 := uGroth_equiv_modVal hp u.1
    let hu2 := uGroth_equiv_modVal hp u.2
    let hu : S4.equiv u (⟨uGrothModVal 2 u.1, 0⟩, ⟨uGrothModVal 2 u.2, 0⟩) := ⟨hu1.1, hu2.1⟩
    S4.trans (UGF4.add_congr hu hu) (hChar2_0 _ hu1.2 _ hu2.2)
  have hAddSq : S4.equiv (ugf4Frobenius (UGF4.add z w))
      (UGF4.add (UGF4.add (ugf4Frobenius z) (ugf4Frobenius w))
                (UGF4.add (UGF4.mul z w) (UGF4.mul z w))) :=
    uCommRingNorm_decide UGF4.toUSetoidCommRing (uListEnv UGF4.zero [z, w])
      (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      (rfl : uNormRing _ = uNormRing _)
  have hFrobAdd : S4.equiv (ugf4Frobenius (UGF4.add z w))
      (UGF4.add (ugf4Frobenius z) (ugf4Frobenius w)) :=
    S4.trans hAddSq
      (S4.trans (UGF4.add_congr (S4.refl _) (hChar2 (UGF4.mul z w)))
                (UGF4.add_zero (UGF4.add (ugf4Frobenius z) (ugf4Frobenius w))))
  have hFrobMul : S4.equiv (ugf4Frobenius (UGF4.mul z w))
      (UGF4.mul (ugf4Frobenius z) (ugf4Frobenius w)) :=
    uCommRingNorm_decide UGF4.toUSetoidCommRing (uListEnv UGF4.zero [z, w])
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (rfl : uNormRing _ = uNormRing _)
  have hU := hU0 _ hz1.2 _ hz2.2
  exact ⟨S4.trans hfz (S4.trans hU.1 (S4.symm hcz)),
    S4.trans (UGF4.mul_congr hfz hfz) (S4.trans hU.2 (S4.symm hz)),
    ⟨hFrobAdd, hFrobMul⟩,
    eqP rfl rfl⟩

/-- Frobenius cubing endomorphism `z ↦ z³` on `UGF9 = 𝔽₃[i]/(i² + 1)`. -/
def ugf9Frobenius (z : (UZModSetoid 3).Carrier × (UZModSetoid 3).Carrier) :
    (UZModSetoid 3).Carrier × (UZModSetoid 3).Carrier := UGF9.mul (UGF9.mul z z) z

/-- On `UGF9`, Frobenius cubing is `(a, b) ↦ (a, -b)`, is involutive, and `N(z) ≈ (a² + b², 0)` is anisotropic. -/
theorem ugf9_frobenius_cube_conjugation_and_anisotropic_norm_zero_iff
    (a b : (UZModSetoid 3).Carrier) :
    (SetoidProd (UZModSetoid 3) (UZModSetoid 3)).equiv (ugf9Frobenius (a, b)) (a, UGF3.neg b) ∧
    (SetoidProd (UZModSetoid 3) (UZModSetoid 3)).equiv (ugf9Frobenius (ugf9Frobenius (a, b))) (a, b) ∧
    (SetoidProd (UZModSetoid 3) (UZModSetoid 3)).equiv (UGF9.mul (a, b) (ugf9Frobenius (a, b)))
      (UGF3.add (UGF3.mul a a) (UGF3.mul b b), UGF3.zero) ∧
    ((SetoidProd (UZModSetoid 3) (UZModSetoid 3)).equiv
       (UGF9.mul (a, b) (ugf9Frobenius (a, b))) UGF9.zero ↔
     (SetoidProd (UZModSetoid 3) (UZModSetoid 3)).equiv (a, b) UGF9.zero) := by
  let S3 := UZModSetoid 3; let S9 := SetoidProd S3 S3
  have hp : 0 < 3 := Nat.zero_lt_succ 2
  have eq3 : ∀ {x y : S3.Carrier}, uGrothModVal 3 x = uGrothModVal 3 y → S3.equiv x y := fun {x y} h =>
    S3.trans (Eq.ndrec (motive := fun v => S3.equiv x ⟨v, 0⟩) (uGroth_equiv_modVal hp x).1 h)
      (S3.symm (uGroth_equiv_modVal hp y).1)
  have eqP : ∀ {u v : S3.Carrier × S3.Carrier}, uGrothModVal 3 u.1 = uGrothModVal 3 v.1 →
      uGrothModVal 3 u.2 = uGrothModVal 3 v.2 → S9.equiv u v := fun h1 h2 => ⟨eq3 h1, eq3 h2⟩
  have all3 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ n, n < 3 → P n := fun h0 h1 h2 n hn =>
    match n, hn with
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2
    | _ + 3, h => nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
  have fc : ∀ {u v : S3.Carrier × S3.Carrier}, S9.equiv u v → S9.equiv (ugf9Frobenius u) (ugf9Frobenius v) :=
    fun h => UGF9.mul_congr (UGF9.mul_congr h h) h
  have ha := uGroth_equiv_modVal hp a; have hb := uGroth_equiv_modVal hp b
  let a0 : S3.Carrier := ⟨uGrothModVal 3 a, 0⟩; let b0 : S3.Carrier := ⟨uGrothModVal 3 b, 0⟩
  have hz : S9.equiv (a, b) (a0, b0) := ⟨ha.1, hb.1⟩
  have h0 : ∀ va, va < 3 → ∀ vb, vb < 3 →
      S9.equiv (ugf9Frobenius (⟨va, 0⟩, ⟨vb, 0⟩)) (⟨va, 0⟩, UGF3.neg ⟨vb, 0⟩) ∧
      S9.equiv (UGF9.mul (⟨va, 0⟩, ⟨vb, 0⟩) (⟨va, 0⟩, UGF3.neg ⟨vb, 0⟩))
        (UGF3.add (UGF3.mul ⟨va, 0⟩ ⟨va, 0⟩) (UGF3.mul ⟨vb, 0⟩ ⟨vb, 0⟩), UGF3.zero) := by
    apply all3 <;> apply all3 <;> exact ⟨eqP rfl rfl, eqP rfl rfl⟩
  have hConj : ∀ x y : S3.Carrier, S9.equiv (ugf9Frobenius (x, y)) (x, UGF3.neg y) := fun x y =>
    let hx := uGroth_equiv_modVal hp x; let hy := uGroth_equiv_modVal hp y
    S9.trans (fc ⟨hx.1, hy.1⟩) (S9.trans (h0 _ hx.2 _ hy.2).1 (S9.symm ⟨hx.1, UGF3.neg_congr hy.1⟩))
  have hInvol : S9.equiv (ugf9Frobenius (ugf9Frobenius (a, b))) (a, b) :=
    S9.trans (fc (hConj a b))
      (S9.trans (hConj a (UGF3.neg b)) ⟨S3.refl a, uRing_neg_neg UGF3.toUSetoidRing b⟩)
  have bad : ∀ {u : S3.Carrier × S3.Carrier} {n : Nat}, n + 1 = 0 → S9.equiv u UGF9.zero := fun h => nomatch h
  have hAniso : ∀ va, va < 3 → ∀ vb, vb < 3 →
      uGrothModVal 3 (UGF3.add (UGF3.mul ⟨va, 0⟩ ⟨va, 0⟩) (UGF3.mul ⟨vb, 0⟩ ⟨vb, 0⟩)) =
        uGrothModVal 3 UGF9.zero.1 → S9.equiv (⟨va, 0⟩, ⟨vb, 0⟩) UGF9.zero := by
    apply all3
    · apply all3
      · exact fun _ => eqP rfl rfl
      · exact bad
      · exact bad
    · apply all3 <;> exact bad
    · apply all3 <;> exact bad
  have hN0 : S9.equiv (UGF9.mul (a, b) (ugf9Frobenius (a, b)))
      (UGF3.add (UGF3.mul a0 a0) (UGF3.mul b0 b0), UGF3.zero) :=
    S9.trans (UGF9.mul_congr (S9.refl (a, b)) (hConj a b))
      (S9.trans (UGF9.mul_congr hz ⟨ha.1, UGF3.neg_congr hb.1⟩) (h0 _ ha.2 _ hb.2).2)
  exact ⟨hConj a b, hInvol,
    S9.trans hN0 (S9.symm ⟨UGF3.add_congr (UGF3.mul_congr ha.1 ha.1) (UGF3.mul_congr hb.1 hb.1), S3.refl UGF3.zero⟩),
    ⟨fun hN => S9.trans hz (hAniso _ ha.2 _ hb.2 (uGrothModVal_congr hp (S9.trans (S9.symm hN0) hN).1)),
     fun hz0 => S9.trans (UGF9.mul_congr hz0 (fc hz0)) (UGF9.zero_mul (ugf9Frobenius UGF9.zero))⟩⟩

end Ugf4AndUgf9FrobeniusSection
end AxiomaticCircuits

namespace AxiomaticCircuits

open FieldLean.Core

/-- Pure 3-vector quaternion embedding `(0, x, y, z)` into `UQuat R` with zero scalar part. -/
def uPureQuat {S : SetoidCarrier} (R : USetoidCommRing S) (x y z : S.Carrier) : UQuat S.Carrier :=
  ⟨R.zero, x, y, z⟩
/-- 3-vector Euclidean inner product `x₁x₂ + y₁y₂ + z₁z₂` over any `USetoidCommRing R`. -/
def uVec3Dot {S : SetoidCarrier} (R : USetoidCommRing S)
    (x1 y1 z1 x2 y2 z2 : S.Carrier) : S.Carrier :=
  R.add (R.add (R.mul x1 x2) (R.mul y1 y2)) (R.mul z1 z2)
/-- 3D Euclidean squared norm `v₁² + v₂² + v₃²` of the vector part of `v : UQuat S.Carrier`. -/
def uQuatVecNormSq {S : SetoidCarrier} (R : USetoidCommRing S) (v : UQuat S.Carrier) : S.Carrier :=
  uVec3Dot R v.q1 v.q2 v.q3 v.q1 v.q2 v.q3
/-- Cayley–Hamilton sandwich rotor action `q · v · conj(q)` on `UQuat R`. -/
def uQuatSandwich {S : SetoidCarrier} (R : USetoidCommRing S)
    (q v : UQuat S.Carrier) : UQuat S.Carrier :=
  uQuatMul R (uQuatMul R q v) (uQuatConj R q)

private structure UQuatCliffordExpr where
  e0 : URingExpr
  e1 : URingExpr
  e2 : URingExpr
  e3 : URingExpr

private def uqcPureE (x y z : URingExpr) : UQuatCliffordExpr := ⟨.zero, x, y, z⟩
private def uqcAddE (a b : UQuatCliffordExpr) : UQuatCliffordExpr :=
  ⟨.add a.e0 b.e0, .add a.e1 b.e1, .add a.e2 b.e2, .add a.e3 b.e3⟩
private def uqcConjE (a : UQuatCliffordExpr) : UQuatCliffordExpr :=
  ⟨a.e0, .neg a.e1, .neg a.e2, .neg a.e3⟩
private def uqcMulE (a b : UQuatCliffordExpr) : UQuatCliffordExpr where
  e0 := .sub (.sub (.sub (.mul a.e0 b.e0) (.mul a.e1 b.e1)) (.mul a.e2 b.e2)) (.mul a.e3 b.e3)
  e1 := .sub (.add (.add (.mul a.e0 b.e1) (.mul a.e1 b.e0)) (.mul a.e2 b.e3)) (.mul a.e3 b.e2)
  e2 := .add (.add (.sub (.mul a.e0 b.e2) (.mul a.e1 b.e3)) (.mul a.e2 b.e0)) (.mul a.e3 b.e1)
  e3 := .add (.sub (.add (.mul a.e0 b.e3) (.mul a.e1 b.e2)) (.mul a.e2 b.e1)) (.mul a.e3 b.e0)
private def uqcDotE (x1 y1 z1 x2 y2 z2 : URingExpr) : URingExpr :=
  .add (.add (.mul x1 x2) (.mul y1 y2)) (.mul z1 z2)
private def uqcVecNormE (a : UQuatCliffordExpr) : URingExpr := uqcDotE a.e1 a.e2 a.e3 a.e1 a.e2 a.e3
private def uqcQuatNormE (a : UQuatCliffordExpr) : URingExpr :=
  .add (.add (.add (.mul a.e0 a.e0) (.mul a.e1 a.e1)) (.mul a.e2 a.e2)) (.mul a.e3 a.e3)

/-- **Pure Quaternion Clifford Anticommutator & Negative-Norm Square (`Cl(0,3)` inside `ℍ(R)`)**:
    Pure 3-vectors satisfy `u · v + v · u ≈ (-2 · ⟨u, v⟩, 0, 0, 0)` and `u² ≈ (-‖u‖², 0, 0, 0)`. -/
theorem uQuat_pure_clifford_anticommutator_and_square_neg_norm {S : SetoidCarrier}
    (R : USetoidCommRing S) (ux uy uz vx vy vz : S.Carrier) :
    (UQuatSetoid S).equiv
      (uQuatAdd R (uQuatMul R (uPureQuat R ux uy uz) (uPureQuat R vx vy vz))
                  (uQuatMul R (uPureQuat R vx vy vz) (uPureQuat R ux uy uz)))
      ⟨R.mul (R.neg (R.add R.one R.one)) (uVec3Dot R ux uy uz vx vy vz),
       R.zero, R.zero, R.zero⟩ ∧
    (UQuatSetoid S).equiv
      (uQuatMul R (uPureQuat R ux uy uz) (uPureQuat R ux uy uz))
      ⟨R.neg (uQuatVecNormSq R (uPureQuat R ux uy uz)), R.zero, R.zero, R.zero⟩ :=
  let ρ := uListEnv R.zero [ux, uy, uz, vx, vy, vz]
  let uE := uqcPureE (.var 0) (.var 1) (.var 2)
  let vE := uqcPureE (.var 3) (.var 4) (.var 5)
  let antiE := uqcAddE (uqcMulE uE vE) (uqcMulE vE uE)
  let sqE := uqcMulE uE uE
  let negTwoDotE : URingExpr :=
    .mul (.neg (.add .one .one)) (uqcDotE (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  have hAnticomm : (UQuatSetoid S).equiv
      (uQuatAdd R (uQuatMul R (uPureQuat R ux uy uz) (uPureQuat R vx vy vz))
                  (uQuatMul R (uPureQuat R vx vy vz) (uPureQuat R ux uy uz)))
      ⟨R.mul (R.neg (R.add R.one R.one)) (uVec3Dot R ux uy uz vx vy vz), R.zero, R.zero, R.zero⟩ :=
    ⟨uCommRingNorm_decide R ρ antiE.e0 negTwoDotE (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ antiE.e1 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ antiE.e2 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ antiE.e3 .zero (rfl : uNormRing _ = uNormRing _)⟩
  have hSquare : (UQuatSetoid S).equiv
      (uQuatMul R (uPureQuat R ux uy uz) (uPureQuat R ux uy uz))
      ⟨R.neg (uQuatVecNormSq R (uPureQuat R ux uy uz)), R.zero, R.zero, R.zero⟩ :=
    ⟨uCommRingNorm_decide R ρ sqE.e0 (.neg (uqcVecNormE uE)) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ sqE.e1 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ sqE.e2 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ sqE.e3 .zero (rfl : uNormRing _ = uNormRing _)⟩
  ⟨hAnticomm, hSquare⟩

/-- **Cayley–Hamilton Rotor Adjoint Action (`Spin(3) → SO(3)`) over any `USetoidCommRing R`**:
    For any `q` and pure `v` (`v.q0 ≈ 0`), `q · v · conj(q)` has `q0 ≈ 0`, scales 3D Euclidean
    squared norm by `(uQuatNormSq R q)²`, and preserves 3D squared norm when `uQuatNormSq R q ≈ 1`. -/
theorem uQuat_conjugation_adjoint_preserves_pure_euclidean_normSq {S : SetoidCarrier}
    (R : USetoidCommRing S) (q v : UQuat S.Carrier) (hv : S.equiv v.q0 R.zero) :
    S.equiv (uQuatSandwich R q v).q0 R.zero ∧
    S.equiv (uQuatVecNormSq R (uQuatSandwich R q v))
            (R.mul (uQuatVecNormSq R v) (R.mul (uQuatNormSq R q) (uQuatNormSq R q))) ∧
    (S.equiv (uQuatNormSq R q) R.one →
      S.equiv (uQuatVecNormSq R (uQuatSandwich R q v)) (uQuatVecNormSq R v)) :=
  let ρ := uListEnv R.zero [q.q0, q.q1, q.q2, q.q3, v.q0, v.q1, v.q2, v.q3]
  let qE : UQuatCliffordExpr := ⟨.var 0, .var 1, .var 2, .var 3⟩
  let vE : UQuatCliffordExpr := ⟨.var 4, .var 5, .var 6, .var 7⟩
  let rotE := uqcMulE (uqcMulE qE vE) (uqcConjE qE)
  have hScalarId : S.equiv (uQuatSandwich R q v).q0 (R.mul v.q0 (uQuatNormSq R q)) :=
    uCommRingNorm_decide R ρ rotE.e0 (.mul (.var 4) (uqcQuatNormE qE)) (rfl : uNormRing _ = uNormRing _)
  have hPure : S.equiv (uQuatSandwich R q v).q0 R.zero :=
    S.trans hScalarId (S.trans (R.mul_congr hv (S.refl (uQuatNormSq R q))) (R.zero_mul (uQuatNormSq R q)))
  have hPureNorm : ∀ u : UQuat S.Carrier, S.equiv u.q0 R.zero →
      S.equiv (uQuatVecNormSq R u) (uQuatNormSq R u) := fun u hu0 =>
    let ρ4 := uListEnv R.zero [u.q1, u.q2, u.q3]
    have hZ : S.equiv (uQuatVecNormSq R u) (uQuatNormSq R ⟨R.zero, u.q1, u.q2, u.q3⟩) :=
      uCommRingNorm_decide R ρ4
        (uqcDotE (.var 0) (.var 1) (.var 2) (.var 0) (.var 1) (.var 2))
        (uqcQuatNormE ⟨.zero, .var 0, .var 1, .var 2⟩)
        (rfl : uNormRing _ = uNormRing _)
    have hC : S.equiv (uQuatNormSq R ⟨R.zero, u.q1, u.q2, u.q3⟩) (uQuatNormSq R u) :=
      R.add_congr (R.add_congr (R.add_congr (R.mul_congr (S.symm hu0) (S.symm hu0))
        (S.refl _)) (S.refl _)) (S.refl _)
    S.trans hZ hC
  have hConjNorm : S.equiv (uQuatNormSq R (uQuatConj R q)) (uQuatNormSq R q) :=
    uCommRingNorm_decide R (uListEnv R.zero [q.q0, q.q1, q.q2, q.q3])
      (uqcQuatNormE (uqcConjE ⟨.var 0, .var 1, .var 2, .var 3⟩))
      (uqcQuatNormE ⟨.var 0, .var 1, .var 2, .var 3⟩)
      (rfl : uNormRing _ = uNormRing _)
  let nq := uQuatNormSq R q
  let nv := uQuatVecNormSq R v
  have hEuler1 := (uQuat_mul_conj_and_euler_four_square R (uQuatMul R q v) (uQuatConj R q)).2
  have hEuler2 := (uQuat_mul_conj_and_euler_four_square R q v).2
  have hMid : S.equiv (uQuatNormSq R (uQuatSandwich R q v)) (R.mul (R.mul nq nv) nq) :=
    S.trans hEuler1
      (R.mul_congr
        (S.trans hEuler2 (R.mul_congr (S.refl nq) (S.symm (hPureNorm v hv))))
        hConjNorm)
  have hRearr : S.equiv (R.mul (R.mul nq nv) nq) (R.mul nv (R.mul nq nq)) :=
    uCommRingNorm_decide R (uListEnv R.zero [nq, nv])
      (.mul (.mul (.var 0) (.var 1)) (.var 0))
      (.mul (.var 1) (.mul (.var 0) (.var 0)))
      (rfl : uNormRing _ = uNormRing _)
  have hScale : S.equiv (uQuatVecNormSq R (uQuatSandwich R q v))
      (R.mul (uQuatVecNormSq R v) (R.mul (uQuatNormSq R q) (uQuatNormSq R q))) :=
    S.trans (hPureNorm (uQuatSandwich R q v) hPure) (S.trans hMid hRearr)
  have hUnit : S.equiv (uQuatNormSq R q) R.one →
      S.equiv (uQuatVecNormSq R (uQuatSandwich R q v)) (uQuatVecNormSq R v) := fun hqOne =>
    have hSqOne : S.equiv (R.mul (uQuatNormSq R q) (uQuatNormSq R q)) R.one :=
      S.trans (R.mul_congr hqOne hqOne) (R.mul_one R.one)
    S.trans hScale (S.trans (R.mul_congr (S.refl (uQuatVecNormSq R v)) hSqOne) (R.mul_one (uQuatVecNormSq R v)))
  ⟨hPure, hScale, hUnit⟩

end AxiomaticCircuits

namespace AxiomaticCircuits
open FieldLean.Core
structure UTropMat2 {S : SetoidCarrier.{u}} (_ : UTropValueMonoid S) : Type u where
  a00 : UTrop S.Carrier
  a01 : UTrop S.Carrier
  a10 : UTrop S.Carrier
  a11 : UTrop S.Carrier
def uTropMat2Equiv {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) (A B : UTropMat2 M) : Prop :=
  (UTropSetoid S).equiv A.a00 B.a00 ∧ (UTropSetoid S).equiv A.a01 B.a01 ∧
  (UTropSetoid S).equiv A.a10 B.a10 ∧ (UTropSetoid S).equiv A.a11 B.a11
def uTropMat2Add {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) (A B : UTropMat2 M) : UTropMat2 M :=
  ⟨uTropAdd M A.a00 B.a00, uTropAdd M A.a01 B.a01, uTropAdd M A.a10 B.a10, uTropAdd M A.a11 B.a11⟩
def uTropMat2Mul {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) (A B : UTropMat2 M) : UTropMat2 M :=
  ⟨uTropAdd M (uTropMul M A.a00 B.a00) (uTropMul M A.a01 B.a10), uTropAdd M (uTropMul M A.a00 B.a01) (uTropMul M A.a01 B.a11),
   uTropAdd M (uTropMul M A.a10 B.a00) (uTropMul M A.a11 B.a10), uTropAdd M (uTropMul M A.a10 B.a01) (uTropMul M A.a11 B.a11)⟩
def uTropMat2Id {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) : UTropMat2 M :=
  ⟨.fin M.zero, .inf, .inf, .fin M.zero⟩

theorem uTrop2x2MatMul_associative_idempotent_and_distributive {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) :
    (∀ A B C : UTropMat2 M, uTropMat2Equiv M (uTropMat2Mul M (uTropMat2Mul M A B) C) (uTropMat2Mul M A (uTropMat2Mul M B C))) ∧
    (∀ A : UTropMat2 M, uTropMat2Equiv M (uTropMat2Mul M (uTropMat2Id M) A) A ∧ uTropMat2Equiv M (uTropMat2Mul M A (uTropMat2Id M)) A) ∧
    (∀ A : UTropMat2 M, uTropMat2Equiv M (uTropMat2Add M A A) A) ∧
    (∀ A B C : UTropMat2 M, uTropMat2Equiv M (uTropMat2Mul M A (uTropMat2Add M B C)) (uTropMat2Add M (uTropMat2Mul M A B) (uTropMat2Mul M A C)) ∧
      uTropMat2Equiv M (uTropMat2Mul M (uTropMat2Add M A B) C) (uTropMat2Add M (uTropMat2Mul M A C) (uTropMat2Mul M B C))) := by
  let T := UTropSetoid S; let R := UTropicalIdempSemiring M; let a := R.add; let m := R.mul
  have hFour : ∀ p q r s : UTrop S.Carrier, T.equiv (a (a p q) (a r s)) (a (a p r) (a q s)) := fun p q r s =>
    T.trans (R.add_assoc p q (a r s)) (T.trans (R.add_congr (T.refl p) (T.trans (T.symm (R.add_assoc q r s))
      (T.trans (R.add_congr (R.add_comm q r) (T.refl s)) (R.add_assoc r q s)))) (T.symm (R.add_assoc p r (a q s))))
  have hAssoc : ∀ a0 a1 b00 b01 b10 b11 c0 c1 : UTrop S.Carrier,
      T.equiv (a (m (a (m a0 b00) (m a1 b10)) c0) (m (a (m a0 b01) (m a1 b11)) c1))
              (a (m a0 (a (m b00 c0) (m b01 c1))) (m a1 (a (m b10 c0) (m b11 c1)))) := fun a0 a1 b00 b01 b10 b11 c0 c1 =>
    T.trans (R.add_congr (R.right_distrib (m a0 b00) (m a1 b10) c0) (R.right_distrib (m a0 b01) (m a1 b11) c1))
      (T.trans (R.add_congr (R.add_congr (R.mul_assoc a0 b00 c0) (R.mul_assoc a1 b10 c0)) (R.add_congr (R.mul_assoc a0 b01 c1) (R.mul_assoc a1 b11 c1)))
        (T.trans (hFour (m a0 (m b00 c0)) (m a1 (m b10 c0)) (m a0 (m b01 c1)) (m a1 (m b11 c1)))
          (R.add_congr (T.symm (R.left_distrib a0 (m b00 c0) (m b01 c1))) (T.symm (R.left_distrib a1 (m b10 c0) (m b11 c1))))))
  have hLTop : ∀ x y : UTrop S.Carrier, T.equiv (uTropAdd M (uTropMul M (.fin M.zero) x) (uTropMul M .inf y)) x :=
    fun x _ => match x with | .inf => trivial | .fin c => M.zero_add c
  have hRTop : ∀ x y : UTrop S.Carrier, T.equiv (uTropAdd M (uTropMul M x (.fin M.zero)) (uTropMul M y .inf)) x :=
    fun x y => match x, y with | .inf, .inf => trivial | .inf, .fin _ => trivial | .fin c, .inf => M.add_zero c | .fin c, .fin _ => M.add_zero c
  have hRBot : ∀ x y : UTrop S.Carrier, T.equiv (uTropAdd M (uTropMul M x .inf) (uTropMul M y (.fin M.zero))) y :=
    fun x y => match x with | .inf => R.mul_one y | .fin _ => R.mul_one y
  have hLD : ∀ a0 a1 b0 b1 c0 c1 : UTrop S.Carrier, T.equiv (a (m a0 (a b0 c0)) (m a1 (a b1 c1))) (a (a (m a0 b0) (m a1 b1)) (a (m a0 c0) (m a1 c1))) :=
    fun a0 a1 b0 b1 c0 c1 => T.trans (R.add_congr (R.left_distrib a0 b0 c0) (R.left_distrib a1 b1 c1)) (hFour (m a0 b0) (m a0 c0) (m a1 b1) (m a1 c1))
  have hRD : ∀ a0 a1 b0 b1 c0 c1 : UTrop S.Carrier, T.equiv (a (m (a a0 b0) c0) (m (a a1 b1) c1)) (a (a (m a0 c0) (m a1 c1)) (a (m b0 c0) (m b1 c1))) :=
    fun a0 a1 b0 b1 c0 c1 => T.trans (R.add_congr (R.right_distrib a0 b0 c0) (R.right_distrib a1 b1 c1)) (hFour (m a0 c0) (m b0 c0) (m a1 c1) (m b1 c1))
  exact ⟨fun A B C => ⟨hAssoc A.a00 A.a01 B.a00 B.a01 B.a10 B.a11 C.a00 C.a10, hAssoc A.a00 A.a01 B.a00 B.a01 B.a10 B.a11 C.a01 C.a11,
      hAssoc A.a10 A.a11 B.a00 B.a01 B.a10 B.a11 C.a00 C.a10, hAssoc A.a10 A.a11 B.a00 B.a01 B.a10 B.a11 C.a01 C.a11⟩,
    fun A => ⟨⟨hLTop A.a00 A.a10, hLTop A.a01 A.a11, R.one_mul A.a10, R.one_mul A.a11⟩, ⟨hRTop A.a00 A.a01, hRBot A.a00 A.a01, hRTop A.a10 A.a11, hRBot A.a10 A.a11⟩⟩,
    fun A => ⟨R.add_idem A.a00, R.add_idem A.a01, R.add_idem A.a10, R.add_idem A.a11⟩,
    fun A B C => ⟨⟨hLD A.a00 A.a01 B.a00 B.a10 C.a00 C.a10, hLD A.a00 A.a01 B.a01 B.a11 C.a01 C.a11, hLD A.a10 A.a11 B.a00 B.a10 C.a00 C.a10, hLD A.a10 A.a11 B.a01 B.a11 C.a01 C.a11⟩,
      ⟨hRD A.a00 A.a01 B.a00 B.a01 C.a00 C.a10, hRD A.a00 A.a01 B.a00 B.a01 C.a01 C.a11, hRD A.a10 A.a11 B.a10 B.a11 C.a00 C.a10, hRD A.a10 A.a11 B.a10 B.a11 C.a01 C.a11⟩⟩⟩
def uNatLe : Nat → Nat → Prop
  | 0, _ => True
  | _ + 1, 0 => False
  | a + 1, b + 1 => uNatLe a b
def uNatLt (a b : Nat) : Prop := uNatLe (a + 1) b
def uTropNatLe (x y : UTrop Nat) : Prop :=
  match x, y with | _, .inf => True | .inf, .fin _ => False | .fin a, .fin b => uNatLe a b
def uTropMinRange : Nat → (Nat → UTrop Nat) → UTrop Nat
  | 0, _ => .inf
  | n + 1, f => uTropAdd FieldLean.Core.uNatTropValueMonoid (f 0) (uTropMinRange n (fun u => f (u + 1)))
def uTropBellmanStep (N : Nat) (w : Nat → Nat → UTrop Nat) (d : Nat → UTrop Nat) (v : Nat) : UTrop Nat :=
  uTropAdd FieldLean.Core.uNatTropValueMonoid (d v) (uTropMinRange N (fun u => uTropMul FieldLean.Core.uNatTropValueMonoid (d u) (w u v)))

theorem uTropNat_bellman_step_monotone_and_fixed_point_triangle_closure (N : Nat) (w : Nat → Nat → UTrop Nat) :
    (∀ (d : Nat → UTrop Nat) (v : Nat), uNatLt v N → uTropNatLe (uTropBellmanStep N w d v) (d v)) ∧
    (∀ d1 d2 : Nat → UTrop Nat, (∀ u : Nat, uNatLt u N → uTropNatLe (d1 u) (d2 u)) →
      ∀ v : Nat, uNatLt v N → uTropNatLe (uTropBellmanStep N w d1 v) (uTropBellmanStep N w d2 v)) ∧
    (∀ d : Nat → UTrop Nat, (∀ v : Nat, uNatLt v N → uTropBellmanStep N w d v = d v) ↔
      (∀ u v : Nat, uNatLt u N → uNatLt v N → uTropNatLe (d v) (uTropMul FieldLean.Core.uNatTropValueMonoid (d u) (w u v)))) := by
  let add := uTropAdd FieldLean.Core.uNatTropValueMonoid
  let mul := uTropMul FieldLean.Core.uNatTropValueMonoid
  let RN := UTropNatIdempSemiring; let stepF := fun (d : Nat → UTrop Nat) (v u : Nat) => mul (d u) (w u v)
  have hNatLe : ∀ a b : Nat, uNatLe a b ↔ FieldLean.Core.uNatMin a b = a := by
    intro a; induction a with
    | zero => intro _; exact ⟨fun _ => rfl, fun _ => trivial⟩
    | succ a ih => intro b; cases b with
      | zero => exact ⟨(fun h => nomatch h), fun h => nomatch h⟩
      | succ b => exact ⟨fun h => congrArg Nat.succ ((ih b).mp h), fun h => (ih b).mpr (congrArg Nat.pred h)⟩
  have hTropLe : ∀ x y : UTrop Nat, uTropNatLe x y ↔ add x y = x := fun x y => match x, y with
    | .inf, .inf => ⟨fun _ => rfl, fun _ => trivial⟩
    | .fin _, .inf => ⟨fun _ => rfl, fun _ => trivial⟩
    | .inf, .fin _ => ⟨(fun h => nomatch h), fun h => nomatch h⟩
    | .fin a, .fin b =>
      ⟨fun h => congrArg UTrop.fin ((hNatLe a b).mp h),
       fun h => (hNatLe a b).mpr
         (congrArg (fun z => match z with | .inf => 0 | .fin n => n) h)⟩
  have hEq : ∀ {x y : UTrop Nat}, (UTropSetoid (DiscreteSetoid Nat)).equiv x y → x = y := fun {x y} =>
    match x, y with | .inf, .inf => fun _ => rfl | .fin _, .fin _ => congrArg UTrop.fin | .inf, .fin _ => fun h => nomatch h | .fin _, .inf => fun h => nomatch h
  let hA := fun (x y z : UTrop Nat) => hEq (RN.add_assoc x y z); let hC := fun (x y : UTrop Nat) => hEq (RN.add_comm x y); let hI := fun (x : UTrop Nat) => hEq (RN.add_idem x)
  have hAddLeL : ∀ x y : UTrop Nat, uTropNatLe (add x y) x := fun x y => (hTropLe (add x y) x).mpr
    (Eq.trans (congrArg (fun t => add t x) (hC x y)) (Eq.trans (hA y x x) (Eq.trans (congrArg (add y) (hI x)) (hC y x))))
  have hAddLeR : ∀ x y : UTrop Nat, uTropNatLe (add x y) y := fun x y => (hTropLe (add x y) y).mpr (Eq.trans (hA x y y) (congrArg (add x) (hI y)))
  have hLeTrans : ∀ {x y z : UTrop Nat}, uTropNatLe x y → uTropNatLe y z → uTropNatLe x z := fun {x y z} hxy hyz =>
    (hTropLe x z).mpr (Eq.trans (congrArg (fun t => add t z) (Eq.symm ((hTropLe x y).mp hxy))) (Eq.trans (hA x y z) (Eq.trans (congrArg (add x) ((hTropLe y z).mp hyz)) ((hTropLe x y).mp hxy))))
  have hLeAdd : ∀ {z x y : UTrop Nat}, uTropNatLe z x → uTropNatLe z y → uTropNatLe z (add x y) := fun {z x y} hzx hzy =>
    (hTropLe z (add x y)).mpr (Eq.trans (Eq.symm (hA z x y)) (Eq.trans (congrArg (fun t => add t y) ((hTropLe z x).mp hzx)) ((hTropLe z y).mp hzy)))
  have hMulMonoL : ∀ {x1 x2 : UTrop Nat} (c : UTrop Nat), uTropNatLe x1 x2 → uTropNatLe (mul x1 c) (mul x2 c) := fun {x1 x2} c hx =>
    (hTropLe (mul x1 c) (mul x2 c)).mpr (Eq.trans (Eq.symm (hEq (RN.right_distrib x1 x2 c))) (congrArg (fun t => mul t c) ((hTropLe x1 x2).mp hx)))
  have hMinLe : ∀ (m : Nat) (f : Nat → UTrop Nat) (u : Nat), uNatLt u m → uTropNatLe (uTropMinRange m f) (f u) := by
    intro m; induction m with
    | zero => intro _ _ hu; exact nomatch hu
    | succ n ih => intro f u; cases u with
      | zero => intro _; exact hAddLeL (f 0) (uTropMinRange n (fun k => f (k + 1)))
      | succ k => intro hk; exact hLeTrans (hAddLeR (f 0) (uTropMinRange n (fun i => f (i + 1)))) (ih (fun i => f (i + 1)) k hk)
  have hLeMin : ∀ (m : Nat) (z : UTrop Nat) (f : Nat → UTrop Nat), (∀ u : Nat, uNatLt u m → uTropNatLe z (f u)) → uTropNatLe z (uTropMinRange m f) := by
    intro m; induction m with
    | zero => intro z _ _; cases z with | inf => exact trivial | fin _ => exact trivial
    | succ n ih => intro z f h; exact hLeAdd (h 0 trivial) (ih z (fun u => f (u + 1)) (fun k hk => h (k + 1) hk))
  exact ⟨fun d v _ => hAddLeL (d v) (uTropMinRange N (stepF d v)),
    fun d1 d2 hd v hv => hLeAdd (hLeTrans (hAddLeL (d1 v) (uTropMinRange N (stepF d1 v))) (hd v hv))
      (hLeTrans (hAddLeR (d1 v) (uTropMinRange N (stepF d1 v))) (hLeMin N (uTropMinRange N (stepF d1 v)) (stepF d2 v)
        (fun u hu => hLeTrans (hMinLe N (stepF d1 v) u hu) (hMulMonoL (w u v) (hd u hu))))),
    fun d => ⟨fun hFix u v hu hv => hLeTrans ((hTropLe (d v) (uTropMinRange N (stepF d v))).mpr (hFix v hv)) (hMinLe N (stepF d v) u hu),
      fun hTri v hv => (hTropLe (d v) (uTropMinRange N (stepF d v))).mp (hLeMin N (d v) (stepF d v) (fun u hu => hTri u v hu hv))⟩⟩
end AxiomaticCircuits

namespace AxiomaticCircuits

open FieldLean.Core

/-- Level-`k` `p`-adic congruence `x.approx k ≡ y.approx k (mod p^k)` on `ℤ_p` (`UPadicIntSetoid p`). -/
def uPadicModEq (p k : Nat) (x y : UPadicIntSeq p) : Prop :=
  (UZModSetoid (p ^ k)).equiv (x.approx k) (y.approx k)

/-- **p-Adic Ultrametric Congruence Filtration Laws**: `uPadicModEq p k` forms a descending chain of
    ring congruences on `ℤ_p` obeying strong ultrametricity `|x - z|_p ≤ max(|x - y|_p, |y - z|_p)`. -/
theorem uPadicInt_ultrametric_congruence_filtration_laws (p : Nat) :
    ((∀ (k : Nat) x, uPadicModEq p k x x) ∧
     (∀ (k : Nat) x y, uPadicModEq p k x y → uPadicModEq p k y x) ∧
     (∀ (k : Nat) x1 x2 y1 y2, (UPadicIntSetoid p).equiv x1 x2 → (UPadicIntSetoid p).equiv y1 y2 →
       uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2)) ∧
    (∀ (k1 k2 : Nat) x y, k1 ≤ k2 → uPadicModEq p k2 x y → uPadicModEq p k1 x y) ∧
    ((∀ (k : Nat) x y z, uPadicModEq p k x y → uPadicModEq p k y z → uPadicModEq p k x z) ∧
     (∀ (k k1 k2 : Nat) x y z, k ≤ k1 → k ≤ k2 →
       uPadicModEq p k1 x y → uPadicModEq p k2 y z → uPadicModEq p k x z)) ∧
    ((∀ (k : Nat) x1 y1 x2 y2, uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2 →
       uPadicModEq p k ((UPadicIntCommRing p).add x1 x2) ((UPadicIntCommRing p).add y1 y2)) ∧
     (∀ (k : Nat) x1 y1 x2 y2, uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2 →
       uPadicModEq p k ((UPadicIntCommRing p).sub x1 x2) ((UPadicIntCommRing p).sub y1 y2)) ∧
     (∀ (k : Nat) x1 y1 x2 y2, uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2 →
       uPadicModEq p k ((UPadicIntCommRing p).mul x1 x2) ((UPadicIntCommRing p).mul y1 y2)) ∧
     (∀ (k : Nat) x y, uPadicModEq p k x y →
       uPadicModEq p k ((UPadicIntCommRing p).neg x) ((UPadicIntCommRing p).neg y))) := by
  let S := UPadicIntSetoid p; let R := UPadicIntCommRing p
  let ZS := UGrothIntSetoid; let Z := UGrothIntRing
  have hcoarsen : ∀ (k : Nat) {a b : UGrothPair Nat},
      (UZModSetoid (p ^ (k + 1))).equiv a b → (UZModSetoid (p ^ k)).equiv a b := by
    intro k a b h; let ⟨q, hq⟩ := h
    have hpow : ZS.equiv (Z.mul ⟨p ^ k, 0⟩ ⟨p, 0⟩) ⟨p ^ (k + 1), 0⟩ := by
      change ((p ^ k) * p + 0 * 0) + 0 = p ^ (k + 1) + ((p ^ k) * 0 + 0 * p)
      rw [uNat_zero_mul p]; rfl
    exact ⟨Z.mul ⟨p, 0⟩ q, ZS.trans hq
      (ZS.trans (Z.mul_congr (ZS.symm hpow) (ZS.refl q)) (Z.mul_assoc ⟨p ^ k, 0⟩ ⟨p, 0⟩ q))⟩
  have hrefl : ∀ (k : Nat) x, uPadicModEq p k x x := fun k x => (UZModSetoid (p ^ k)).refl (x.approx k)
  have hsymm : ∀ (k : Nat) x y, uPadicModEq p k x y → uPadicModEq p k y x :=
    fun k _ _ h => (UZModSetoid (p ^ k)).symm h
  have htrans : ∀ (k : Nat) x y z, uPadicModEq p k x y → uPadicModEq p k y z → uPadicModEq p k x z :=
    fun k _ _ _ h1 h2 => (UZModSetoid (p ^ k)).trans h1 h2
  have hsetoid : ∀ (k : Nat) x1 x2 y1 y2, S.equiv x1 x2 → S.equiv y1 y2 →
      uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2 := fun k _ _ _ _ hx hy hxy =>
    let Sk := UZModSetoid (p ^ k)
    Sk.trans (Sk.symm (hcoarsen k (hx k))) (Sk.trans hxy (hcoarsen k (hy k)))
  have hstep : ∀ (k : Nat) x y, uPadicModEq p (k + 1) x y → uPadicModEq p k x y := fun k x y h =>
    let Sk1 := UZModSetoid (p ^ (k + 1))
    hcoarsen k (Sk1.trans (Sk1.symm (x.coherent k)) (Sk1.trans h (y.coherent k)))
  have hdesc : ∀ (k1 k2 : Nat) x y, k1 ≤ k2 → uPadicModEq p k2 x y → uPadicModEq p k1 x y := by
    intro k1 k2 x y hle; change Nat.le k1 k2 at hle
    induction hle with
    | refl => exact fun h => h
    | step _ ih => exact fun h => ih (hstep _ x y h)
  have hstrong : ∀ (k k1 k2 : Nat) x y z, k ≤ k1 → k ≤ k2 →
      uPadicModEq p k1 x y → uPadicModEq p k2 y z → uPadicModEq p k x z :=
    fun k k1 k2 x y z hk1 hk2 h1 h2 => htrans k x y z (hdesc k k1 x y hk1 h1) (hdesc k k2 y z hk2 h2)
  have hadd : ∀ (k : Nat) x1 y1 x2 y2, uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2 →
      uPadicModEq p k (R.add x1 x2) (R.add y1 y2) :=
    fun k _ _ _ _ h1 h2 => (UZModCommRing (p ^ k)).add_congr h1 h2
  have hmul : ∀ (k : Nat) x1 y1 x2 y2, uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2 →
      uPadicModEq p k (R.mul x1 x2) (R.mul y1 y2) :=
    fun k _ _ _ _ h1 h2 => (UZModCommRing (p ^ k)).mul_congr h1 h2
  have hneg : ∀ (k : Nat) x y, uPadicModEq p k x y → uPadicModEq p k (R.neg x) (R.neg y) := by
    intro k x y hxy; let Sk := UZModSetoid (p ^ k); let Rk := UZModCommRing (p ^ k)
    have hcancel (z : UPadicIntSeq p) : Sk.equiv (Rk.add (z.approx k) ((R.neg z).approx k)) Rk.zero :=
      hcoarsen k ((S.trans (S.symm (R.sub_def z z))
        (uCommRingNorm_decide R (uListEnv R.zero [z])
          (.sub (.var 0) (.var 0)) .zero (rfl : uNormRing _ = uNormRing _))) k)
    let xk := x.approx k; let nxk := (R.neg x).approx k
    let yk := y.approx k; let nyk := (R.neg y).approx k
    have hA : Sk.equiv nxk (Rk.add nxk (Rk.add yk nyk)) :=
      Sk.trans (Sk.symm (Rk.add_zero nxk)) (Rk.add_congr (Sk.refl nxk) (Sk.symm (hcancel y)))
    have hB : Sk.equiv (Rk.add nxk (Rk.add yk nyk)) (Rk.add nyk (Rk.add yk nxk)) :=
      uCommRingNorm_decide Rk (uListEnv Rk.zero [nxk, yk, nyk]) (.add (.var 0) (.add (.var 1) (.var 2)))
        (.add (.var 2) (.add (.var 1) (.var 0))) (rfl : uNormRing _ = uNormRing _)
    have hC : Sk.equiv (Rk.add nyk (Rk.add yk nxk)) nyk :=
      Sk.trans (Rk.add_congr (Sk.refl nyk)
        (Sk.trans (Rk.add_congr (Sk.symm hxy) (Sk.refl nxk)) (hcancel x))) (Rk.add_zero nyk)
    exact Sk.trans hA (Sk.trans hB hC)
  have hsub : ∀ (k : Nat) x1 y1 x2 y2, uPadicModEq p k x1 y1 → uPadicModEq p k x2 y2 →
      uPadicModEq p k (R.sub x1 x2) (R.sub y1 y2) := fun k x1 y1 x2 y2 h1 h2 =>
    hsetoid k (R.add x1 (R.neg x2)) (R.sub x1 x2) (R.add y1 (R.neg y2)) (R.sub y1 y2)
      (S.symm (R.sub_def x1 x2)) (S.symm (R.sub_def y1 y2))
      (hadd k x1 y1 (R.neg x2) (R.neg y2) h1 (hneg k x2 y2 h2))
  exact ⟨⟨hrefl, hsymm, hsetoid⟩, hdesc, ⟨htrans, hstrong⟩, ⟨hadd, hsub, hmul, hneg⟩⟩

/-- **p-Adic Isosceles Strict Valuation Principle**: If `x ≡ 0 (mod p^(k+1))` while `y ≡ 0 (mod p^k)`
    and `¬ (y ≡ 0 (mod p^(k+1)))`, then `x + y ≡ 0 (mod p^k)` and `¬ (x + y ≡ 0 (mod p^(k+1)))`. -/
theorem uPadicInt_isosceles_strict_valuation_principle (p k : Nat) (x y : UPadicIntSeq p)
    (hx_k1 : uPadicModEq p (k + 1) x (UPadicIntCommRing p).zero)
    (hy_k : uPadicModEq p k y (UPadicIntCommRing p).zero)
    (hy_not_k1 : ¬ uPadicModEq p (k + 1) y (UPadicIntCommRing p).zero) :
    uPadicModEq p k ((UPadicIntCommRing p).add x y) (UPadicIntCommRing p).zero ∧
    ¬ uPadicModEq p (k + 1) ((UPadicIntCommRing p).add x y) (UPadicIntCommRing p).zero := by
  let S := UPadicIntSetoid p; let R := UPadicIntCommRing p
  let ⟨⟨_, _, hsetoid⟩, hdesc, _, ⟨hadd, hsub, _, _⟩⟩ := uPadicInt_ultrametric_congruence_filtration_laws p
  have hx_k : uPadicModEq p k x R.zero := hdesc k (k + 1) x R.zero (Nat.le.step Nat.le.refl) hx_k1
  have hxy_k : uPadicModEq p k (R.add x y) R.zero :=
    hsetoid k (R.add x y) (R.add x y) (R.add R.zero R.zero) R.zero
      (S.refl (R.add x y)) (R.add_zero R.zero) (hadd k x R.zero y R.zero hx_k hy_k)
  have hxy_not_k1 : ¬ uPadicModEq p (k + 1) (R.add x y) R.zero := fun hxy_k1 =>
    have hdiff := hsub (k + 1) (R.add x y) R.zero x R.zero hxy_k1 hx_k1
    have hL : S.equiv (R.sub (R.add x y) x) y := uCommRingNorm_decide R (uListEnv R.zero [x, y])
      (.sub (.add (.var 0) (.var 1)) (.var 0)) (.var 1) (rfl : uNormRing _ = uNormRing _)
    have hR : S.equiv (R.sub R.zero R.zero) R.zero := uCommRingNorm_decide R (uListEnv R.zero [])
      (.sub .zero .zero) .zero (rfl : uNormRing _ = uNormRing _)
    hy_not_k1 (hsetoid (k + 1) (R.sub (R.add x y) x) y (R.sub R.zero R.zero) R.zero hL hR hdiff)
  exact ⟨hxy_k, hxy_not_k1⟩
end AxiomaticCircuits

namespace AxiomaticCircuits
open FieldLean.Core

/-- Universal Setoid matrix trace `Tr(A) = ∑_{i=0}^{n-1} A_{i,i}` over any `USetoidCommRing R`. -/
def uMatTrace {S : SetoidCarrier} (R : USetoidCommRing S) (n : Nat) (A : Fin n → Fin n → S.Carrier) : S.Carrier :=
  ufinSum R.toUSetoidCommMonoid n (fun i => A i i)

/-- **Universal Setoid Matrix Trace Linearity, Identity, Transpose & Cyclic Product Invariance**:
    Congruence, additivity, `Tr(I_n) ≈ n`, `Tr(Aᵀ) ≈ Tr(A)`, and `Tr(A B) ≈ Tr(B A)` via `ufinSum_swap`. -/
theorem uMatTrace_linear_transpose_and_cyclic_product_invariance {S : SetoidCarrier} (R : USetoidCommRing S) :
    let SR := R.toUSetoidSemiring
    (∀ (n : Nat) (A₁ A₂ : Fin n → Fin n → S.Carrier),
      ((UMatSetoid n n S).equiv A₁ A₂ → S.equiv (uMatTrace R n A₁) (uMatTrace R n A₂)) ∧
      S.equiv (uMatTrace R n (uMatAdd SR A₁ A₂)) (R.add (uMatTrace R n A₁) (uMatTrace R n A₂))) ∧
    (∀ n : Nat, S.equiv (uMatTrace R n (uMatId SR n)) (unatCast SR n)) ∧
    (∀ (n : Nat) (A : Fin n → Fin n → S.Carrier), S.equiv (uMatTrace R n (uMatTranspose A)) (uMatTrace R n A)) ∧
    (∀ (m n : Nat) (A : Fin m → Fin n → S.Carrier) (B : Fin n → Fin m → S.Carrier),
      S.equiv (uMatTrace R m (uMatMul SR A B)) (uMatTrace R n (uMatMul SR B A))) :=
  let SR := R.toUSetoidSemiring
  let M := R.toUSetoidCommMonoid
  have hId : ∀ n : Nat, S.equiv (uMatTrace R n (uMatId SR n)) (unatCast SR n) :=
    fun n => Nat.rec (motive := fun k => S.equiv (uMatTrace R k (uMatId SR k)) (unatCast SR k))
      (S.refl R.zero) (fun k ih =>
        have hD : S.equiv (if uNatLeBool k k && uNatLeBool k k then R.one else R.zero) R.one := by
          rw [uNatLeBool_of_le (Nat.le_refl k)]
          exact S.refl R.one
        R.add_congr ih hD) n
  ⟨fun n A₁ A₂ => ⟨fun h => ufinSum_congr M (fun i => h i i),
      ufinSum_add M n (fun i => A₁ i i) (fun i => A₂ i i)⟩,
   hId, fun n A => S.refl (uMatTrace R n A),
   fun m n A B => S.trans (ufinSum_swap M m n (fun i j => R.mul (A i j) (B j i)))
      (ufinSum_congr M (fun j => ufinSum_congr M (fun i => R.mul_comm (A i j) (B j i))))⟩

/-- **Universal Setoid Skew-Symmetric & Alternating Quadratic Form Vanishing** (characteristic-free):
    `⟨x, A x⟩ ≈ ⟨x, Aᵀ x⟩`, `Aᵀ ≈ -A → ⟨x, A x⟩ + ⟨x, A x⟩ ≈ 0`, and `(Aᵀ ≈ -A ∧ diag = 0) → ⟨x, A x⟩ ≈ 0`. -/
theorem uMat_skewSymmetric_doubled_quadratic_form_vanishes {S : SetoidCarrier}
    (R : USetoidCommRing S) (n : Nat) (A : Fin n → Fin n → S.Carrier) (x : Fin n → S.Carrier) :
    let SR := R.toUSetoidSemiring
    let M := R.toUSetoidCommMonoid
    let qf := fun B : Fin n → Fin n → S.Carrier => ufinSum M n (fun i => R.mul (x i) (uMatVecMul SR B x i))
    let negA : Fin n → Fin n → S.Carrier := fun i j => R.neg (A i j)
    S.equiv (qf A) (qf (uMatTranspose A)) ∧
    ((UMatSetoid n n S).equiv (uMatTranspose A) negA → S.equiv (R.add (qf A) (qf A)) R.zero) ∧
    ((UMatSetoid n n S).equiv (uMatTranspose A) negA → (∀ i : Fin n, S.equiv (A i i) R.zero) → S.equiv (qf A) R.zero) :=
  let SR := R.toUSetoidSemiring
  let M := R.toUSetoidCommMonoid
  let qf := fun {k : Nat} (B : Fin k → Fin k → S.Carrier) (y : Fin k → S.Carrier) =>
    ufinSum M k (fun i => R.mul (y i) (uMatVecMul SR B y i))
  have hMLC : ∀ a b c : S.Carrier, S.equiv (R.mul a (R.mul b c)) (R.mul b (R.mul a c)) :=
    fun a b c => S.trans (S.symm (R.mul_assoc a b c))
      (S.trans (R.mul_congr (R.mul_comm a b) (S.refl c)) (R.mul_assoc b a c))
  have hTrQF : S.equiv (qf A x) (qf (uMatTranspose A) x) :=
    S.trans (ufinSum_congr M (fun i => ufinSum_mul_left SR (x i) n (fun j => R.mul (A i j) (x j))))
      (S.trans (S.trans (ufinSum_swap M n n (fun i j => R.mul (x i) (R.mul (A i j) (x j))))
        (ufinSum_congr M (fun j => ufinSum_congr M (fun i => S.trans (hMLC (x i) (A i j) (x j))
          (S.trans (R.mul_congr (S.refl (A i j)) (R.mul_comm (x i) (x j))) (S.symm (hMLC (x j) (A i j) (x i))))))))
        (ufinSum_congr M (fun j => S.symm (ufinSum_mul_left SR (x j) n (fun i => R.mul (A i j) (x i))))))
  have hPZ : (UMatSetoid n n S).equiv (uMatTranspose A) (fun i j => R.neg (A i j)) →
      ∀ i j : Fin n, S.equiv (R.add (A i j) (A j i)) R.zero :=
    fun hSk i j => S.trans (R.add_congr (S.refl (A i j)) (hSk i j))
      (R.add_neg_cancel (A i j))
  have hDbl : (UMatSetoid n n S).equiv (uMatTranspose A) (fun i j => R.neg (A i j)) →
      S.equiv (R.add (qf A x) (qf A x)) R.zero :=
    fun hSk =>
      let rA : Fin n → S.Carrier := fun i => R.mul (x i) (uMatVecMul SR A x i)
      let rT : Fin n → S.Carrier := fun i => R.mul (x i) (uMatVecMul SR (uMatTranspose A) x i)
      S.trans (R.add_congr (S.refl (qf A x)) hTrQF) (S.trans (S.symm (ufinSum_add M n rA rT))
        (ufinSum_eq_zero M n (fun i => R.add (rA i) (rT i)) (fun i =>
          let cA : Fin n → S.Carrier := fun j => R.mul (A i j) (x j)
          let cT : Fin n → S.Carrier := fun j => R.mul (A j i) (x j)
          S.trans (S.symm (R.left_distrib (x i) (uMatVecMul SR A x i) (uMatVecMul SR (uMatTranspose A) x i)))
            (S.trans (R.mul_congr (S.refl (x i)) (S.trans (S.symm (ufinSum_add M n cA cT))
              (ufinSum_eq_zero M n (fun j => R.add (cA j) (cT j)) (fun j =>
                S.trans (S.symm (R.right_distrib (A i j) (A j i) (x j)))
                  (S.trans (R.mul_congr (hPZ hSk i j) (S.refl (x j))) (R.zero_mul (x j))))))) (R.mul_zero (x i))))))
  have hAlt : ∀ (m : Nat) (B : Fin m → Fin m → S.Carrier) (y : Fin m → S.Carrier),
      (∀ i j : Fin m, S.equiv (R.add (B i j) (B j i)) R.zero) →
      (∀ i : Fin m, S.equiv (B i i) R.zero) → S.equiv (qf B y) R.zero :=
    fun m => Nat.rec (motive := fun k => ∀ (B : Fin k → Fin k → S.Carrier) (y : Fin k → S.Carrier),
        (∀ i j : Fin k, S.equiv (R.add (B i j) (B j i)) R.zero) →
        (∀ i : Fin k, S.equiv (B i i) R.zero) → S.equiv (qf B y) R.zero) (fun _ _ _ _ => S.refl R.zero)
      (fun k ih B y hBP hBD =>
        let c : Fin k → Fin (k + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let top : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
        let B' : Fin k → Fin k → S.Carrier := fun i j => B (c i) (c j)
        let y' : Fin k → S.Carrier := fun i => y (c i)
        let fL : Fin k → S.Carrier := fun i => R.mul (y' i) (R.mul (B (c i) top) (y top))
        let fR : Fin k → S.Carrier := fun i => R.mul (y top) (R.mul (B top (c i)) (y' i))
        have hPref : S.equiv (ufinSum M k (fun i => R.mul (y' i) (uMatVecMul SR B y (c i)))) (ufinSum M k fL) :=
          S.trans (ufinSum_congr M (fun i => R.left_distrib (y' i) (uMatVecMul SR B' y' i) (R.mul (B (c i) top) (y top))))
            (S.trans (ufinSum_add M k (fun i => R.mul (y' i) (uMatVecMul SR B' y' i)) fL)
              (S.trans (R.add_congr (ih B' y' (fun i j => hBP (c i) (c j)) (fun i => hBD (c i)))
                (S.refl (ufinSum M k fL))) (R.zero_add (ufinSum M k fL))))
        have hLast : S.equiv (R.mul (y top) (uMatVecMul SR B y top)) (ufinSum M k fR) :=
          S.trans (R.left_distrib (y top) (ufinSum M k (fun i => R.mul (B top (c i)) (y' i))) (R.mul (B top top) (y top)))
            (S.trans (R.add_congr (ufinSum_mul_left SR (y top) k (fun i => R.mul (B top (c i)) (y' i)))
              (S.trans (R.mul_congr (S.refl (y top)) (S.trans (R.mul_congr (hBD top) (S.refl (y top)))
                (R.zero_mul (y top)))) (R.mul_zero (y top)))) (R.add_zero (ufinSum M k fR)))
        S.trans (R.add_congr hPref hLast) (S.trans (S.symm (ufinSum_add M k fL fR))
          (ufinSum_eq_zero M k (fun i => R.add (fL i) (fR i)) (fun i =>
            S.trans (R.add_congr (hMLC (y' i) (B (c i) top) (y top))
              (S.trans (hMLC (y top) (B top (c i)) (y' i)) (R.mul_congr (S.refl (B top (c i))) (R.mul_comm (y top) (y' i)))))
              (S.trans (S.symm (R.right_distrib (B (c i) top) (B top (c i)) (R.mul (y' i) (y top))))
                (S.trans (R.mul_congr (hBP (c i) top) (S.refl (R.mul (y' i) (y top)))) (R.zero_mul (R.mul (y' i) (y top))))))))) m
  ⟨hTrQF, hDbl, fun hSk hDg => hAlt n A x (hPZ hSk) hDg⟩
end AxiomaticCircuits

namespace AxiomaticCircuits

/-! ### Dagger Unitary Groupoid Closure & Isometric Traced Feedback Coherence -/

/-- A morphism `u : X → Y` in a `UnivDaggerECat` is unitary when `u ≫ u† ≈ id_X`
    and `u† ≫ u ≈ id_Y`. -/
def IsUnivUnitary {Obj : Type u} {C : smc_ECategory.{u, v} Obj}
    (D : UnivDaggerECat C) {X Y : Obj} (u : C.Hom X Y) : Prop :=
  C.equiv (C.comp u (D.dagger u)) (C.id X) ∧
  C.equiv (C.comp (D.dagger u) u) (C.id Y)

/-- **Theorem DUG.1 (`univDagger_unitary_closure_under_comp_and_adjoint`)**:
    In any `UnivDaggerECat`, identities are unitary, unitaries are closed under
    categorical composition and dagger inversion, and every unitary `u` induces
    an explicit constructive `smc_EIso` with inverse `D.dagger u`. -/
theorem univDagger_unitary_closure_under_comp_and_adjoint
    {Obj : Type u} {C : smc_ECategory.{u, v} Obj} (D : UnivDaggerECat C)
    {X Y Z : Obj} (u : C.Hom X Y) (v : C.Hom Y Z) :
    IsUnivUnitary D (C.id X) ∧
    (IsUnivUnitary D u → IsUnivUnitary D v → IsUnivUnitary D (C.comp u v)) ∧
    (IsUnivUnitary D u → IsUnivUnitary D (D.dagger u)) ∧
    (IsUnivUnitary D u → ∃ iso : smc_EIso C X Y, iso.hom = u ∧ iso.inv = D.dagger u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have h1 := C.id_comp (D.dagger (C.id X))
      exact C.equiv_trans h1 (D.dagger_id X)
    · have h1 := C.comp_congr (D.dagger_id X) (C.equiv_refl (C.id X))
      exact C.equiv_trans h1 (C.id_comp (C.id X))
  · intro hu hv
    refine ⟨?_, ?_⟩
    · have c1 := C.comp_congr (C.equiv_refl (C.comp u v)) (D.dagger_comp u v)
      have c2 := C.assoc u v (C.comp (D.dagger v) (D.dagger u))
      have c3 := C.comp_congr (C.equiv_refl u) (C.equiv_symm (C.assoc v (D.dagger v) (D.dagger u)))
      have c4_in := C.equiv_trans (C.comp_congr hv.1 (C.equiv_refl (D.dagger u))) (C.id_comp (D.dagger u))
      have c4 := C.comp_congr (C.equiv_refl u) c4_in
      exact C.equiv_trans c1 (C.equiv_trans c2 (C.equiv_trans c3 (C.equiv_trans c4 hu.1)))
    · have d1 := C.comp_congr (D.dagger_comp u v) (C.equiv_refl (C.comp u v))
      have d2 := C.assoc (D.dagger v) (D.dagger u) (C.comp u v)
      have d3 := C.comp_congr (C.equiv_refl (D.dagger v)) (C.equiv_symm (C.assoc (D.dagger u) u v))
      have d4_in := C.equiv_trans (C.comp_congr hu.2 (C.equiv_refl v)) (C.id_comp v)
      have d4 := C.comp_congr (C.equiv_refl (D.dagger v)) d4_in
      exact C.equiv_trans d1 (C.equiv_trans d2 (C.equiv_trans d3 (C.equiv_trans d4 hv.2)))
  · intro hu
    refine ⟨?_, ?_⟩
    · have e1 := C.comp_congr (C.equiv_refl (D.dagger u)) (D.dagger_involutive u)
      exact C.equiv_trans e1 hu.2
    · have e2 := C.comp_congr (D.dagger_involutive u) (C.equiv_refl (D.dagger u))
      exact C.equiv_trans e2 hu.1
  · intro hu
    exact ⟨{ hom := u, inv := D.dagger u, hom_inv_id := hu.1, inv_hom_id := hu.2 }, rfl, rfl⟩

/-- **Theorem DUG.2 (`univDagger_isometry_preserves_inner_pairing_and_trace_conjugation`)**:
    Any isometry `v : X → Y` (`v ≫ v† ≈ id_X`) preserves dagger inner pairings,
    intertwines dagger with sandwich compression `v† ≫ h ≫ v` (hence preserving
    self-adjointness `h† ≈ h`), and preserves traced feedback loops under isometric
    state-wire conjugation via `UnivTracedMonoidalECat` sliding/dinaturality. -/
theorem univDagger_isometry_preserves_inner_pairing_and_trace_conjugation
    {Obj : Type u} {C : smc_ECategory.{u, v} Obj} {M : smc_SymMonoidalECat C}
    (D : UnivDaggerECat C) (T : UnivTracedMonoidalECat C M)
    {X Y W Z A B : Obj} (v : C.Hom X Y)
    (hv : C.equiv (C.comp v (D.dagger v)) (C.id X))
    (x : C.Hom W X) (y : C.Hom Z X) (h : C.Hom X X)
    (f : C.Hom (M.tensorObj A X) (M.tensorObj B X)) :
    C.equiv (C.comp (C.comp x v) (D.dagger (C.comp y v))) (C.comp x (D.dagger y)) ∧
    C.equiv (D.dagger (C.comp (D.dagger v) (C.comp h v)))
            (C.comp (D.dagger v) (C.comp (D.dagger h) v)) ∧
    (C.equiv (D.dagger h) h →
      C.equiv (D.dagger (C.comp (D.dagger v) (C.comp h v)))
              (C.comp (D.dagger v) (C.comp h v))) ∧
    C.equiv
      (T.trace (C.comp (M.tensorHom (C.id A) (D.dagger v))
                       (C.comp f (M.tensorHom (C.id B) v))))
      (T.trace f) := by
  have h_sand_adj :
      C.equiv (D.dagger (C.comp (D.dagger v) (C.comp h v)))
              (C.comp (D.dagger v) (C.comp (D.dagger h) v)) := by
    have q1 := D.dagger_comp (D.dagger v) (C.comp h v)
    have q2 := C.comp_congr (D.dagger_comp h v) (D.dagger_involutive v)
    have q3 := C.assoc (D.dagger v) (D.dagger h) v
    exact C.equiv_trans q1 (C.equiv_trans q2 q3)
  refine ⟨?_, h_sand_adj, ?_, ?_⟩
  · have p1 := C.comp_congr (C.equiv_refl (C.comp x v)) (D.dagger_comp y v)
    have p2 := C.assoc x v (C.comp (D.dagger v) (D.dagger y))
    have p3 := C.comp_congr (C.equiv_refl x) (C.equiv_symm (C.assoc v (D.dagger v) (D.dagger y)))
    have p4_in := C.equiv_trans (C.comp_congr hv (C.equiv_refl (D.dagger y))) (C.id_comp (D.dagger y))
    have p4 := C.comp_congr (C.equiv_refl x) p4_in
    exact C.equiv_trans p1 (C.equiv_trans p2 (C.equiv_trans p3 p4))
  · intro h_sa
    have q4 := C.comp_congr (C.equiv_refl (D.dagger v)) (C.comp_congr h_sa (C.equiv_refl v))
    exact C.equiv_trans h_sand_adj q4
  · have t_assoc := C.equiv_symm
      (C.assoc (M.tensorHom (C.id A) (D.dagger v)) f (M.tensorHom (C.id B) v))
    have t1 := T.trace_congr t_assoc
    have t2 := T.trace_sliding (C.comp (M.tensorHom (C.id A) (D.dagger v)) f) v
    have t3_inner := C.equiv_symm
      (C.assoc (M.tensorHom (C.id A) v) (M.tensorHom (C.id A) (D.dagger v)) f)
    have t_comp := M.tensor_comp (C.id A) (C.id A) v (D.dagger v)
    have t_id := M.tensor_congr (C.id_comp (C.id A)) hv
    have t_id_tensor := C.equiv_trans t_comp (C.equiv_trans t_id (M.tensor_id A X))
    have t4_inner := C.equiv_trans t3_inner
      (C.equiv_trans (C.comp_congr t_id_tensor (C.equiv_refl f)) (C.id_comp f))
    exact C.equiv_trans t1 (C.equiv_trans t2 (T.trace_congr t4_inner))

end AxiomaticCircuits

namespace AxiomaticCircuits
open FieldLean.Core

/-- Decode an LSB-first binary bit-list `List Bool` into its natural-number exponent. -/
def evalBitList : List Bool → Nat
  | []          => 0
  | bit :: rest => (if bit then 1 else 0) + 2 * evalBitList rest
/-- Linear `O(e)` exponentiation `x^e` over any commutative Setoid ring. -/
def uLinearPow {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) : Nat → S.Carrier
  | 0     => R.one
  | n + 1 => R.mul (uLinearPow R x n) x
/-- Purely structural `O(|bits|) = O(log e)` binary squaring on `List Bool` (`0` `WellFounded` thunks). -/
def uBinaryBitPow {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) : List Bool → S.Carrier
  | []          => R.one
  | bit :: rest =>
    let half := uBinaryBitPow R x rest
    let sq   := R.mul half half
    match bit with
    | false => sq
    | true  => R.mul x sq

theorem uLinearPow_congr {S : SetoidCarrier} (R : USetoidCommRing S)
    {x1 x2 : S.Carrier} (hx : S.equiv x1 x2) : ∀ n : Nat, S.equiv (uLinearPow R x1 n) (uLinearPow R x2 n)
  | 0     => S.refl R.one
  | n + 1 => R.mul_congr (uLinearPow_congr R hx n) hx
theorem uBinaryBitPow_congr {S : SetoidCarrier} (R : USetoidCommRing S)
    {x1 x2 : S.Carrier} (hx : S.equiv x1 x2) :
    ∀ bits : List Bool, S.equiv (uBinaryBitPow R x1 bits) (uBinaryBitPow R x2 bits)
  | []            => S.refl R.one
  | false :: rest => R.mul_congr (uBinaryBitPow_congr R hx rest) (uBinaryBitPow_congr R hx rest)
  | true  :: rest =>
    R.mul_congr hx (R.mul_congr (uBinaryBitPow_congr R hx rest) (uBinaryBitPow_congr R hx rest))

theorem uLinearPow_add {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) (a : Nat) :
    ∀ b : Nat, S.equiv (uLinearPow R x (a + b)) (R.mul (uLinearPow R x a) (uLinearPow R x b))
  | 0     => S.symm (R.mul_one (uLinearPow R x a))
  | b + 1 => S.trans (R.mul_congr (uLinearPow_add R x a b) (S.refl x))
                     (R.mul_assoc (uLinearPow R x a) (uLinearPow R x b) x)
private theorem uLinearPow_eq_exp {S : SetoidCarrier} (R : USetoidCommRing S)
    (x : S.Carrier) {m n : Nat} (h : m = n) : S.equiv (uLinearPow R x m) (uLinearPow R x n) :=
  match h with
  | rfl => S.refl (uLinearPow R x m)
private theorem uBinaryBitPow_sq {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier)
    {half : S.Carrier} {e : Nat} (ih : S.equiv half (uLinearPow R x e)) :
    S.equiv (R.mul half half) (uLinearPow R x (0 + 2 * e)) :=
  have h2e : e + e = 0 + 2 * e := by rw [Nat.zero_add, Nat.two_mul]
  S.trans (S.trans (R.mul_congr ih ih) (S.symm (uLinearPow_add R x e e)))
          (uLinearPow_eq_exp R x h2e)

/-- `O(|bits|) = O(log e)` structural binary squaring equals `O(e)` linear power over `USetoidCommRing`. -/
theorem uBinaryBitPow_equiv_uLinearPow {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) :
    ∀ bits : List Bool, S.equiv (uBinaryBitPow R x bits) (uLinearPow R x (evalBitList bits))
  | []            => S.refl R.one
  | false :: rest => uBinaryBitPow_sq R x (uBinaryBitPow_equiv_uLinearPow R x rest)
  | true  :: rest =>
    let sq    := R.mul (uBinaryBitPow R x rest) (uBinaryBitPow R x rest)
    let h_sq0 := uBinaryBitPow_sq R x (uBinaryBitPow_equiv_uLinearPow R x rest)
    have h_exp : (0 + 2 * evalBitList rest) + 1 = evalBitList (true :: rest) := by
      change (0 + 2 * evalBitList rest) + 1 = 1 + 2 * evalBitList rest
      rw [Nat.zero_add, Nat.add_comm]
    S.trans (R.mul_comm x sq)
      (S.trans (R.mul_congr h_sq0 (S.refl x)) (uLinearPow_eq_exp R x h_exp))

/-- Pointwise Setoid equivalence on coefficient lists `List S.Carrier`. -/
def uListEquiv (S : SetoidCarrier) : List S.Carrier → List S.Carrier → Prop
  | [],      []      => True
  | a :: as, b :: bs => S.equiv a b ∧ uListEquiv S as bs
  | _,       _       => False
/-- `O(d)` nested Horner polynomial evaluator `c_0 + x * (c_1 + x * (...))`. -/
def uHornerPolyEval {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) : List S.Carrier → S.Carrier
  | []      => R.zero
  | c :: cs => R.add c (R.mul x (uHornerPolyEval R x cs))
/-- Explicit monomial-power sum `∑ c_i · x^(k + i)` starting at degree offset `k`. -/
def uMonomialPowerSum {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) :
    Nat → List S.Carrier → S.Carrier
  | _, []      => R.zero
  | k, c :: cs => R.add (R.mul c (uLinearPow R x k)) (uMonomialPowerSum R x (k + 1) cs)

theorem uHornerPolyEval_congr {S : SetoidCarrier} (R : USetoidCommRing S)
    {x1 x2 : S.Carrier} (hx : S.equiv x1 x2) :
    ∀ {cs1 cs2 : List S.Carrier}, uListEquiv S cs1 cs2 →
      S.equiv (uHornerPolyEval R x1 cs1) (uHornerPolyEval R x2 cs2)
  | [],     [],     _        => S.refl R.zero
  | [],     _ :: _, h        => False.elim h
  | _ :: _, [],     h        => False.elim h
  | _ :: _, _ :: _, ⟨hc, hr⟩ => R.add_congr hc (R.mul_congr hx (uHornerPolyEval_congr R hx hr))

theorem uMonomialPowerSum_shift {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) :
    ∀ (k : Nat) (coeffs : List S.Carrier),
      S.equiv (R.mul x (uMonomialPowerSum R x k coeffs)) (uMonomialPowerSum R x (k + 1) coeffs)
  | _, [] => R.mul_zero x
  | k, c :: cs =>
    have h_head := S.trans (R.mul_comm x (R.mul c (uLinearPow R x k)))
                           (R.mul_assoc c (uLinearPow R x k) x)
    S.trans (R.left_distrib x (R.mul c (uLinearPow R x k)) (uMonomialPowerSum R x (k + 1) cs))
            (R.add_congr h_head (uMonomialPowerSum_shift R x (k + 1) cs))

/-- `O(d)` Horner polynomial evaluation equals the explicit `O(d^2)` monomial-power sum in `whnf`. -/
theorem uHornerPolyEval_equiv_monomialPowerSum {S : SetoidCarrier} (R : USetoidCommRing S) (x : S.Carrier) :
    ∀ coeffs : List S.Carrier, S.equiv (uHornerPolyEval R x coeffs) (uMonomialPowerSum R x 0 coeffs)
  | []      => S.refl R.zero
  | c :: cs =>
    R.add_congr (S.symm (R.mul_one c))
      (S.trans (R.mul_congr (S.refl x) (uHornerPolyEval_equiv_monomialPowerSum R x cs))
               (uMonomialPowerSum_shift R x 0 cs))

theorem uMonomialPowerSum_zero_congr {S : SetoidCarrier} (R : USetoidCommRing S)
    {x1 x2 : S.Carrier} (hx : S.equiv x1 x2) {cs1 cs2 : List S.Carrier} (hcs : uListEquiv S cs1 cs2) :
    S.equiv (uMonomialPowerSum R x1 0 cs1) (uMonomialPowerSum R x2 0 cs2) :=
  S.trans (S.symm (uHornerPolyEval_equiv_monomialPowerSum R x1 cs1))
    (S.trans (uHornerPolyEval_congr R hx hcs) (uHornerPolyEval_equiv_monomialPowerSum R x2 cs2))
end AxiomaticCircuits

namespace AxiomaticCircuits

open FieldLean.Core

/-! ## Sparse Zero-Monomial Short-Circuit & DAG Let-Sharing Ring Reflection (`0` Axioms) -/

/-- **Zero-Factor Short-Circuit Annihilation (`uNormRing_zero_factor_shortCircuit_sound`)**:
    If `e1` normalizes to the empty sparse polynomial `[]`, both `e1 * e2` and `e2 * e1`
    evaluate to `R.zero` up to `S.equiv` in $O(1)$ outer steps **without** normalizing or
    expanding `uNormRing e2`. -/
theorem uNormRing_zero_factor_shortCircuit_sound {S : SetoidCarrier}
    (R : USetoidCommRing S) (ρ : Nat → S.Carrier) (e1 e2 : URingExpr)
    (h_zero : uNormRing e1 = []) :
    S.equiv (evalURingExpr R ρ (.mul e1 e2)) R.zero ∧
    S.equiv (evalURingExpr R ρ (.mul e2 e1)) R.zero :=
  have h_norm_zero : uNormRing e1 = uNormRing .zero := h_zero
  have he1 : S.equiv (evalURingExpr R ρ e1) R.zero :=
    uCommRingNorm_decide R ρ e1 .zero h_norm_zero
  let v2 : S.Carrier := evalURingExpr R ρ e2
  have h_ann_l : S.equiv (R.mul R.zero v2) R.zero :=
    uCommRingNorm_decide R (fun _ => v2) (.mul .zero (.var 0)) .zero rfl
  have h_ann_r : S.equiv (R.mul v2 R.zero) R.zero :=
    uCommRingNorm_decide R (fun _ => v2) (.mul (.var 0) .zero) .zero rfl
  ⟨S.trans (R.mul_congr he1 (S.refl v2)) h_ann_l,
   S.trans (R.mul_congr (S.refl v2) he1) h_ann_r⟩

/-- First-order algebraic DAG-sharing context over `URingExpr` where `.hole` marks every
    shared occurrence of a repeated common subexpression and `.keep e` preserves any
    untouched ambient subexpression `e` without traversal. -/
inductive URingShareCtx where
  | hole : URingShareCtx
  | keep : URingExpr → URingShareCtx
  | neg  : URingShareCtx → URingShareCtx
  | add  : URingShareCtx → URingShareCtx → URingShareCtx
  | sub  : URingShareCtx → URingShareCtx → URingShareCtx
  | mul  : URingShareCtx → URingShareCtx → URingShareCtx

/-- Plugs a target `URingExpr` into every `.hole` of a `URingShareCtx` (`ctx : URingExpr → URingExpr`). -/
def URingShareCtx.plug : URingShareCtx → URingExpr → URingExpr
  | .hole,      t => t
  | .keep e,    _ => e
  | .neg c,     t => .neg (URingShareCtx.plug c t)
  | .add c1 c2, t => .add (URingShareCtx.plug c1 t) (URingShareCtx.plug c2 t)
  | .sub c1 c2, t => .sub (URingShareCtx.plug c1 t) (URingShareCtx.plug c2 t)
  | .mul c1 c2, t => .mul (URingShareCtx.plug c1 t) (URingShareCtx.plug c2 t)

/-- Natural-number power on `URingShareCtx` aligning definitionally (`rfl`) with `URingExpr.pow`. -/
def URingShareCtx.pow : URingShareCtx → Nat → URingShareCtx
  | _, 0     => .keep .one
  | c, 1     => c
  | c, k + 2 => .mul (URingShareCtx.pow c (k + 1)) c

instance : Add URingShareCtx := ⟨URingShareCtx.add⟩
instance : Sub URingShareCtx := ⟨URingShareCtx.sub⟩
instance : Mul URingShareCtx := ⟨URingShareCtx.mul⟩
instance : Neg URingShareCtx := ⟨URingShareCtx.neg⟩
instance : HPow URingShareCtx Nat URingShareCtx := ⟨URingShareCtx.pow⟩

/-- **Factored DAG-Sharing Ring Reflection (`uNormRing_common_subexpr_let_sharing_sound`)**:
    If `uNormRing sub = uNormRing subReduced`, substituting `subReduced` for all repeated `.hole`
    occurrences of `sub` inside any outer `.add`/`.sub`/`.mul`/`.neg`/`.pow` context `c`
    preserves `S.equiv` while normalizing `sub` **once** instead of $2^k$ times, and composes
    with a single residual normalization `uNormRing (c.plug subReduced) = uNormRing target`. -/
theorem uNormRing_common_subexpr_let_sharing_sound {S : SetoidCarrier}
    (R : USetoidCommRing S) (ρ : Nat → S.Carrier)
    (c : URingShareCtx) (sub subReduced : URingExpr)
    (h_sub : uNormRing sub = uNormRing subReduced) :
    S.equiv (evalURingExpr R ρ (c.plug sub)) (evalURingExpr R ρ (c.plug subReduced)) ∧
    (∀ (target : URingExpr),
      uNormRing (c.plug subReduced) = uNormRing target →
      S.equiv (evalURingExpr R ρ (c.plug sub)) (evalURingExpr R ρ target)) :=
  have h_val : S.equiv (evalURingExpr R ρ sub) (evalURingExpr R ρ subReduced) :=
    uCommRingNorm_decide R ρ sub subReduced h_sub
  have h_ctx : S.equiv (evalURingExpr R ρ (c.plug sub))
                       (evalURingExpr R ρ (c.plug subReduced)) := by
    induction c with
    | hole => exact h_val
    | keep e => exact S.refl (evalURingExpr R ρ e)
    | neg c1 ih => exact R.neg_congr ih
    | add c1 c2 ih1 ih2 => exact R.add_congr ih1 ih2
    | mul c1 c2 ih1 ih2 => exact R.mul_congr ih1 ih2
    | sub c1 c2 ih1 ih2 =>
      let a1 : S.Carrier := evalURingExpr R ρ (c1.plug sub)
      let b1 : S.Carrier := evalURingExpr R ρ (c2.plug sub)
      let a2 : S.Carrier := evalURingExpr R ρ (c1.plug subReduced)
      let b2 : S.Carrier := evalURingExpr R ρ (c2.plug subReduced)
      have hs1 : S.equiv (evalURingExpr R ρ (.sub (c1.plug sub) (c2.plug sub)))
                         (R.add a1 (R.neg b1)) :=
        uCommRingNorm_decide R (uEnvLookup R.zero [a1, b1])
          (.sub (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1))) rfl
      have hmid : S.equiv (R.add a1 (R.neg b1)) (R.add a2 (R.neg b2)) :=
        R.add_congr ih1 (R.neg_congr ih2)
      have hs2 : S.equiv (evalURingExpr R ρ (.sub (c1.plug subReduced) (c2.plug subReduced)))
                         (R.add a2 (R.neg b2)) :=
        uCommRingNorm_decide R (uEnvLookup R.zero [a2, b2])
          (.sub (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1))) rfl
      exact S.trans hs1 (S.trans hmid (S.symm hs2))
  ⟨h_ctx, fun target h_outer =>
    S.trans h_ctx (uCommRingNorm_decide R ρ (c.plug subReduced) target h_outer)⟩

end AxiomaticCircuits
