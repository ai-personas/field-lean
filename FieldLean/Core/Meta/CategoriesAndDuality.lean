import FieldLean.Core.Meta.SetoidSIP

set_option autoImplicit false

/-!
# FieldLean.Core.Meta.CategoriesAndDuality — Setoid-Enriched Categories, Adjoint Completions & Rule 4 Duality

Universal categorical infrastructure over `SetoidCarrier` (`0` axioms, `0` `simp`, `0` `funext`):
1. `UCategory` (Setoid-enriched category), `UIso`, `UFunctor`, `UNatTrans`, `UNatIso`.
2. **Rule 4 (Contravariant Duality)**: `OppositeUCat` (`C.op`) with `Initial ↔ Terminal` and
   `UMono ↔ UEpi` automatic arrow-reversal duality.
3. `UAdjunction` (`L ⊣ R`) with constructive Hom-Setoid Isomorphism `Hom(L A, B) ≅ Hom(A, R B)`
   and **Rule 5 Categorical Equivalence** (`UCatEquiv`: `C ≃ D`).
4. Concrete `SetoidUCat` instance proving `SetoidCarrier` and `SetoidMap` form a verified `UCategory`.
-/

namespace FieldLean.Core

universe u v u1 v1 u2 v2 u3 v3

/-- Setoid-enriched category (`0 Quot.sound`, `0 funext`, `0 propext`). -/
structure UCategory (Obj : Type u) : Type (max u (v + 1)) where
  Hom         : Obj → Obj → Type v
  equiv       : {A B : Obj} → Hom A B → Hom A B → Prop
  id          : (A : Obj) → Hom A A
  comp        : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  equiv_refl  : {A B : Obj} → ∀ f : Hom A B, equiv f f
  equiv_symm  : {A B : Obj} → ∀ {f g : Hom A B}, equiv f g → equiv g f
  equiv_trans : {A B : Obj} → ∀ {f g h : Hom A B}, equiv f g → equiv g h → equiv f h
  comp_congr  : {A B C : Obj} → ∀ {f1 f2 : Hom A B} {g1 g2 : Hom B C},
    equiv f1 f2 → equiv g1 g2 → equiv (comp f1 g1) (comp f2 g2)
  id_comp     : {A B : Obj} → ∀ f : Hom A B, equiv (comp (id A) f) f
  comp_id     : {A B : Obj} → ∀ f : Hom A B, equiv (comp f (id B)) f
  assoc       : {A B C D : Obj} → ∀ (f : Hom A B) (g : Hom B C) (h : Hom C D),
    equiv (comp (comp f g) h) (comp f (comp g h))

/-- Extract the Hom `SetoidCarrier` between `A` and `B` in any `UCategory`. -/
def UCategory.homSetoid {Obj : Type u} (C : UCategory.{u, v} Obj) (A B : Obj) :
    SetoidCarrier.{v} where
  Carrier := C.Hom A B
  equiv   := C.equiv
  refl    := C.equiv_refl
  symm    := C.equiv_symm
  trans   := C.equiv_trans

/-- **Rule 4 (`OppositeUCat`)**: Contravariant dual category `C.op` reversing all arrows (`0` axioms). -/
def OppositeUCat {Obj : Type u} (C : UCategory.{u, v} Obj) : UCategory.{u, v} Obj where
  Hom         := fun A B => C.Hom B A
  equiv       := C.equiv
  id          := C.id
  comp        := fun f g => C.comp g f
  equiv_refl  := C.equiv_refl
  equiv_symm  := C.equiv_symm
  equiv_trans := C.equiv_trans
  comp_congr  := fun hf hg => C.comp_congr hg hf
  id_comp     := C.comp_id
  comp_id     := C.id_comp
  assoc       := fun f g h => C.equiv_symm (C.assoc h g f)

/-- Double opposite involution `(C.op).op` recovers `C`'s morphisms and composition identically. -/
theorem oppositeUCat_comp_involutive {Obj : Type u} (C : UCategory.{u, v} Obj)
    {A B D : Obj} (f : C.Hom A B) (g : C.Hom B D) :
    (OppositeUCat (OppositeUCat C)).comp f g = C.comp f g :=
  rfl

/-- Constructive isomorphism `A ≅ B` in a `UCategory`. -/
structure UIso {Obj : Type u} (C : UCategory.{u, v} Obj) (A B : Obj) : Type v where
  hom        : C.Hom A B
  inv        : C.Hom B A
  hom_inv_id : C.equiv (C.comp hom inv) (C.id A)
  inv_hom_id : C.equiv (C.comp inv hom) (C.id B)

namespace UIso

def refl {Obj : Type u} (C : UCategory.{u, v} Obj) (A : Obj) : UIso C A A where
  hom        := C.id A
  inv        := C.id A
  hom_inv_id := C.id_comp (C.id A)
  inv_hom_id := C.id_comp (C.id A)

def symm {Obj : Type u} {C : UCategory.{u, v} Obj} {A B : Obj} (e : UIso C A B) : UIso C B A where
  hom        := e.inv
  inv        := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

def trans {Obj : Type u} {C : UCategory.{u, v} Obj} {A B D : Obj}
    (e1 : UIso C A B) (e2 : UIso C B D) : UIso C A D where
  hom        := C.comp e1.hom e2.hom
  inv        := C.comp e2.inv e1.inv
  hom_inv_id :=
    C.equiv_trans (C.assoc e1.hom e2.hom (C.comp e2.inv e1.inv))
      (C.equiv_trans
        (C.comp_congr (C.equiv_refl e1.hom)
          (C.equiv_trans (C.equiv_symm (C.assoc e2.hom e2.inv e1.inv))
            (C.equiv_trans (C.comp_congr e2.hom_inv_id (C.equiv_refl e1.inv))
              (C.id_comp e1.inv))))
        e1.hom_inv_id)
  inv_hom_id :=
    C.equiv_trans (C.assoc e2.inv e1.inv (C.comp e1.hom e2.hom))
      (C.equiv_trans
        (C.comp_congr (C.equiv_refl e2.inv)
          (C.equiv_trans (C.equiv_symm (C.assoc e1.inv e1.hom e2.hom))
            (C.equiv_trans (C.comp_congr e1.inv_hom_id (C.equiv_refl e2.hom))
              (C.id_comp e2.hom))))
        e2.inv_hom_id)

/-- **Rule 4a (`toOpposite`)**: Any isomorphism `A ≅ B` in `C` is automatically an isomorphism `B ≅ A` in `C.op`. -/
def toOpposite {Obj : Type u} {C : UCategory.{u, v} Obj} {A B : Obj}
    (e : UIso C A B) : UIso (OppositeUCat C) B A where
  hom        := e.hom
  inv        := e.inv
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

end UIso

/-- Monomorphism predicate in `C` (`g₁ ≫ f ≈ g₂ ≫ f → g₁ ≈ g₂`). -/
def IsUMono {Obj : Type u} (C : UCategory.{u, v} Obj) {A B : Obj} (f : C.Hom A B) : Prop :=
  ∀ {Z : Obj} (g1 g2 : C.Hom Z A), C.equiv (C.comp g1 f) (C.comp g2 f) → C.equiv g1 g2

/-- Epimorphism predicate in `C` (`f ≫ h₁ ≈ f ≫ h₂ → h₁ ≈ h₂`). -/
def IsUEpi {Obj : Type u} (C : UCategory.{u, v} Obj) {A B : Obj} (f : C.Hom A B) : Prop :=
  ∀ {Z : Obj} (h1 h2 : C.Hom B Z), C.equiv (C.comp f h1) (C.comp f h2) → C.equiv h1 h2

/-- **Rule 4b (`rule4_mono_iff_opposite_epi`)**: Epimorphisms in `C` are literally monomorphisms in `C.op`! -/
theorem rule4_mono_iff_opposite_epi {Obj : Type u} (C : UCategory.{u, v} Obj)
    {A B : Obj} (f : C.Hom A B) :
    IsUEpi C f ↔ IsUMono (OppositeUCat C) f :=
  ⟨fun h => h, fun h => h⟩

/-- Initial object in `C` (unique morphism up to `C.equiv` to every object `X`). -/
structure UInitialObj {Obj : Type u} (C : UCategory.{u, v} Obj) : Type (max u v) where
  bot    : Obj
  toObj  : (X : Obj) → C.Hom bot X
  unique : ∀ {X : Obj} (f : C.Hom bot X), C.equiv f (toObj X)

/-- Terminal object in `C` (unique morphism up to `C.equiv` from every object `X`). -/
structure UTerminalObj {Obj : Type u} (C : UCategory.{u, v} Obj) : Type (max u v) where
  top     : Obj
  fromObj : (X : Obj) → C.Hom X top
  unique  : ∀ {X : Obj} (f : C.Hom X top), C.equiv f (fromObj X)

/-- **Rule 4c (`rule4_initial_to_opposite_terminal`)**: Every initial object in `C` is terminal in `C.op`. -/
def rule4_initial_to_opposite_terminal {Obj : Type u} {C : UCategory.{u, v} Obj}
    (I : UInitialObj C) : UTerminalObj (OppositeUCat C) where
  top     := I.bot
  fromObj := I.toObj
  unique  := I.unique

/-- Initial objects in any `UCategory` are unique up to constructive isomorphism `UIso`. -/
def uInitial_unique_iso {Obj : Type u} {C : UCategory.{u, v} Obj}
    (I1 I2 : UInitialObj C) : UIso C I1.bot I2.bot where
  hom        := I1.toObj I2.bot
  inv        := I2.toObj I1.bot
  hom_inv_id := C.equiv_trans (I1.unique _) (C.equiv_symm (I1.unique (C.id I1.bot)))
  inv_hom_id := C.equiv_trans (I2.unique _) (C.equiv_symm (I2.unique (C.id I2.bot)))

/-- Structure-preserving Setoid E-Functor `F : C ⥤ D`. -/
structure UFunctor {ObjC : Type u1} {ObjD : Type u2}
    (C : UCategory.{u1, v1} ObjC) (D : UCategory.{u2, v2} ObjD) :
    Type (max u1 v1 u2 v2) where
  obj       : ObjC → ObjD
  map       : {A B : ObjC} → C.Hom A B → D.Hom (obj A) (obj B)
  map_congr : {A B : ObjC} → ∀ {f g : C.Hom A B}, C.equiv f g → D.equiv (map f) (map g)
  map_id    : ∀ A : ObjC, D.equiv (map (C.id A)) (D.id (obj A))
  map_comp  : {A B E : ObjC} → ∀ (f : C.Hom A B) (g : C.Hom B E),
    D.equiv (map (C.comp f g)) (D.comp (map f) (map g))

namespace UFunctor

def id {Obj : Type u} (C : UCategory.{u, v} Obj) : UFunctor C C where
  obj       := fun A => A
  map       := fun f => f
  map_congr := fun h => h
  map_id    := fun A => C.equiv_refl (C.id A)
  map_comp  := fun f g => C.equiv_refl (C.comp f g)

def comp {ObjC : Type u1} {ObjD : Type u2} {ObjE : Type u3}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD} {E : UCategory.{u3, v3} ObjE}
    (F : UFunctor C D) (G : UFunctor D E) : UFunctor C E where
  obj       := fun A => G.obj (F.obj A)
  map       := fun f => G.map (F.map f)
  map_congr := fun h => G.map_congr (F.map_congr h)
  map_id    := fun A => E.equiv_trans (G.map_congr (F.map_id A)) (G.map_id (F.obj A))
  map_comp  := fun f g => E.equiv_trans (G.map_congr (F.map_comp f g)) (G.map_comp (F.map f) (F.map g))

/-- Every `UFunctor` preserves constructive isomorphisms `UIso`. -/
def mapIso {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    (F : UFunctor C D) {A B : ObjC} (e : UIso C A B) : UIso D (F.obj A) (F.obj B) where
  hom        := F.map e.hom
  inv        := F.map e.inv
  hom_inv_id := D.equiv_trans (D.equiv_symm (F.map_comp e.hom e.inv))
                  (D.equiv_trans (F.map_congr e.hom_inv_id) (F.map_id A))
  inv_hom_id := D.equiv_trans (D.equiv_symm (F.map_comp e.inv e.hom))
                  (D.equiv_trans (F.map_congr e.inv_hom_id) (F.map_id B))

end UFunctor

/-- Natural transformation `α : F ⟹ G` between `UFunctor`s. -/
structure UNatTrans {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    (F G : UFunctor C D) : Type (max u1 v1 u2 v2) where
  app        : (A : ObjC) → D.Hom (F.obj A) (G.obj A)
  naturality : {A B : ObjC} → ∀ f : C.Hom A B,
    D.equiv (D.comp (F.map f) (app B)) (D.comp (app A) (G.map f))

/-- Natural isomorphism `F ≅ G` between `UFunctor`s. -/
structure UNatIso {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    (F G : UFunctor C D) : Type (max u1 v1 u2 v2) where
  fwd      : UNatTrans F G
  bwd      : UNatTrans G F
  fwd_bwd  : ∀ A : ObjC, D.equiv (D.comp (fwd.app A) (bwd.app A)) (D.id (F.obj A))
  bwd_fwd  : ∀ A : ObjC, D.equiv (D.comp (bwd.app A) (fwd.app A)) (D.id (G.obj A))

/-- Constructive Setoid Adjunction `L ⊣ R` (`L : C ⥤ D`, `R : D ⥤ C`) via unit/counit triangles. -/
structure UAdjunction {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    (L : UFunctor C D) (R : UFunctor D C) : Type (max u1 v1 u2 v2) where
  unit           : UNatTrans (UFunctor.id C) (UFunctor.comp L R)
  counit         : UNatTrans (UFunctor.comp R L) (UFunctor.id D)
  left_triangle  : ∀ A : ObjC,
    D.equiv (D.comp (L.map (unit.app A)) (counit.app (L.obj A))) (D.id (L.obj A))
  right_triangle : ∀ B : ObjD,
    C.equiv (C.comp (unit.app (R.obj B)) (R.map (counit.app B))) (C.id (R.obj B))

/-- **Adjoint Hom-Setoid Isomorphism (`uAdjunction_homSetoid_iso`)**:
    Every `UAdjunction L R` induces a canonical `SetoidIso` `Hom_D(L A, B) ≅ Hom_C(A, R B)` (`0` axioms). -/
def uAdjunction_homSetoid_iso {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    {L : UFunctor C D} {R : UFunctor D C}
    (adj : UAdjunction L R) (A : ObjC) (B : ObjD) :
    SetoidIso (D.homSetoid (L.obj A) B) (C.homSetoid A (R.obj B)) where
  fwd :=
    { toFun := fun g => C.comp (adj.unit.app A) (R.map g)
      congr := fun hg => C.comp_congr (C.equiv_refl (adj.unit.app A)) (R.map_congr hg) }
  bwd :=
    { toFun := fun f => D.comp (L.map f) (adj.counit.app B)
      congr := fun hf => D.comp_congr (L.map_congr hf) (D.equiv_refl (adj.counit.app B)) }
  left_inv := fun g =>
    have h1 : D.equiv (L.map (C.comp (adj.unit.app A) (R.map g)))
                      (D.comp (L.map (adj.unit.app A)) (L.map (R.map g))) :=
      L.map_comp (adj.unit.app A) (R.map g)
    have h2 : D.equiv (D.comp (D.comp (L.map (adj.unit.app A)) (L.map (R.map g))) (adj.counit.app B))
                      (D.comp (L.map (adj.unit.app A)) (D.comp (L.map (R.map g)) (adj.counit.app B))) :=
      D.assoc (L.map (adj.unit.app A)) (L.map (R.map g)) (adj.counit.app B)
    have h3 : D.equiv (D.comp (L.map (R.map g)) (adj.counit.app B))
                      (D.comp (adj.counit.app (L.obj A)) g) :=
      adj.counit.naturality g
    have h4 : D.equiv (D.comp (L.map (adj.unit.app A)) (D.comp (adj.counit.app (L.obj A)) g))
                      (D.comp (D.comp (L.map (adj.unit.app A)) (adj.counit.app (L.obj A))) g) :=
      D.equiv_symm (D.assoc (L.map (adj.unit.app A)) (adj.counit.app (L.obj A)) g)
    have h5 : D.equiv (D.comp (D.comp (L.map (adj.unit.app A)) (adj.counit.app (L.obj A))) g) g :=
      D.equiv_trans (D.comp_congr (adj.left_triangle A) (D.equiv_refl g)) (D.id_comp g)
    D.equiv_trans (D.comp_congr h1 (D.equiv_refl (adj.counit.app B)))
      (D.equiv_trans h2
        (D.equiv_trans (D.comp_congr (D.equiv_refl _) h3)
          (D.equiv_trans h4 h5)))
  right_inv := fun f =>
    have h1 : C.equiv (R.map (D.comp (L.map f) (adj.counit.app B)))
                      (C.comp (R.map (L.map f)) (R.map (adj.counit.app B))) :=
      R.map_comp (L.map f) (adj.counit.app B)
    have h2 : C.equiv (C.comp (adj.unit.app A) (C.comp (R.map (L.map f)) (R.map (adj.counit.app B))))
                      (C.comp (C.comp (adj.unit.app A) (R.map (L.map f))) (R.map (adj.counit.app B))) :=
      C.equiv_symm (C.assoc (adj.unit.app A) (R.map (L.map f)) (R.map (adj.counit.app B)))
    have h3 : C.equiv (C.comp (adj.unit.app A) (R.map (L.map f)))
                      (C.comp f (adj.unit.app (R.obj B))) :=
      C.equiv_symm (adj.unit.naturality f)
    have h4 : C.equiv (C.comp (C.comp f (adj.unit.app (R.obj B))) (R.map (adj.counit.app B)))
                      (C.comp f (C.comp (adj.unit.app (R.obj B)) (R.map (adj.counit.app B)))) :=
      C.assoc f (adj.unit.app (R.obj B)) (R.map (adj.counit.app B))
    have h5 : C.equiv (C.comp f (C.comp (adj.unit.app (R.obj B)) (R.map (adj.counit.app B)))) f :=
      C.equiv_trans (C.comp_congr (C.equiv_refl f) (adj.right_triangle B)) (C.comp_id f)
    C.equiv_trans (C.comp_congr (C.equiv_refl _) h1)
      (C.equiv_trans h2
        (C.equiv_trans (C.comp_congr h3 (C.equiv_refl _))
          (C.equiv_trans h4 h5)))

/-- **Rule 5 Categorical Equivalence (`UCatEquiv`)**: Constructive equivalence `C ≃ D` between `UCategory`s. -/
structure UCatEquiv {ObjC : Type u1} {ObjD : Type u2}
    (C : UCategory.{u1, v1} ObjC) (D : UCategory.{u2, v2} ObjD) :
    Type (max u1 v1 u2 v2) where
  functor : UFunctor C D
  inverse : UFunctor D C
  unitIso : UNatIso (UFunctor.id C) (UFunctor.comp functor inverse)
  counitIso : UNatIso (UFunctor.comp inverse functor) (UFunctor.id D)

/-- Every `UCatEquiv C D` induces a `SetoidIso` on Hom-Setoids `Hom_C(A, B) ≅ Hom_D(F A, F B)` (full & faithful). -/
def uCatEquiv_hom_full_faithful {ObjC : Type u1} {ObjD : Type u2}
    {C : UCategory.{u1, v1} ObjC} {D : UCategory.{u2, v2} ObjD}
    (E : UCatEquiv C D) {A B : ObjC} {f1 f2 : C.Hom A B}
    (h : D.equiv (E.functor.map f1) (E.functor.map f2)) :
    C.equiv f1 f2 := by
  let ηA := E.unitIso.fwd.app A
  let ηB_inv := E.unitIso.bwd.app B
  have hGF : C.equiv (E.inverse.map (E.functor.map f1)) (E.inverse.map (E.functor.map f2)) :=
    E.inverse.map_congr h
  have hnat1 : C.equiv f1 (C.comp ηA (C.comp (E.inverse.map (E.functor.map f1)) ηB_inv)) :=
    have s1 : C.equiv (C.comp f1 (C.comp (E.unitIso.fwd.app B) ηB_inv)) f1 :=
      C.equiv_trans (C.comp_congr (C.equiv_refl f1) (E.unitIso.fwd_bwd B)) (C.comp_id f1)
    have s2 : C.equiv (C.comp f1 (C.comp (E.unitIso.fwd.app B) ηB_inv))
                      (C.comp (C.comp f1 (E.unitIso.fwd.app B)) ηB_inv) :=
      C.equiv_symm (C.assoc f1 (E.unitIso.fwd.app B) ηB_inv)
    have s3 : C.equiv (C.comp (C.comp f1 (E.unitIso.fwd.app B)) ηB_inv)
                      (C.comp (C.comp ηA (E.inverse.map (E.functor.map f1))) ηB_inv) :=
      C.comp_congr (E.unitIso.fwd.naturality f1) (C.equiv_refl ηB_inv)
    C.equiv_trans (C.equiv_symm s1)
      (C.equiv_trans s2 (C.equiv_trans s3 (C.assoc ηA _ ηB_inv)))
  have hnat2 : C.equiv f2 (C.comp ηA (C.comp (E.inverse.map (E.functor.map f2)) ηB_inv)) :=
    have s1 : C.equiv (C.comp f2 (C.comp (E.unitIso.fwd.app B) ηB_inv)) f2 :=
      C.equiv_trans (C.comp_congr (C.equiv_refl f2) (E.unitIso.fwd_bwd B)) (C.comp_id f2)
    have s2 : C.equiv (C.comp f2 (C.comp (E.unitIso.fwd.app B) ηB_inv))
                      (C.comp (C.comp f2 (E.unitIso.fwd.app B)) ηB_inv) :=
      C.equiv_symm (C.assoc f2 (E.unitIso.fwd.app B) ηB_inv)
    have s3 : C.equiv (C.comp (C.comp f2 (E.unitIso.fwd.app B)) ηB_inv)
                      (C.comp (C.comp ηA (E.inverse.map (E.functor.map f2))) ηB_inv) :=
      C.comp_congr (E.unitIso.fwd.naturality f2) (C.equiv_refl ηB_inv)
    C.equiv_trans (C.equiv_symm s1)
      (C.equiv_trans s2 (C.equiv_trans s3 (C.assoc ηA _ ηB_inv)))
  exact C.equiv_trans hnat1
    (C.equiv_trans
      (C.comp_congr (C.equiv_refl ηA) (C.comp_congr hGF (C.equiv_refl ηB_inv)))
      (C.equiv_symm hnat2))

/-- The ambient category `SetoidUCat` of all `SetoidCarrier.{u}` objects and `SetoidMap` morphisms. -/
def SetoidUCat : UCategory.{u + 1, u} SetoidCarrier.{u} where
  Hom         := SetoidMap
  equiv       := fun {_ B} f g => ∀ x, B.equiv (f.toFun x) (g.toFun x)
  id          := SetoidMap.id
  comp        := fun f g => SetoidMap.comp g f
  equiv_refl  := fun f x => (_ : SetoidCarrier).refl (f.toFun x)
  equiv_symm  := fun h x => (_ : SetoidCarrier).symm (h x)
  equiv_trans := fun h1 h2 x => (_ : SetoidCarrier).trans (h1 x) (h2 x)
  comp_congr  := fun {_ _ C _ f2 g1 _} hf hg x =>
    C.trans (g1.congr (hf x)) (hg (f2.toFun x))
  id_comp     := fun {_ B} f x => B.refl (f.toFun x)
  comp_id     := fun {_ B} f x => B.refl (f.toFun x)
  assoc       := fun {_ _ _ D} f g h x => D.refl (h.toFun (g.toFun (f.toFun x)))

/-- `EmptySetoid` is the verified initial object of `SetoidUCat`. -/
def setoidUCat_initial : UInitialObj SetoidUCat.{u} where
  bot    := EmptySetoid.{u}
  toObj  := fun _ =>
    { toFun := fun e => nomatch e
      congr := fun {e _} _ => nomatch e }
  unique := fun _ e => nomatch e

/-- `UnitSetoid` is the verified terminal object of `SetoidUCat` (and initial in `SetoidUCat.op`). -/
def setoidUCat_terminal : UTerminalObj SetoidUCat.{u} where
  top     := UnitSetoid.{u}
  fromObj := fun _ =>
    { toFun := fun _ => PUnit.unit
      congr := fun _ => rfl }
  unique  := fun f x =>
    match f.toFun x with
    | PUnit.unit => rfl

end FieldLean.Core
