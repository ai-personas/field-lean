set_option autoImplicit false

/-!
# FieldLean.Core.Meta.SetoidSIP — Zero-Axiom Setoid Ambient Base & Constructive Structure Identity

Foundational `Init`-only layer for universal constructive mathematics (`0` kernel axioms, `0` `simp`):
1. `SetoidCarrier`: unifies discrete types (`DiscreteSetoid`, `=`) and continuum/quotient systems (`≈`).
2. `QuotientSetoid`, `SubSetoid`, `KerSetoid`, and the **Zero-Axiom First Isomorphism Theorem**
   (`first_isomorphism_setoid_iso`: `KerSetoid f ≅ ImSubSetoid f` without `Quot.sound`).
3. Cartesian-closed & coproduct combinators (`SetoidProd`, `SetoidSum`, `SetoidPi`, `SetoidFun`)
   replacing `funext` with explicit pointwise `SetoidMap` equivalence.
4. Compositional `ExtPred` (`Prop`) and `ExtWitness` (`Type` partial-operation domain witnesses
   without `Classical.choice`), powering **Rule 5 (Constructive Structure Identity Transport)** across
   arbitrary nested quantifiers (`∀`, `∃`, `∧`, `∨`, `→`, `¬`, `↔`).
-/

namespace FieldLean.Core

universe u v w u1 u2

/-- Universal constructive carrier pairing a raw type with an explicit Setoid equivalence relation. -/
structure SetoidCarrier : Type (u + 1) where
  Carrier : Type u
  equiv   : Carrier → Carrier → Prop
  refl    : ∀ x : Carrier, equiv x x
  symm    : ∀ {x y : Carrier}, equiv x y → equiv y x
  trans   : ∀ {x y z : Carrier}, equiv x y → equiv y z → equiv x z

/-- Faithful embedding of any discrete Lean type `(α, =)` into `SetoidCarrier`.
    Marked `abbrev` so `(DiscreteSetoid α).Carrier` reduces transparently to `α` during typeclass synthesis. -/
abbrev DiscreteSetoid (α : Type u) : SetoidCarrier.{u} where
  Carrier := α
  equiv   := Eq
  refl    := fun _ => rfl
  symm    := Eq.symm
  trans   := Eq.trans

/-- Terminal one-point `SetoidCarrier` on `PUnit`. -/
def UnitSetoid : SetoidCarrier.{u} :=
  DiscreteSetoid PUnit.{u + 1}

/-- Initial empty `SetoidCarrier` on `PEmpty`. -/
def EmptySetoid : SetoidCarrier.{u} :=
  DiscreteSetoid PEmpty.{u + 1}

/-- Zero-axiom quotient of `A : SetoidCarrier` by any coarser equivalence relation `rel`
    (`A.equiv x y → rel x y`), eliminating `Quot.sound` by coarsening equivalence in place. -/
def QuotientSetoid (A : SetoidCarrier.{u}) (rel : A.Carrier → A.Carrier → Prop)
    (hrefl : ∀ x, rel x x)
    (hsymm : ∀ {x y}, rel x y → rel y x)
    (htrans : ∀ {x y z}, rel x y → rel y z → rel x z) : SetoidCarrier.{u} where
  Carrier := A.Carrier
  equiv   := rel
  refl    := hrefl
  symm    := hsymm
  trans   := htrans

/-- Structure-preserving morphism between `SetoidCarrier`s. -/
structure SetoidMap (A : SetoidCarrier.{u}) (B : SetoidCarrier.{v}) : Type (max u v) where
  toFun : A.Carrier → B.Carrier
  congr : ∀ {x y : A.Carrier}, A.equiv x y → B.equiv (toFun x) (toFun y)

namespace SetoidMap

/-- Identity `SetoidMap` on `A`. -/
def id (A : SetoidCarrier.{u}) : SetoidMap A A where
  toFun := fun x => x
  congr := fun h => h

/-- Composition `g ∘ f` of `SetoidMap` morphisms. -/
def comp {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}} {C : SetoidCarrier.{w}}
    (g : SetoidMap B C) (f : SetoidMap A B) : SetoidMap A C where
  toFun := fun x => g.toFun (f.toFun x)
  congr := fun h => g.congr (f.congr h)

/-- Canonical quotient projection `A → QuotientSetoid A rel` whenever `rel` coarsens `A.equiv`. -/
def mkQuot {A : SetoidCarrier.{u}} {rel : A.Carrier → A.Carrier → Prop}
    (hcoarse : ∀ {x y}, A.equiv x y → rel x y)
    (hrefl : ∀ x, rel x x)
    (hsymm : ∀ {x y}, rel x y → rel y x)
    (htrans : ∀ {x y z}, rel x y → rel y z → rel x z) :
    SetoidMap A (QuotientSetoid A rel hrefl hsymm htrans) where
  toFun := fun x => x
  congr := hcoarse

/-- Universal Quotient Factor Theorem (`0 Quot.sound`): any `f : A → B` respecting `rel`
    descends uniquely to `QuotientSetoid A rel → B`. -/
def liftQuot {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    {rel : A.Carrier → A.Carrier → Prop}
    (hrefl : ∀ x, rel x x)
    (hsymm : ∀ {x y}, rel x y → rel y x)
    (htrans : ∀ {x y z}, rel x y → rel y z → rel x z)
    (f : SetoidMap A B)
    (hresp : ∀ {x y}, rel x y → B.equiv (f.toFun x) (f.toFun y)) :
    SetoidMap (QuotientSetoid A rel hrefl hsymm htrans) B where
  toFun := f.toFun
  congr := hresp

end SetoidMap

/-- Product of two `SetoidCarrier`s. -/
def SetoidProd (A : SetoidCarrier.{u}) (B : SetoidCarrier.{v}) : SetoidCarrier.{max u v} where
  Carrier := A.Carrier × B.Carrier
  equiv   := fun p q => A.equiv p.1 q.1 ∧ B.equiv p.2 q.2
  refl    := fun p => ⟨A.refl p.1, B.refl p.2⟩
  symm    := fun h => ⟨A.symm h.1, B.symm h.2⟩
  trans   := fun h1 h2 => ⟨A.trans h1.1 h2.1, B.trans h1.2 h2.2⟩

/-- Disjoint sum (coproduct) of two `SetoidCarrier`s. -/
def SetoidSum (A : SetoidCarrier.{u}) (B : SetoidCarrier.{v}) : SetoidCarrier.{max u v} where
  Carrier := Sum A.Carrier B.Carrier
  equiv   := fun s1 s2 =>
    match s1, s2 with
    | .inl a1, .inl a2 => A.equiv a1 a2
    | .inr b1, .inr b2 => B.equiv b1 b2
    | .inl _,  .inr _  => False
    | .inr _,  .inl _  => False
  refl    := fun s => match s with | .inl a => A.refl a | .inr b => B.refl b
  symm    := fun {s1 s2} h =>
    match s1, s2 with
    | .inl _, .inl _ => A.symm h
    | .inr _, .inr _ => B.symm h
    | .inl _, .inr _ => False.elim h
    | .inr _, .inl _ => False.elim h
  trans   := fun {s1 s2 s3} h1 h2 =>
    match s1, s2, s3 with
    | .inl _, .inl _, .inl _ => A.trans h1 h2
    | .inr _, .inr _, .inr _ => B.trans h1 h2
    | .inl _, .inr _, _      => False.elim h1
    | .inr _, .inl _, _      => False.elim h1
    | .inl _, .inl _, .inr _ => False.elim h2
    | .inr _, .inr _, .inl _ => False.elim h2

/-- Dependent / indexed product `∏ i, F i` of `SetoidCarrier`s (`0 funext`). -/
def SetoidPi (I : Type u) (F : I → SetoidCarrier.{v}) : SetoidCarrier.{max u v} where
  Carrier := (i : I) → (F i).Carrier
  equiv   := fun f g => ∀ i : I, (F i).equiv (f i) (g i)
  refl    := fun f i => (F i).refl (f i)
  symm    := fun h i => (F i).symm (h i)
  trans   := fun h1 h2 i => (F i).trans (h1 i) (h2 i)

/-- Internal exponential Hom-Setoid `B^A` making `SetoidCarrier` Cartesian Closed (`0 funext`). -/
def SetoidFun (A : SetoidCarrier.{u}) (B : SetoidCarrier.{v}) : SetoidCarrier.{max u v} where
  Carrier := SetoidMap A B
  equiv   := fun f g => ∀ x : A.Carrier, B.equiv (f.toFun x) (g.toFun x)
  refl    := fun f x => B.refl (f.toFun x)
  symm    := fun h x => B.symm (h x)
  trans   := fun h1 h2 x => B.trans (h1 x) (h2 x)

/-- Constructive Setoid Isomorphism (zero-axiom replacement for Univalence). -/
structure SetoidIso (A : SetoidCarrier.{u}) (B : SetoidCarrier.{v}) : Type (max u v) where
  fwd       : SetoidMap A B
  bwd       : SetoidMap B A
  left_inv  : ∀ x : A.Carrier, A.equiv (bwd.toFun (fwd.toFun x)) x
  right_inv : ∀ y : B.Carrier, B.equiv (fwd.toFun (bwd.toFun y)) y

namespace SetoidIso

/-- Reflexivity of `SetoidIso`. -/
def refl (A : SetoidCarrier.{u}) : SetoidIso A A where
  fwd       := SetoidMap.id A
  bwd       := SetoidMap.id A
  left_inv  := A.refl
  right_inv := A.refl

/-- Symmetry of `SetoidIso`. -/
def symm {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}} (e : SetoidIso A B) : SetoidIso B A where
  fwd       := e.bwd
  bwd       := e.fwd
  left_inv  := e.right_inv
  right_inv := e.left_inv

/-- Transitivity of `SetoidIso`. -/
def trans {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}} {C : SetoidCarrier.{w}}
    (e1 : SetoidIso A B) (e2 : SetoidIso B C) : SetoidIso A C where
  fwd       := SetoidMap.comp e2.fwd e1.fwd
  bwd       := SetoidMap.comp e1.bwd e2.bwd
  left_inv  := fun x =>
    A.trans (e1.bwd.congr (e2.left_inv (e1.fwd.toFun x))) (e1.left_inv x)
  right_inv := fun z =>
    C.trans (e2.fwd.congr (e1.right_inv (e2.bwd.toFun z))) (e2.right_inv z)

/-- Cartesian Closed Currying Isomorphism: `SetoidFun (A × B) C ≅ SetoidFun A (SetoidFun B C)` (`0 funext`). -/
def curryIso (A : SetoidCarrier.{u}) (B : SetoidCarrier.{v}) (C : SetoidCarrier.{w}) :
    SetoidIso (SetoidFun (SetoidProd A B) C) (SetoidFun A (SetoidFun B C)) where
  fwd :=
    { toFun := fun f =>
        { toFun := fun a =>
            { toFun := fun b => f.toFun (a, b)
              congr := fun hb => f.congr ⟨A.refl a, hb⟩ }
          congr := fun ha b => f.congr ⟨ha, B.refl b⟩ }
      congr := fun hfg a b => hfg (a, b) }
  bwd :=
    { toFun := fun g =>
        { toFun := fun p => (g.toFun p.1).toFun p.2
          congr := fun {p q} hpq =>
            C.trans (g.congr hpq.1 p.2) ((g.toFun q.1).congr hpq.2) }
      congr := fun hgh p => hgh p.1 p.2 }
  left_inv  := fun f p => C.refl (f.toFun p)
  right_inv := fun g a b => C.refl ((g.toFun a).toFun b)

end SetoidIso

/-- Kernel Setoid of a morphism `f : A → B`, identifying `x, y : A` iff `f x ≈_B f y`. -/
def KerSetoid {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}} (f : SetoidMap A B) :
    SetoidCarrier.{u} :=
  QuotientSetoid A (fun x y => B.equiv (f.toFun x) (f.toFun y))
    (fun x => B.refl (f.toFun x))
    (fun h => B.symm h)
    (fun h1 h2 => B.trans h1 h2)

/-- Constructive image Setoid `{ y : B // ∃ x : A, f x ≈ y }` with witness-carrying elements
    so the inverse map `Im → Ker` extracts `x : A` without `Classical.choice`! -/
def ImSetoid {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}} (f : SetoidMap A B) :
    SetoidCarrier.{max u v} where
  Carrier := Sigma (fun a : A.Carrier => { b : B.Carrier // B.equiv (f.toFun a) b })
  equiv   := fun u v => B.equiv u.2.1 v.2.1
  refl    := fun u => B.refl u.2.1
  symm    := fun h => B.symm h
  trans   := fun h1 h2 => B.trans h1 h2

/-- **Zero-Axiom First Isomorphism Theorem (`first_isomorphism_setoid_iso`)**:
    For EVERY `SetoidMap f : A → B`, `KerSetoid f` is constructively Setoid-isomorphic
    to `ImSetoid f` (`0 Quot.sound`, `0 Classical.choice`, `0 propext`). -/
def first_isomorphism_setoid_iso {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    (f : SetoidMap A B) : SetoidIso (KerSetoid f) (ImSetoid f) where
  fwd :=
    { toFun := fun a => ⟨a, ⟨f.toFun a, B.refl (f.toFun a)⟩⟩
      congr := fun h => h }
  bwd :=
    { toFun := fun u => u.1
      congr := fun {u v} huv =>
        B.trans u.2.2 (B.trans huv (B.symm v.2.2)) }
  left_inv  := fun a => B.refl (f.toFun a)
  right_inv := fun u => u.2.2

/-- Representation-independent `Prop` predicate respecting a carrier's Setoid equivalence. -/
structure ExtPred (A : SetoidCarrier.{u}) : Type u where
  holds : A.Carrier → Prop
  resp  : ∀ {x y : A.Carrier}, A.equiv x y → (holds x ↔ holds y)

namespace ExtPred

def top (A : SetoidCarrier.{u}) : ExtPred A where
  holds := fun _ => True
  resp  := fun _ => ⟨fun h => h, fun h => h⟩

def bot (A : SetoidCarrier.{u}) : ExtPred A where
  holds := fun _ => False
  resp  := fun _ => ⟨fun h => h, fun h => h⟩

def and {A : SetoidCarrier.{u}} (P Q : ExtPred A) : ExtPred A where
  holds := fun x => P.holds x ∧ Q.holds x
  resp  := fun h =>
    ⟨fun ⟨hp, hq⟩ => ⟨(P.resp h).mp hp, (Q.resp h).mp hq⟩,
     fun ⟨hp, hq⟩ => ⟨(P.resp h).mpr hp, (Q.resp h).mpr hq⟩⟩

def or {A : SetoidCarrier.{u}} (P Q : ExtPred A) : ExtPred A where
  holds := fun x => P.holds x ∨ Q.holds x
  resp  := fun h =>
    ⟨fun hpq => match hpq with
      | .inl hp => .inl ((P.resp h).mp hp)
      | .inr hq => .inr ((Q.resp h).mp hq),
     fun hpq => match hpq with
      | .inl hp => .inl ((P.resp h).mpr hp)
      | .inr hq => .inr ((Q.resp h).mpr hq)⟩

def imp {A : SetoidCarrier.{u}} (P Q : ExtPred A) : ExtPred A where
  holds := fun x => P.holds x → Q.holds x
  resp  := fun h =>
    ⟨fun hpq hp => (Q.resp h).mp (hpq ((P.resp h).mpr hp)),
     fun hpq hp => (Q.resp h).mpr (hpq ((P.resp h).mp hp))⟩

def not {A : SetoidCarrier.{u}} (P : ExtPred A) : ExtPred A :=
  imp P (bot A)

def iffPred {A : SetoidCarrier.{u}} (P Q : ExtPred A) : ExtPred A :=
  and (imp P Q) (imp Q P)

/-- Contravariant pullback of an `ExtPred` along any `SetoidMap`. -/
def pullback {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    (f : SetoidMap A B) (Q : ExtPred B) : ExtPred A where
  holds := fun x => Q.holds (f.toFun x)
  resp  := fun h => Q.resp (f.congr h)

/-- Covariant pushforward of an `ExtPred` across a `SetoidIso`. -/
def push {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    (iso : SetoidIso A B) (P : ExtPred A) : ExtPred B :=
  pullback iso.bwd P

/-- Universal quantification over the second factor of `SetoidProd A B` preserves `ExtPred`. -/
def forallSnd {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    (R : ExtPred (SetoidProd A B)) : ExtPred A where
  holds := fun a => ∀ b : B.Carrier, R.holds (a, b)
  resp  := fun ha =>
    ⟨fun h b => (R.resp ⟨ha, B.refl b⟩).mp (h b),
     fun h b => (R.resp ⟨ha, B.refl b⟩).mpr (h b)⟩

/-- Existential quantification over the second factor of `SetoidProd A B` preserves `ExtPred`. -/
def existsSnd {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    (R : ExtPred (SetoidProd A B)) : ExtPred A where
  holds := fun a => ∃ b : B.Carrier, R.holds (a, b)
  resp  := fun ha =>
    ⟨fun ⟨b, hb⟩ => ⟨b, (R.resp ⟨ha, B.refl b⟩).mp hb⟩,
     fun ⟨b, hb⟩ => ⟨b, (R.resp ⟨ha, B.refl b⟩).mpr hb⟩⟩

end ExtPred

/-- **Rule 5a (`transport_forall_iff`)**: Universal theorems transfer 100% bidirectionally across `SetoidIso`. -/
theorem transport_forall_iff {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    (iso : SetoidIso A B) (P : ExtPred A) :
    (∀ x : A.Carrier, P.holds x) ↔ (∀ y : B.Carrier, (P.push iso).holds y) :=
  ⟨fun hA y => hA (iso.bwd.toFun y),
   fun hB x => (P.resp (iso.left_inv x)).mp (hB (iso.fwd.toFun x))⟩

/-- **Rule 5b (`transport_exists_iff`)**: Existential theorems transfer 100% bidirectionally across `SetoidIso`. -/
theorem transport_exists_iff {A : SetoidCarrier.{u}} {B : SetoidCarrier.{v}}
    (iso : SetoidIso A B) (P : ExtPred A) :
    (∃ x : A.Carrier, P.holds x) ↔ (∃ y : B.Carrier, (P.push iso).holds y) :=
  ⟨fun ⟨x, hx⟩ => ⟨iso.fwd.toFun x, (P.resp (iso.left_inv x)).mpr hx⟩,
   fun ⟨y, hy⟩ => ⟨iso.bwd.toFun y, hy⟩⟩

/-- Product `SetoidIso` induced by `isoA : A₁ ≅ A₂` and `isoB : B₁ ≅ B₂`. -/
def SetoidIso.prod {A1 : SetoidCarrier.{u1}} {A2 : SetoidCarrier.{u2}}
    {B1 : SetoidCarrier.{v}} {B2 : SetoidCarrier.{w}}
    (eA : SetoidIso A1 A2) (eB : SetoidIso B1 B2) :
    SetoidIso (SetoidProd A1 B1) (SetoidProd A2 B2) where
  fwd :=
    { toFun := fun p => (eA.fwd.toFun p.1, eB.fwd.toFun p.2)
      congr := fun hp => ⟨eA.fwd.congr hp.1, eB.fwd.congr hp.2⟩ }
  bwd :=
    { toFun := fun q => (eA.bwd.toFun q.1, eB.bwd.toFun q.2)
      congr := fun hq => ⟨eA.bwd.congr hq.1, eB.bwd.congr hq.2⟩ }
  left_inv  := fun p => ⟨eA.left_inv p.1, eB.left_inv p.2⟩
  right_inv := fun q => ⟨eA.right_inv q.1, eB.right_inv q.2⟩

/-- **Rule 5c (`transport_forall_exists_iff`)**: Alternating two-quantifier `∀ x, ∃ y, R(x, y)` theorems
    (e.g., inverse existence, Bezout, limits, path lifting) transfer 100% across `SetoidIso`. -/
theorem transport_forall_exists_iff
    {A1 : SetoidCarrier.{u1}} {A2 : SetoidCarrier.{u2}}
    {B1 : SetoidCarrier.{v}} {B2 : SetoidCarrier.{w}}
    (eA : SetoidIso A1 A2) (eB : SetoidIso B1 B2)
    (R : ExtPred (SetoidProd A1 B1)) :
    (∀ a : A1.Carrier, ∃ b : B1.Carrier, R.holds (a, b)) ↔
    (∀ a' : A2.Carrier, ∃ b' : B2.Carrier, (R.push (SetoidIso.prod eA eB)).holds (a', b')) := by
  constructor
  · intro h a'
    let ⟨b, hb⟩ := h (eA.bwd.toFun a')
    exact ⟨eB.fwd.toFun b,
      (R.resp ⟨A1.refl (eA.bwd.toFun a'), eB.left_inv b⟩).mpr hb⟩
  · intro h' a
    let ⟨b', hb'⟩ := h' (eA.fwd.toFun a)
    exact ⟨eB.bwd.toFun b',
      (R.resp ⟨eA.left_inv a, B1.refl (eB.bwd.toFun b')⟩).mp hb'⟩

/-- `Type`-valued constructive domain witness family (for Partial Horn Theories: `x # 0 → inv x`,
    `Pos x → ln x`, `CauchyMod f → lim f`) equipped with a witness-guarded partial operation
    that is invariant under `A.equiv` (`0 Classical.choice`). -/
structure PartialSetoidOp (A : SetoidCarrier.{u}) (B : SetoidCarrier.{v}) : Type (max u v (w + 1)) where
  Dom      : A.Carrier → Type w
  eval     : (x : A.Carrier) → Dom x → B.Carrier
  eval_congr : ∀ {x y : A.Carrier} (hx : Dom x) (hy : Dom y),
    A.equiv x y → B.equiv (eval x hx) (eval y hy)

/-- Transport a `PartialSetoidOp` across `SetoidIso`s `eA : A₁ ≅ A₂` and `eB : B₁ ≅ B₂`
    preserving full `Type`-level computability with zero `Classical.choice`. -/
def PartialSetoidOp.transport
    {A1 : SetoidCarrier.{u1}} {A2 : SetoidCarrier.{u2}}
    {B1 : SetoidCarrier.{v}} {B2 : SetoidCarrier.{w}}
    (eA : SetoidIso A1 A2) (eB : SetoidIso B1 B2)
    (op : PartialSetoidOp.{u1, v, u} A1 B1) :
    PartialSetoidOp.{u2, w, u} A2 B2 where
  Dom := fun a2 => op.Dom (eA.bwd.toFun a2)
  eval := fun a2 h2 => eB.fwd.toFun (op.eval (eA.bwd.toFun a2) h2)
  eval_congr := fun hx hy h =>
    eB.fwd.congr (op.eval_congr hx hy (eA.bwd.congr h))

/-- Round-trip coherence of transported `PartialSetoidOp` evaluation across `SetoidIso`. -/
theorem partialSetoidOp_transport_spec
    {A1 : SetoidCarrier.{u1}} {A2 : SetoidCarrier.{u2}}
    {B1 : SetoidCarrier.{v}} {B2 : SetoidCarrier.{w}}
    (eA : SetoidIso A1 A2) (eB : SetoidIso B1 B2)
    (op : PartialSetoidOp.{u1, v, u} A1 B1)
    (a1 : A1.Carrier) (ha1 : op.Dom a1)
    (ha2 : (op.transport eA eB).Dom (eA.fwd.toFun a1)) :
    B2.equiv ((op.transport eA eB).eval (eA.fwd.toFun a1) ha2)
             (eB.fwd.toFun (op.eval a1 ha1)) :=
  eB.fwd.congr (op.eval_congr ha2 ha1 (eA.left_inv a1))

/-- Zero-axiom constructive `if-then-else` positive branch reduction (`0 propext`). -/
theorem uIte_pos {α : Type u} {P : Prop} [inst : Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp h)

/-- Zero-axiom constructive `if-then-else` negative branch reduction (`0 propext`). -/
theorem uIte_neg {α : Type u} {P : Prop} [inst : Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

end FieldLean.Core
