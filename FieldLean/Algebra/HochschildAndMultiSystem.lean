import FieldLean.Algebra.SymmetricMonoidalCategory

set_option autoImplicit false

namespace AxiomaticCircuits

universe u v u1 v1 u2 v2

/-!
================================================================================
UNIVERSAL MULTI-MATH-SYSTEM CATEGORICAL ENGINE (`FieldLean.UniversalMath`)
================================================================================
Stock Lean 4.15.0 (`Init`-only) Setoid-enriched categorical foundation that is
NOT tied to a single mathematical system (`OrderedField F`), adapting cleanly to
ANY mathematical system while connecting six distinct mathematical systems inside
ONE zero-axiom proof graph:

  1. Carrier-Free Braided (non-involutive Artin braids `σ² ≠ id`), Symmetric,
     Dagger (`†`), and Traced (`Tr`) Setoid E-Categories (`UnivBraidedMonoidalECat`,
     `UnivDaggerECat`, `UnivTracedMonoidalECat`).
  2. Type-Indexed Relational Port/State Category `UnivOpenRel S A B` over ANY
     carrier type `S : Type u` with `Sum`-monoidal tensor, involutive braiding,
     dagger reversal, Conway/Joyal-Street-Verity feedback trace (including yanking
     `Tr(σ_{A,A}) ≈ id_A` and sliding), Bridge E-Functor to `m177_ExtOpenPortRel`,
     and Universal Base-Change Pushforward/Pullback across mathematical systems.
  3. Minimal System-Agnostic Semiring (`UnivSemiringCore S`) & Commutative Ring
     (`m177_CommRingCore R`) Graph Cochain & Adjoint-Defect Calculus:
     Discrete Green-Gauss / Tellegen Cohomology (`⟨δφ, J⟩ + ⟨φ, ∂J⟩ = 0`),
     Functorial Cochain Pullback Naturality along `m177_CircuitGraphHom`, and
     Universal Adjoint-Defect Conservation Dichotomy.
  4. Six Connected Mathematical Systems in One Zero-Axiom Proof System:
     - System 1: Boolean Logic/Reachability Semiring (`Bool`, `or`/`and`)
     - System 2: Tropical Min-Plus Timing/Routing Semiring (`TropNat`, `min`/`+`)
                 with exact semiring embedding & retraction `Bool ⇄ TropNat`
     - System 3: Constructive Grothendieck Signed Integers (`ZPair`, `(ℕ × ℕ, ≈)`)
                 with initial Setoid-ring evaluation homomorphism `ZPair → R`
     - System 4: Finite Galois Field (`GF5`, `𝔽₅`, characteristic-5 projection)
     - System 5: Complex Quadratic Phasor/Quantum Field (`ComplexExt F`)
     - System 6: Constructive Real Ordered Field (`OrderedField F`)

Axioms: ZERO (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`).
================================================================================
-/

/-! ### Part 1: Braided (Non-Involutive), Dagger & Traced Setoid E-Categories -/

/-- Braided Monoidal Setoid E-Category WITHOUT `braid_involutive`, accommodating
    both non-Abelian topological anyon Artin braids (`M117–M119`, `σ² ≠ id`) and
    dissipative charge/flux braids (`M136–M138`) alongside symmetric wire swaps. -/
structure UnivBraidedMonoidalECat {Obj : Type u} (C : m177_ECategory.{u, v} Obj) where
  tensorObj : Obj → Obj → Obj
  unitObj : Obj
  tensorHom : {A1 B1 A2 B2 : Obj} → C.Hom A1 B1 → C.Hom A2 B2 →
    C.Hom (tensorObj A1 A2) (tensorObj B1 B2)
  tensor_congr : {A1 B1 A2 B2 : Obj} →
    ∀ {f1 f2 : C.Hom A1 B1} {g1 g2 : C.Hom A2 B2},
      C.equiv f1 f2 → C.equiv g1 g2 → C.equiv (tensorHom f1 g1) (tensorHom f2 g2)
  tensor_id : ∀ (A1 A2 : Obj),
    C.equiv (tensorHom (C.id A1) (C.id A2)) (C.id (tensorObj A1 A2))
  tensor_comp : {A1 B1 D1 A2 B2 D2 : Obj} →
    ∀ (f1 : C.Hom A1 B1) (g1 : C.Hom B1 D1) (f2 : C.Hom A2 B2) (g2 : C.Hom B2 D2),
      C.equiv (C.comp (tensorHom f1 f2) (tensorHom g1 g2))
              (tensorHom (C.comp f1 g1) (C.comp f2 g2))
  braid : (A B : Obj) → C.Hom (tensorObj A B) (tensorObj B A)
  braid_natural : {A1 B1 A2 B2 : Obj} →
    ∀ (f : C.Hom A1 B1) (g : C.Hom A2 B2),
      C.equiv (C.comp (tensorHom f g) (braid B1 B2))
              (C.comp (braid A1 A2) (tensorHom g f))

/-- Forgetful projection: every `m177_SymMonoidalECat` is a `UnivBraidedMonoidalECat`. -/
def univSymToBraided {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : m177_SymMonoidalECat C) : UnivBraidedMonoidalECat C where
  tensorObj := M.tensorObj
  unitObj := M.unitObj
  tensorHom := M.tensorHom
  tensor_congr := M.tensor_congr
  tensor_id := M.tensor_id
  tensor_comp := M.tensor_comp
  braid := M.braid
  braid_natural := M.braid_natural

/-- Double-braid monodromy operator `μ_{A,B} = σ_{A,B} ≫ σ_{B,A}` measuring topological
    departure from symmetric monoidal involution (`μ_{A,B} ≈ id` iff symmetric). -/
def univDoubleBraid {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (B : UnivBraidedMonoidalECat C) (A D : Obj) :
    C.Hom (B.tensorObj A D) (B.tensorObj A D) :=
  C.comp (B.braid A D) (B.braid D A)

/-- **Theorem UM.1 (`univ_braid_double_natural`)**:
    Double-braid monodromy `σ_{A,B} ≫ σ_{B,A}` is natural in both tensor arguments
    in ANY `UnivBraidedMonoidalECat` (even when `σ² ≠ id`). -/
theorem univ_braid_double_natural {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (B : UnivBraidedMonoidalECat C) {A1 B1 A2 B2 : Obj}
    (f : C.Hom A1 B1) (g : C.Hom A2 B2) :
    C.equiv
      (C.comp (B.tensorHom f g) (univDoubleBraid B B1 B2))
      (C.comp (univDoubleBraid B A1 A2) (B.tensorHom f g)) := by
  unfold univDoubleBraid
  have h1 := C.equiv_symm (C.assoc (B.tensorHom f g) (B.braid B1 B2) (B.braid B2 B1))
  have h2 := C.comp_congr (B.braid_natural f g) (C.equiv_refl (B.braid B2 B1))
  have h3 := C.assoc (B.braid A1 A2) (B.tensorHom g f) (B.braid B2 B1)
  have h4 := C.comp_congr (C.equiv_refl (B.braid A1 A2)) (B.braid_natural g f)
  have h5 := C.equiv_symm (C.assoc (B.braid A1 A2) (B.braid A2 A1) (B.tensorHom f g))
  exact C.equiv_trans h1 (C.equiv_trans h2 (C.equiv_trans h3 (C.equiv_trans h4 h5)))

/-- **Theorem UM.2 (`univ_sym_double_braid_trivial`)**:
    In any symmetric monoidal E-category `m177_SymMonoidalECat`, the double-braid
    monodromy collapses to the identity (`μ_{A,B} ≈ id`). -/
theorem univ_sym_double_braid_trivial {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (M : m177_SymMonoidalECat C) (A D : Obj) :
    C.equiv (univDoubleBraid (univSymToBraided M) A D) (C.id (M.tensorObj A D)) :=
  M.braid_involutive A D

/-- Contravariant involutive Dagger (`†`) Setoid E-Category for port reversal,
    adjoint operators, and time-reversal reciprocity. -/
structure UnivDaggerECat {Obj : Type u} (C : m177_ECategory.{u, v} Obj) where
  dagger : {A B : Obj} → C.Hom A B → C.Hom B A
  dagger_congr : {A B : Obj} → ∀ {f g : C.Hom A B},
    C.equiv f g → C.equiv (dagger f) (dagger g)
  dagger_id : ∀ A : Obj, C.equiv (dagger (C.id A)) (C.id A)
  dagger_comp : {A B D : Obj} → ∀ (f : C.Hom A B) (g : C.Hom B D),
    C.equiv (dagger (C.comp f g)) (C.comp (dagger g) (dagger f))
  dagger_involutive : {A B : Obj} → ∀ f : C.Hom A B,
    C.equiv (dagger (dagger f)) f

/-- **Theorem UM.3 (`univ_dagger_preserves_eiso`)**:
    In any `UnivDaggerECat`, the dagger functor preserves constructive isomorphisms. -/
theorem univ_dagger_preserves_eiso {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (D : UnivDaggerECat C) {A B : Obj} (iso : m177_EIso C A B) :
    C.equiv (C.comp (D.dagger iso.inv) (D.dagger iso.hom)) (C.id A) ∧
    C.equiv (C.comp (D.dagger iso.hom) (D.dagger iso.inv)) (C.id B) := by
  refine ⟨?_, ?_⟩
  · have h1 := C.equiv_symm (D.dagger_comp iso.hom iso.inv)
    have h2 := D.dagger_congr iso.hom_inv_id
    exact C.equiv_trans h1 (C.equiv_trans h2 (D.dagger_id A))
  · have h1 := C.equiv_symm (D.dagger_comp iso.inv iso.hom)
    have h2 := D.dagger_congr iso.inv_hom_id
    exact C.equiv_trans h1 (C.equiv_trans h2 (D.dagger_id B))

/-- **Theorem UM.4 (`univ_dagger_self_adjoint_sandwich`)**:
    If `h : B → B` is self-adjoint (`h† ≈ h`), then for every `f : A → B`, the
    congruence sandwich `f ≫ h ≫ f†` is self-adjoint (`(f ≫ h ≫ f†)† ≈ f ≫ h ≫ f†`). -/
theorem univ_dagger_self_adjoint_sandwich {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    (D : UnivDaggerECat C) {A B : Obj} (f : C.Hom A B) (h : C.Hom B B)
    (h_sa : C.equiv (D.dagger h) h) :
    C.equiv (D.dagger (C.comp f (C.comp h (D.dagger f))))
            (C.comp f (C.comp h (D.dagger f))) := by
  have s1 := D.dagger_comp f (C.comp h (D.dagger f))
  have s2 := C.comp_congr (D.dagger_comp h (D.dagger f)) (C.equiv_refl (D.dagger f))
  have s3 := C.comp_congr (C.comp_congr (D.dagger_involutive f) h_sa) (C.equiv_refl (D.dagger f))
  have s4 := C.assoc f h (D.dagger f)
  exact C.equiv_trans s1 (C.equiv_trans s2 (C.equiv_trans s3 s4))

/-- Traced Symmetric Monoidal Setoid E-Category (Joyal-Street-Verity feedback trace
    `trace : Hom (A ⊗ U) (B ⊗ U) → Hom A B`) capturing closed feedback loops. -/
structure UnivTracedMonoidalECat {Obj : Type u} (C : m177_ECategory.{u, v} Obj)
    (M : m177_SymMonoidalECat C) where
  trace : {A B U : Obj} →
    C.Hom (M.tensorObj A U) (M.tensorObj B U) → C.Hom A B
  trace_congr : {A B U : Obj} →
    ∀ {f g : C.Hom (M.tensorObj A U) (M.tensorObj B U)},
      C.equiv f g → C.equiv (trace f) (trace g)
  trace_tightening : {A' A B B' U : Obj} →
    ∀ (g : C.Hom A' A) (f : C.Hom (M.tensorObj A U) (M.tensorObj B U)) (h : C.Hom B B'),
      C.equiv
        (trace (C.comp (M.tensorHom g (C.id U)) (C.comp f (M.tensorHom h (C.id U)))))
        (C.comp g (C.comp (trace f) h))
  trace_sliding : {A B U V : Obj} →
    ∀ (f : C.Hom (M.tensorObj A U) (M.tensorObj B V)) (g : C.Hom V U),
      C.equiv
        (trace (C.comp f (M.tensorHom (C.id B) g)))
        (trace (C.comp (M.tensorHom (C.id A) g) f))
  trace_yanking : ∀ A : Obj,
    C.equiv (trace (M.braid A A)) (C.id A)

/-- **Theorem UM.5 (`univ_trace_conjugation_invariance`)**:
    In any `UnivTracedMonoidalECat`, feedback trace is invariant under arbitrary
    isomorphism `iso : V ≅ U` on the hidden internal state wire! -/
theorem univ_trace_conjugation_invariance {Obj : Type u} {C : m177_ECategory.{u, v} Obj}
    {M : m177_SymMonoidalECat C} (T : UnivTracedMonoidalECat C M)
    {A B U V : Obj} (f : C.Hom (M.tensorObj A U) (M.tensorObj B U))
    (iso : m177_EIso C V U) :
    C.equiv
      (T.trace (C.comp (M.tensorHom (C.id A) iso.hom)
                       (C.comp f (M.tensorHom (C.id B) iso.inv))))
      (T.trace f) := by
  have h_assoc := C.equiv_symm
    (C.assoc (M.tensorHom (C.id A) iso.hom) f (M.tensorHom (C.id B) iso.inv))
  have h1 := T.trace_congr h_assoc
  have h2 := T.trace_sliding (C.comp (M.tensorHom (C.id A) iso.hom) f) iso.inv
  have h3_inner := C.equiv_symm
    (C.assoc (M.tensorHom (C.id A) iso.inv) (M.tensorHom (C.id A) iso.hom) f)
  have h_tcomp := M.tensor_comp (C.id A) (C.id A) iso.inv iso.hom
  have h_tid := M.tensor_congr (C.id_comp (C.id A)) iso.inv_hom_id
  have h_id_tensor := C.equiv_trans h_tcomp (C.equiv_trans h_tid (M.tensor_id A U))
  have h4_inner := C.equiv_trans h3_inner
    (C.equiv_trans (C.comp_congr h_id_tensor (C.equiv_refl f)) (C.id_comp f))
  exact C.equiv_trans h1 (C.equiv_trans h2 (T.trace_congr h4_inner))

/-! ### Part 2: System-Agnostic Type-Indexed Open Port/State Category `UnivOpenRel S` -/

/-- Pointwise extensional equality on `A → S` (zero `funext`). -/
def univFnEq {A : Type} {S : Type u} (x y : A → S) : Prop :=
  ∀ a : A, x a = y a

theorem univ_fn_eq_refl {A : Type} {S : Type u} (x : A → S) : univFnEq x x :=
  fun _ => rfl

theorem univ_fn_eq_symm {A : Type} {S : Type u} {x y : A → S} (h : univFnEq x y) :
    univFnEq y x :=
  fun a => (h a).symm

theorem univ_fn_eq_trans {A : Type} {S : Type u} {x y z : A → S}
    (h1 : univFnEq x y) (h2 : univFnEq y z) : univFnEq x z :=
  fun a => (h1 a).trans (h2 a)

/-- Disjoint port union combiner `(A → S) → (B → S) → (Sum A B → S)` (zero `Nat` bounds). -/
def univSumAppend {A B : Type} {S : Type u} (xA : A → S) (xB : B → S) : Sum A B → S
  | .inl a => xA a
  | .inr b => xB b

def univSumLeft {A B : Type} {S : Type u} (x : Sum A B → S) : A → S :=
  fun a => x (.inl a)

def univSumRight {A B : Type} {S : Type u} (x : Sum A B → S) : B → S :=
  fun b => x (.inr b)

/-- **Theorem UM.6 (`univ_sum_eta`)**:
    Recombining left and right projections on `Sum A B → S` recovers every port identically. -/
theorem univ_sum_eta {A B : Type} {S : Type u} (x : Sum A B → S) :
    univFnEq (univSumAppend (univSumLeft x) (univSumRight x)) x := fun p =>
  match p with
  | .inl _ => rfl
  | .inr _ => rfl

/-- Extensional Open Port/State Relation over ANY carrier `S : Type u`. -/
structure UnivOpenRel (S : Type u) (A B : Type) : Type (u + 1) where
  rel : (A → S) → (B → S) → Prop
  ext_congr : ∀ {x1 x2 : A → S} {y1 y2 : B → S},
    univFnEq x1 x2 → univFnEq y1 y2 → rel x1 y1 → rel x2 y2

/-- Setoid-enriched E-Category of open relations over ANY type `S : Type u`. -/
def UnivOpenRelECat (S : Type u) : m177_ECategory.{1, u + 1} Type where
  Hom := UnivOpenRel S
  equiv := fun {_ _} R Q => ∀ x y, R.rel x y ↔ Q.rel x y
  id := fun _ =>
    { rel := fun x y => univFnEq x y
      ext_congr := fun hx hy hxy =>
        univ_fn_eq_trans (univ_fn_eq_symm hx) (univ_fn_eq_trans hxy hy) }
  comp := fun {_ B _} R Q =>
    { rel := fun x z => ∃ y : B → S, R.rel x y ∧ Q.rel y z
      ext_congr := fun hx hz ⟨y, hR, hQ⟩ =>
        ⟨y, R.ext_congr hx (univ_fn_eq_refl y) hR, Q.ext_congr (univ_fn_eq_refl y) hz hQ⟩ }
  equiv_refl := fun _ _ _ => ⟨fun h => h, fun h => h⟩
  equiv_symm := fun h x y => ⟨fun hq => (h x y).mpr hq, fun hr => (h x y).mp hr⟩
  equiv_trans := fun h1 h2 x y =>
    ⟨fun hr => (h2 x y).mp ((h1 x y).mp hr), fun ht => (h1 x y).mpr ((h2 x y).mpr ht)⟩
  comp_congr := fun hf hg x z =>
    ⟨fun ⟨y, hR, hQ⟩ => ⟨y, (hf x y).mp hR, (hg y z).mp hQ⟩,
     fun ⟨y, hR, hQ⟩ => ⟨y, (hf x y).mpr hR, (hg y z).mpr hQ⟩⟩
  id_comp := fun R x z =>
    ⟨fun ⟨_, hxy, hyz⟩ => R.ext_congr (univ_fn_eq_symm hxy) (univ_fn_eq_refl z) hyz,
     fun hxz => ⟨x, univ_fn_eq_refl x, hxz⟩⟩
  comp_id := fun R x z =>
    ⟨fun ⟨_, hxy, hyz⟩ => R.ext_congr (univ_fn_eq_refl x) hyz hxy,
     fun hxz => ⟨z, hxz, univ_fn_eq_refl z⟩⟩
  assoc := fun _ _ _ _ _ =>
    ⟨fun ⟨y, ⟨x, hw, hx⟩, hy⟩ => ⟨x, hw, ⟨y, hx, hy⟩⟩,
     fun ⟨x, hw, ⟨y, hx, hy⟩⟩ => ⟨y, ⟨x, hw, hx⟩, hy⟩⟩

/-- Symmetric Monoidal E-Category structure on `UnivOpenRelECat S` via `Sum` disjoint union. -/
def UnivOpenRelSymMonoidal (S : Type u) : m177_SymMonoidalECat (UnivOpenRelECat S) where
  tensorObj := Sum
  unitObj := Empty
  tensorHom := fun R1 R2 =>
    { rel := fun x y =>
        R1.rel (univSumLeft x) (univSumLeft y) ∧
        R2.rel (univSumRight x) (univSumRight y)
      ext_congr := fun hx hy ⟨h1, h2⟩ =>
        ⟨R1.ext_congr (fun a => hx (.inl a)) (fun a => hy (.inl a)) h1,
         R2.ext_congr (fun b => hx (.inr b)) (fun b => hy (.inr b)) h2⟩ }
  tensor_congr := fun hf hg _ _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨(hf _ _).mp h1, (hg _ _).mp h2⟩,
     fun ⟨h1, h2⟩ => ⟨(hf _ _).mpr h1, (hg _ _).mpr h2⟩⟩
  tensor_id := fun _ _ _ _ =>
    ⟨fun ⟨hL, hR⟩ p => match p with | .inl a => hL a | .inr b => hR b,
     fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩⟩
  tensor_comp := fun _ _ _ _ _ _ =>
    ⟨fun ⟨y, ⟨hf1, hf2⟩, ⟨hg1, hg2⟩⟩ =>
      ⟨⟨univSumLeft y, hf1, hg1⟩, ⟨univSumRight y, hf2, hg2⟩⟩,
     fun ⟨⟨y1, hf1, hg1⟩, ⟨y2, hf2, hg2⟩⟩ =>
      ⟨univSumAppend y1 y2, ⟨hf1, hf2⟩, ⟨hg1, hg2⟩⟩⟩
  braid := fun _ _ =>
    { rel := fun x y =>
        univFnEq (univSumLeft x) (univSumRight y) ∧
        univFnEq (univSumRight x) (univSumLeft y)
      ext_congr := fun hx hy ⟨h1, h2⟩ =>
        ⟨fun a => (hx (.inl a)).symm.trans ((h1 a).trans (hy (.inr a))),
         fun b => (hx (.inr b)).symm.trans ((h2 b).trans (hy (.inl b)))⟩ }
  braid_involutive := fun _ _ x _ =>
    ⟨fun ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ p =>
      match p with
      | .inl a => (h1 a).trans (h4 a)
      | .inr b => (h2 b).trans (h3 b),
     fun hxz =>
      ⟨univSumAppend (univSumRight x) (univSumLeft x),
       ⟨fun _ => rfl, fun _ => rfl⟩,
       ⟨fun b => hxz (.inr b), fun a => hxz (.inl a)⟩⟩⟩
  braid_natural := fun f g x z =>
    ⟨fun ⟨_, ⟨hf, hg⟩, ⟨hb1, hb2⟩⟩ =>
      ⟨univSumAppend (univSumRight x) (univSumLeft x),
       ⟨fun _ => rfl, fun _ => rfl⟩,
       ⟨g.ext_congr (fun _ => rfl) hb2 hg, f.ext_congr (fun _ => rfl) hb1 hf⟩⟩,
     fun ⟨_, ⟨hb1, hb2⟩, ⟨hg, hf⟩⟩ =>
      ⟨univSumAppend (univSumRight z) (univSumLeft z),
       ⟨f.ext_congr (univ_fn_eq_symm hb1) (fun _ => rfl) hf,
        g.ext_congr (univ_fn_eq_symm hb2) (fun _ => rfl) hg⟩,
       ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- Involutive Dagger structure on `UnivOpenRelECat S` (relational converse `R†(y, x) ↔ R(x, y)`). -/
def UnivOpenRelDagger (S : Type u) : UnivDaggerECat (UnivOpenRelECat S) where
  dagger := fun R =>
    { rel := fun y x => R.rel x y
      ext_congr := fun hy hx h => R.ext_congr hx hy h }
  dagger_congr := fun h y x => h x y
  dagger_id := fun _ _ _ => ⟨fun h => univ_fn_eq_symm h, fun h => univ_fn_eq_symm h⟩
  dagger_comp := fun _ _ _ _ =>
    ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h2, h1⟩ => ⟨y, h1, h2⟩⟩
  dagger_involutive := fun _ _ _ => ⟨fun h => h, fun h => h⟩

/-- Traced Symmetric Monoidal structure on `UnivOpenRelECat S`: closing feedback wire `U`
    via `∃ u : U → S, R((x, u), (y, u))` satisfies tightening, sliding, and yanking with 0 axioms! -/
def UnivOpenRelTraced (S : Type u) :
    UnivTracedMonoidalECat (UnivOpenRelECat S) (UnivOpenRelSymMonoidal S) where
  trace := fun {_ _ U} R =>
    { rel := fun x y => ∃ u : U → S, R.rel (univSumAppend x u) (univSumAppend y u)
      ext_congr := fun {x1 x2 y1 y2} hx hy ⟨u, hR⟩ =>
        ⟨u, @R.ext_congr (univSumAppend x1 u) (univSumAppend x2 u)
                         (univSumAppend y1 u) (univSumAppend y2 u)
          (fun p => match p with | .inl a => hx a | .inr _ => rfl)
          (fun p => match p with | .inl b => hy b | .inr _ => rfl) hR⟩ }
  trace_congr := fun h _ _ =>
    ⟨fun ⟨u, hR⟩ => ⟨u, (h _ _).mp hR⟩, fun ⟨u, hQ⟩ => ⟨u, (h _ _).mpr hQ⟩⟩
  trace_tightening := fun _ f _ _ _ =>
    ⟨fun ⟨u, z1, ⟨hg, hu1⟩, z2, hf, ⟨hh, hu2⟩⟩ =>
      ⟨univSumLeft z1, hg, univSumLeft z2,
       ⟨u, @f.ext_congr z1 (univSumAppend (univSumLeft z1) u)
                        z2 (univSumAppend (univSumLeft z2) u)
         (fun p => match p with | .inl _ => rfl | .inr c => (hu1 c).symm)
         (fun p => match p with | .inl _ => rfl | .inr c => hu2 c) hf⟩,
       hh⟩,
     fun ⟨x, hg, y, ⟨u, hf⟩, hh⟩ =>
      ⟨u, univSumAppend x u, ⟨hg, fun _ => rfl⟩,
          univSumAppend y u, hf, ⟨hh, fun _ => rfl⟩⟩⟩
  trace_sliding := fun f _ x y =>
    ⟨fun ⟨u, z, hf, ⟨hzL, hg⟩⟩ =>
      ⟨univSumRight z, univSumAppend x u,
       ⟨fun _ => rfl, hg⟩,
       @f.ext_congr (univSumAppend x u) (univSumAppend x u)
                    z (univSumAppend y (univSumRight z))
         (fun _ => rfl)
         (fun p => match p with | .inl b => hzL b | .inr _ => rfl) hf⟩,
     fun ⟨v, z, ⟨hzL, hg⟩, hf⟩ =>
      ⟨univSumRight z, univSumAppend y v,
       @f.ext_congr z (univSumAppend x (univSumRight z))
                    (univSumAppend y v) (univSumAppend y v)
         (fun p => match p with | .inl a => (hzL a).symm | .inr _ => rfl)
         (fun _ => rfl) hf,
       ⟨fun _ => rfl, hg⟩⟩⟩
  trace_yanking := fun _ x _ =>
    ⟨fun ⟨_, h1, h2⟩ => univ_fn_eq_trans h1 h2,
     fun hxy => ⟨x, fun _ => rfl, hxy⟩⟩

/-- Contravariant port pullback `R ↦ ((x, y) ↦ R(f ∘ x, f ∘ y))` along ANY `f : S1 → S2`. -/
def univPullbackOpenRel {S1 : Type u1} {S2 : Type u2} (f : S1 → S2)
    {A B : Type} (R : UnivOpenRel S2 A B) : UnivOpenRel S1 A B where
  rel := fun x y => R.rel (fun a => f (x a)) (fun b => f (y b))
  ext_congr := fun hx hy h =>
    R.ext_congr (fun a => congrArg f (hx a)) (fun b => congrArg f (hy b)) h

/-- Covariant pushforward of open relations along `f : S1 → S2`. -/
def univPushforwardOpenRel {S1 : Type u1} {S2 : Type u2} (f : S1 → S2)
    {A B : Type} (R : UnivOpenRel S1 A B) : UnivOpenRel S2 A B where
  rel := fun x2 y2 =>
    ∃ (x1 : A → S1) (y1 : B → S1),
      univFnEq (fun a => f (x1 a)) x2 ∧
      univFnEq (fun b => f (y1 b)) y2 ∧
      R.rel x1 y1
  ext_congr := fun hx hy ⟨x1, y1, hx1, hy1, hR⟩ =>
    ⟨x1, y1, univ_fn_eq_trans hx1 hx, univ_fn_eq_trans hy1 hy, hR⟩

/-- **Theorem UM.7 (`univ_pushforward_open_rel_comp_inj`)**:
    For ANY injective system embedding `f : S1 → S2` (e.g., `Bool ↪ TropNat`,
    `OrderedField F ↪ ComplexExt F`), `univPushforwardOpenRel f` preserves relational
    composition up to Setoid equivalence! -/
theorem univ_pushforward_open_rel_comp_inj {S1 : Type u1} {S2 : Type u2}
    (f : S1 → S2) (hf : ∀ a b : S1, f a = f b → a = b)
    {A B D : Type} (R : UnivOpenRel S1 A B) (Q : UnivOpenRel S1 B D) :
    (UnivOpenRelECat S2).equiv
      (univPushforwardOpenRel f ((UnivOpenRelECat S1).comp R Q))
      ((UnivOpenRelECat S2).comp (univPushforwardOpenRel f R) (univPushforwardOpenRel f Q)) := by
  intro x2 z2
  constructor
  · intro ⟨x1, z1, hx1, hz1, y1, hR, hQ⟩
    exact ⟨fun b => f (y1 b),
           ⟨x1, y1, hx1, fun _ => rfl, hR⟩,
           ⟨y1, z1, fun _ => rfl, hz1, hQ⟩⟩
  · intro ⟨_, ⟨x1, y1a, hx1, hy1a, hR⟩, ⟨y1b, z1, hy1b, hz1, hQ⟩⟩
    have hy_eq : univFnEq y1a y1b := fun b =>
      hf (y1a b) (y1b b) ((hy1a b).trans (hy1b b).symm)
    exact ⟨x1, z1, hx1, hz1, y1b, R.ext_congr (univ_fn_eq_refl x1) hy_eq hR, hQ⟩

/-- **Theorem UM.8 (`univ_pushforward_open_rel_dagger_and_trace`)**:
    Covariant base-change `univPushforwardOpenRel f` commutes with Dagger (`†`) for ANY `f`,
    and commutes with Feedback Trace (`Tr`) whenever `f` is injective! -/
theorem univ_pushforward_open_rel_dagger_and_trace {S1 : Type u1} {S2 : Type u2}
    (f : S1 → S2) (hf : ∀ a b : S1, f a = f b → a = b)
    {A B U : Type} (R : UnivOpenRel S1 (Sum A U) (Sum B U)) :
    ((UnivOpenRelECat S2).equiv
      (univPushforwardOpenRel f ((UnivOpenRelDagger S1).dagger R))
      ((UnivOpenRelDagger S2).dagger (univPushforwardOpenRel f R))) ∧
    ((UnivOpenRelECat S2).equiv
      (univPushforwardOpenRel f ((UnivOpenRelTraced S1).trace R))
      ((UnivOpenRelTraced S2).trace (univPushforwardOpenRel f R))) := by
  refine ⟨?_, ?_⟩
  · intro y2 x2
    exact ⟨fun ⟨y1, x1, hy, hx, hR⟩ => ⟨x1, y1, hx, hy, hR⟩,
           fun ⟨x1, y1, hx, hy, hR⟩ => ⟨y1, x1, hy, hx, hR⟩⟩
  · intro x2 y2
    dsimp [UnivOpenRelECat, UnivOpenRelTraced, univPushforwardOpenRel]
    constructor
    · intro ⟨x1, y1, hx, hy, u1, hR⟩
      refine ⟨fun c => f (u1 c), univSumAppend x1 u1, univSumAppend y1 u1, ?_, ?_, hR⟩
      · intro p; cases p with | inl a => exact hx a | inr _ => rfl
      · intro p; cases p with | inl b => exact hy b | inr _ => rfl
    · intro ⟨_, xu1, yu1, hxu, hyu, hR⟩
      have hu_eq : univFnEq (univSumRight xu1) (univSumRight yu1) := fun c =>
        hf _ _ ((hxu (.inr c)).trans (hyu (.inr c)).symm)
      refine ⟨univSumLeft xu1, univSumLeft yu1,
              fun a => hxu (.inl a), fun b => hyu (.inl b),
              univSumRight xu1, ?_⟩
      exact @R.ext_congr xu1 (univSumAppend (univSumLeft xu1) (univSumRight xu1))
                         yu1 (univSumAppend (univSumLeft yu1) (univSumRight xu1))
        (univ_fn_eq_symm (univ_sum_eta xu1))
        (fun p => match p with | .inl _ => rfl | .inr c => (hu_eq c).symm)
        hR

/-- Canonical Embedding from `m177_ExtOpenPortRel K` (voltage-current `N`-ports)
    into `UnivOpenRel (K × K) (Fin m) (Fin n)`. -/
def univEmbedExtOpenPort {K : Type u} {m n : Nat}
    (R : m177_ExtOpenPortRel K m n) : UnivOpenRel (K × K) (Fin m) (Fin n) where
  rel := fun pIn pOut =>
    R.toRel.rel (fun i => (pIn i).1) (fun i => (pIn i).2)
                (fun j => (pOut j).1) (fun j => (pOut j).2)
  ext_congr := fun hIn hOut h =>
    R.ext_congr
      (fun i => congrArg Prod.fst (hIn i))
      (fun i => congrArg Prod.snd (hIn i))
      (fun j => congrArg Prod.fst (hOut j))
      (fun j => congrArg Prod.snd (hOut j)) h

/-- **Theorem UM.9 (`univ_embed_ext_open_port_comp`)**:
    `univEmbedExtOpenPort` preserves composition of extensional `m177_ExtOpenPortRel` networks,
    uniting voltage-current multi-ports with logic, tropical, integer, Galois, and complex systems! -/
theorem univ_embed_ext_open_port_comp {K : Type u} {m n k : Nat}
    (R : m177_ExtOpenPortRel K m n) (Q : m177_ExtOpenPortRel K n k) :
    (UnivOpenRelECat (K × K)).equiv
      (univEmbedExtOpenPort ⟨(m177_OpenPortECat K).comp R.toRel Q.toRel,
        fun hv1 hi1 hv2 hi2 ⟨vB, iB, hR, hQ⟩ =>
          ⟨vB, iB, R.ext_congr hv1 hi1 (fun _ => rfl) (fun _ => rfl) hR,
                   Q.ext_congr (fun _ => rfl) (fun _ => rfl) hv2 hi2 hQ⟩⟩)
      ((UnivOpenRelECat (K × K)).comp (univEmbedExtOpenPort R) (univEmbedExtOpenPort Q)) := by
  intro _ _
  constructor
  · intro ⟨vB, iB, hR, hQ⟩
    exact ⟨fun j => (vB j, iB j), hR, hQ⟩
  · intro ⟨pMid, hR, hQ⟩
    exact ⟨fun j => (pMid j).1, fun j => (pMid j).2, hR, hQ⟩

/-! ### Part 3: Minimal Semiring (`UnivSemiringCore`) & Ring Graph Cochain Calculus -/

/-- System-agnostic Semiring Core (no subtraction, no division, no ordering!). -/
structure UnivSemiringCore (S : Type u) where
  zero : S
  one : S
  add : S → S → S
  mul : S → S → S
  add_assoc : ∀ a b c : S, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : S, add a b = add b a
  zero_add : ∀ a : S, add zero a = a
  add_zero : ∀ a : S, add a zero = a
  mul_assoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : S, mul one a = a
  mul_one : ∀ a : S, mul a one = a
  zero_mul : ∀ a : S, mul zero a = zero
  mul_zero : ∀ a : S, mul a zero = zero
  left_distrib : ∀ a b c : S, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : S, mul (add a b) c = add (mul a c) (mul b c)

/-- Structure-preserving Semiring Homomorphism `S1 → S2`. -/
structure UnivSemiringHom {S1 : Type u1} {S2 : Type u2}
    (C1 : UnivSemiringCore S1) (C2 : UnivSemiringCore S2) where
  toFun : S1 → S2
  map_zero : toFun C1.zero = C2.zero
  map_one : toFun C1.one = C2.one
  map_add : ∀ a b : S1, toFun (C1.add a b) = C2.add (toFun a) (toFun b)
  map_mul : ∀ a b : S1, toFun (C1.mul a b) = C2.mul (toFun a) (toFun b)

/-- Finite indexed sum over ANY `UnivSemiringCore S`. -/
def univSemiringFinSum {S : Type u} (C : UnivSemiringCore S) :
    (n : Nat) → (Fin n → S) → S
  | 0, _ => C.zero
  | n + 1, f =>
    C.add (univSemiringFinSum C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨n, Nat.lt_succ_self n⟩)

private theorem univSemiringFinSum_zero {S : Type u} (C : UnivSemiringCore S)
    (f : Fin 0 → S) : univSemiringFinSum C 0 f = C.zero := rfl

private theorem univSemiringFinSum_succ {S : Type u} (C : UnivSemiringCore S)
    (n : Nat) (f : Fin (n + 1) → S) :
    univSemiringFinSum C (n + 1) f =
      C.add (univSemiringFinSum C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (f ⟨n, Nat.lt_succ_self n⟩) := rfl

theorem univ_semiring_fin_sum_congr {S : Type u} (C : UnivSemiringCore S)
    (n : Nat) {f g : Fin n → S} (h : ∀ i : Fin n, f i = g i) :
    univSemiringFinSum C n f = univSemiringFinSum C n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [univSemiringFinSum_succ, univSemiringFinSum_succ,
        ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem univ_semiring_fin_sum_const_zero {S : Type u} (C : UnivSemiringCore S) (n : Nat) :
    univSemiringFinSum C n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [univSemiringFinSum_succ, ih, C.add_zero]

/-- **Theorem UM.10 (`univ_semiring_fin_sum_add`)**:
    Additivity of `univSemiringFinSum` over ANY `UnivSemiringCore S`. -/
theorem univ_semiring_fin_sum_add {S : Type u} (C : UnivSemiringCore S)
    (n : Nat) (f g : Fin n → S) :
    univSemiringFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univSemiringFinSum C n f) (univSemiringFinSum C n g) := by
  induction n with
  | zero => exact (C.add_zero C.zero).symm
  | succ k ih =>
    rw [univSemiringFinSum_succ, univSemiringFinSum_succ, univSemiringFinSum_succ]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    let sf := univSemiringFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := univSemiringFinSum C k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fk := f ⟨k, Nat.lt_succ_self k⟩
    let gk := g ⟨k, Nat.lt_succ_self k⟩
    calc C.add (C.add sf sg) (C.add fk gk)
      _ = C.add sf (C.add sg (C.add fk gk)) := C.add_assoc sf sg (C.add fk gk)
      _ = C.add sf (C.add (C.add sg fk) gk) := by rw [← C.add_assoc sg fk gk]
      _ = C.add sf (C.add (C.add fk sg) gk) := by rw [C.add_comm sg fk]
      _ = C.add sf (C.add fk (C.add sg gk)) := by rw [C.add_assoc fk sg gk]
      _ = C.add (C.add sf fk) (C.add sg gk) := (C.add_assoc sf fk (C.add sg gk)).symm

theorem univ_semiring_fin_sum_mul_left {S : Type u} (C : UnivSemiringCore S)
    (a : S) (n : Nat) (f : Fin n → S) :
    C.mul a (univSemiringFinSum C n f) =
      univSemiringFinSum C n (fun i => C.mul a (f i)) := by
  induction n with
  | zero => exact C.mul_zero a
  | succ k ih =>
    rw [univSemiringFinSum_succ, univSemiringFinSum_succ, C.left_distrib,
        ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem univ_semiring_fin_sum_mul_right {S : Type u} (C : UnivSemiringCore S)
    (n : Nat) (f : Fin n → S) (a : S) :
    C.mul (univSemiringFinSum C n f) a =
      univSemiringFinSum C n (fun i => C.mul (f i) a) := by
  induction n with
  | zero => exact C.zero_mul a
  | succ k ih =>
    rw [univSemiringFinSum_succ, univSemiringFinSum_succ, C.right_distrib,
        ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-- **Theorem UM.11 (`univ_semiring_hom_preserves_fin_sum`)**:
    Every `UnivSemiringHom` commutes strictly with `univSemiringFinSum`. -/
theorem univ_semiring_hom_preserves_fin_sum {S1 : Type u1} {S2 : Type u2}
    {C1 : UnivSemiringCore S1} {C2 : UnivSemiringCore S2}
    (φ : UnivSemiringHom C1 C2) (n : Nat) (f : Fin n → S1) :
    φ.toFun (univSemiringFinSum C1 n f) =
      univSemiringFinSum C2 n (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ k ih =>
    rw [univSemiringFinSum_succ, univSemiringFinSum_succ, φ.map_add,
        ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-- **Theorem UM.12 (`univ_semiring_fin_sum_swap`)**:
    Fubini double-sum interchange over ANY `UnivSemiringCore S` (including `Bool` and `TropNat`). -/
theorem univ_semiring_fin_sum_swap {S : Type u} (C : UnivSemiringCore S)
    (m n : Nat) (f : Fin m → Fin n → S) :
    univSemiringFinSum C m (fun i => univSemiringFinSum C n (fun j => f i j)) =
      univSemiringFinSum C n (fun j => univSemiringFinSum C m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [univSemiringFinSum_zero]
    exact (univ_semiring_fin_sum_const_zero C n).symm
  | succ k ih =>
    rw [univSemiringFinSum_succ,
        ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
        ← univ_semiring_fin_sum_add C n]
    exact univ_semiring_fin_sum_congr C n (fun _ => rfl)

/-- **Theorem UM.13 (`univ_semiring_fin_sum_delta`)**:
    Kronecker delta selection over ANY `UnivSemiringCore S` (no subtraction needed!). -/
theorem univ_semiring_fin_sum_delta {S : Type u} (C : UnivSemiringCore S) :
    ∀ (V : Nat) (target : Fin V) (x : S),
      univSemiringFinSum C V (fun v => if v.val = target.val then x else C.zero) = x
  | 0, target, _ => Fin.elim0 target
  | V + 1, target, x => by
    rw [univSemiringFinSum_succ]
    dsimp
    cases Nat.decEq V target.val with
    | isTrue hEq =>
      rw [if_pos hEq]
      have hZero : ∀ (k : Nat) (hk : k ≤ V),
          univSemiringFinSum C k (fun i => if i.val = target.val then x else C.zero) = C.zero := by
        intro k hk
        induction k with
        | zero => rfl
        | succ r ihr =>
          rw [univSemiringFinSum_succ]
          dsimp
          have hr_lt : r < target.val := hEq ▸ Nat.lt_of_succ_le hk
          have hr_ne : r ≠ target.val := Nat.ne_of_lt hr_lt
          rw [if_neg hr_ne, ihr (Nat.le_of_lt (Nat.lt_of_succ_le hk)), C.add_zero]
      rw [hZero V (Nat.le_refl V), C.zero_add]
    | isFalse hNe =>
      rw [if_neg hNe, C.add_zero]
      have hLt : target.val < V :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ target.isLt) (fun h => hNe h.symm)
      exact univ_semiring_fin_sum_delta C V ⟨target.val, hLt⟩ x

/-- Every `m177_CommRingCore R` induces a `UnivSemiringCore R`. -/
def univCommRingToSemiring {R : Type u} (C : m177_CommRingCore R) : UnivSemiringCore R where
  zero := C.zero
  one := C.one
  add := C.add
  mul := C.mul
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_zero := C.add_zero
  mul_assoc := C.mul_assoc
  one_mul := C.one_mul
  mul_one := C.mul_one
  zero_mul := fun a => by
    have h1 : C.add (C.mul C.zero a) (C.mul C.zero a) = C.add (C.mul C.zero a) C.zero := by
      rw [← C.right_distrib, C.add_zero, C.add_zero]
    have h2 := congrArg (fun t => C.add (C.neg (C.mul C.zero a)) t) h1
    dsimp at h2
    rw [← C.add_assoc, ← C.add_assoc, C.neg_add_cancel, C.zero_add, C.zero_add] at h2
    exact h2
  mul_zero := fun a => by
    have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
      rw [← C.left_distrib, C.add_zero, C.add_zero]
    have h2 := congrArg (fun t => C.add (C.neg (C.mul a C.zero)) t) h1
    dsimp at h2
    rw [← C.add_assoc, ← C.add_assoc, C.neg_add_cancel, C.zero_add, C.zero_add] at h2
    exact h2
  left_distrib := C.left_distrib
  right_distrib := C.right_distrib

/-- Every `[NonOrderedField K]` induces an `m177_CommRingCore K`. -/
def univNoFToCommRingCore (K : Type u) [NonOrderedField K] : m177_CommRingCore K where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  sub_def := NonOrderedField.sub_def
  add_assoc := NonOrderedField.add_assoc
  add_comm := NonOrderedField.add_comm
  zero_add := NonOrderedField.zero_add
  add_zero := NonOrderedField.add_zero
  neg_add_cancel := NonOrderedField.neg_add_cancel
  add_neg_cancel := NonOrderedField.add_neg_cancel
  mul_assoc := NonOrderedField.mul_assoc
  mul_comm := NonOrderedField.mul_comm
  one_mul := NonOrderedField.one_mul
  mul_one := NonOrderedField.mul_one
  left_distrib := NonOrderedField.left_distrib
  right_distrib := NonOrderedField.right_distrib

/-! #### Universal Commutative-Ring Graph Cochain & Adjoint-Defect Calculus (`m177_CommRingCore R`) -/

def univRingFinSum {R : Type u} (C : m177_CommRingCore R) (n : Nat) (f : Fin n → R) : R :=
  univSemiringFinSum (univCommRingToSemiring C) n f

def univRingDot {R : Type u} (C : m177_CommRingCore R) {n : Nat}
    (x y : Fin n → R) : R :=
  univRingFinSum C n (fun i => C.mul (x i) (y i))

/-- Universal graph coboundary `(δφ)_e = φ(src e) - φ(dst e)` over ANY `m177_CommRingCore R`. -/
def univRingCoboundary {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (φ : Fin V → R) : Fin E → R :=
  fun e => C.sub (φ (G.src e)) (φ (G.dst e))

/-- Universal graph divergence `(∂J)_v = ∑_{dst e = v} J_e - ∑_{src e = v} J_e` over `m177_CommRingCore R`. -/
def univRingDivergence {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (J : Fin E → R) : Fin V → R :=
  fun v =>
    C.sub
      (univRingFinSum C E (fun e => if (G.dst e).val = v.val then J e else C.zero))
      (univRingFinSum C E (fun e => if (G.src e).val = v.val then J e else C.zero))

theorem _root_.AxiomaticCircuits.lift_finSum_congr {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g :=
  univ_semiring_fin_sum_congr (univCommRingToSemiring C) n h

theorem _root_.AxiomaticCircuits.lift_finSum_add {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) :=
  univ_semiring_fin_sum_add (univCommRingToSemiring C) n f g

theorem _root_.AxiomaticCircuits.lift03_mul_finSum {R : Type u} (C : m177_CommRingCore R)
    (a : R) (n : Nat) (f : Fin n → R) :
    C.mul a (univRingFinSum C n f) =
      univRingFinSum C n (fun i => C.mul a (f i)) :=
  univ_semiring_fin_sum_mul_left (univCommRingToSemiring C) a n f



theorem _root_.AxiomaticCircuits.lift_finSum_neg {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
    change C.zero = C.neg C.zero
    have hz : C.neg C.zero = C.zero := by
      have h := C.neg_add_cancel C.zero; rw [C.add_zero] at h; exact h
    exact hz.symm
  | succ k ih =>
    unfold univRingFinSum
    rw [univSemiringFinSum_succ, univSemiringFinSum_succ]
    change C.add (univRingFinSum C k (fun i => C.neg (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                 (C.neg (f ⟨k, Nat.lt_succ_self k⟩)) =
           C.neg (C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (f ⟨k, Nat.lt_succ_self k⟩))
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ← _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_add]

/-- **Theorem UM.14 (`univ_ring_green_gauss_tellegen`)**:
    **Universal Discrete Green-Gauss / Tellegen Duality over ANY `m177_CommRingCore R`**
    (requires zero division and zero ordering: holds identically over commutative rings,
    `GF5`, `ComplexExt F`, and `OrderedField F`!):
      `⟨δφ, J⟩_E + ⟨φ, ∂J⟩_V = 0`. -/
theorem univ_ring_green_gauss_tellegen {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (φ : Fin V → R) (J : Fin E → R) :
    C.add (univRingDot C (univRingCoboundary C G φ) J)
          (univRingDot C φ (univRingDivergence C G J)) = C.zero := by
  let S := univCommRingToSemiring C
  have h_ite_mul : ∀ (cond : Prop) [Decidable cond] (a b : R),
      C.mul a (if cond then b else C.zero) = (if cond then C.mul a b else C.zero) := by
    intro cond inst a b
    cases inst with
    | isFalse _ => exact S.mul_zero a
    | isTrue _ => rfl
  have h_edge :
      univRingDot C (univRingCoboundary C G φ) J =
        C.add (univRingFinSum C E (fun e => C.mul (φ (G.src e)) (J e)))
              (C.neg (univRingFinSum C E (fun e => C.mul (φ (G.dst e)) (J e)))) := by
    unfold univRingDot univRingCoboundary
    have h_pt : ∀ e : Fin E,
        C.mul (C.sub (φ (G.src e)) (φ (G.dst e))) (J e) =
          C.add (C.mul (φ (G.src e)) (J e)) (C.neg (C.mul (φ (G.dst e)) (J e))) := fun e => by
      rw [C.sub_def, C.right_distrib, _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_mul]
    rw [_root_.AxiomaticCircuits.lift_finSum_congr C E h_pt, _root_.AxiomaticCircuits.lift_finSum_add, _root_.AxiomaticCircuits.lift_finSum_neg]
  have h_fub : ∀ (endpt : Fin E → Fin V),
      univRingFinSum C V (fun v =>
        C.mul (φ v) (univRingFinSum C E (fun e => if (endpt e).val = v.val then J e else C.zero))) =
      univRingFinSum C E (fun e => C.mul (φ (endpt e)) (J e)) := by
    intro endpt
    have h1 : univRingFinSum C V (fun v =>
        C.mul (φ v) (univRingFinSum C E (fun e => if (endpt e).val = v.val then J e else C.zero))) =
      univRingFinSum C V (fun v =>
        univRingFinSum C E (fun e => if v.val = (endpt e).val then C.mul (φ (endpt e)) (J e) else C.zero)) := by
      refine _root_.AxiomaticCircuits.lift_finSum_congr C V (fun v => ?_)
      rw [_root_.AxiomaticCircuits.lift03_mul_finSum C (φ v) E]
      refine _root_.AxiomaticCircuits.lift_finSum_congr C E (fun e => ?_)
      rw [h_ite_mul]
      cases Nat.decEq (endpt e).val v.val with
      | isTrue hEq =>
        have hFin : endpt e = v := Fin.eq_of_val_eq hEq
        rw [if_pos hEq, if_pos hEq.symm, hFin]
      | isFalse hNe =>
        rw [if_neg hNe, if_neg (fun h => hNe h.symm)]
    rw [h1]
    unfold univRingFinSum
    rw [univ_semiring_fin_sum_swap S V E]
    exact univ_semiring_fin_sum_congr S E
      (fun e => univ_semiring_fin_sum_delta S V (endpt e) (C.mul (φ (endpt e)) (J e)))
  have h_vert :
      univRingDot C φ (univRingDivergence C G J) =
        C.add (univRingFinSum C E (fun e => C.mul (φ (G.dst e)) (J e)))
              (C.neg (univRingFinSum C E (fun e => C.mul (φ (G.src e)) (J e)))) := by
    unfold univRingDot univRingDivergence
    have h_pt : ∀ v : Fin V,
        C.mul (φ v)
          (C.sub (univRingFinSum C E (fun e => if (G.dst e).val = v.val then J e else C.zero))
                 (univRingFinSum C E (fun e => if (G.src e).val = v.val then J e else C.zero))) =
        C.add (C.mul (φ v) (univRingFinSum C E (fun e => if (G.dst e).val = v.val then J e else C.zero)))
              (C.neg (C.mul (φ v) (univRingFinSum C E (fun e => if (G.src e).val = v.val then J e else C.zero)))) := by
      intro v
      rw [C.sub_def, C.left_distrib, C.mul_comm (φ v) (C.neg _),
          _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_mul, C.mul_comm _ (φ v)]
    rw [_root_.AxiomaticCircuits.lift_finSum_congr C V h_pt, _root_.AxiomaticCircuits.lift_finSum_add, _root_.AxiomaticCircuits.lift_finSum_neg,
        h_fub G.dst, h_fub G.src]
  rw [h_edge, h_vert]
  let A := univRingFinSum C E (fun e => C.mul (φ (G.src e)) (J e))
  let B := univRingFinSum C E (fun e => C.mul (φ (G.dst e)) (J e))
  calc C.add (C.add A (C.neg B)) (C.add B (C.neg A))
    _ = C.add A (C.add (C.neg B) (C.add B (C.neg A))) := C.add_assoc _ _ _
    _ = C.add A (C.add (C.add (C.neg B) B) (C.neg A)) := by rw [← C.add_assoc (C.neg B) B _]
    _ = C.add A (C.add C.zero (C.neg A)) := by rw [C.neg_add_cancel]
    _ = C.add A (C.neg A) := by rw [C.zero_add]
    _ = C.zero := C.add_neg_cancel A

/-- **Theorem UM.15 (`univ_ring_coboundary_pullback_natural`)**:
    Functorial naturality of `univRingCoboundary` along ANY `m177_CircuitGraphHom` over
    ANY `m177_CommRingCore R`: `(f^* (δ_{G2} φ))_e = (δ_{G1} (f^* φ))_e`. -/
theorem univ_ring_coboundary_pullback_natural {R : Type u} (C : m177_CommRingCore R)
    {G1 G2 : m177_CircuitGraphObj} (f : m177_CircuitGraphHom G1 G2)
    (φ : Fin G2.V → R) (e : Fin G1.E) :
    univRingCoboundary C G2.graph φ (f.mapE e) =
      univRingCoboundary C G1.graph (fun v => φ (f.mapV v)) e := by
  unfold univRingCoboundary
  rw [f.comm_src e, f.comm_dst e]

/-- **Theorem UM.16 (`univ_ring_adjoint_defect_dichotomy`)**:
    Universal Adjoint-Defect Conservation Dichotomy over ANY `m177_CommRingCore R`. -/
theorem univ_ring_adjoint_defect_dichotomy {R : Type u} (C : m177_CommRingCore R)
    {m n : Nat} (L : (Fin m → R) → (Fin n → R))
    (L_adj : (Fin n → R) → (Fin m → R))
    (x : Fin m → R) (y : Fin n → R) :
    let defect := C.sub (univRingDot C (L x) y) (univRingDot C x (L_adj y))
    (univRingDot C (L x) y = C.add (univRingDot C x (L_adj y)) defect) ∧
    (univRingDot C (L x) y = univRingDot C x (L_adj y) ↔ defect = C.zero) := by
  dsimp
  let u := univRingDot C (L x) y
  let v := univRingDot C x (L_adj y)
  have h_decomp : u = C.add v (C.sub u v) := by
    rw [C.sub_def, C.add_comm u (C.neg v), ← C.add_assoc v (C.neg v) u,
        C.add_neg_cancel, C.zero_add]
  refine ⟨h_decomp, ⟨?_, ?_⟩⟩
  · intro huv
    rw [huv, C.sub_def, C.add_neg_cancel]
  · intro hdef
    have h := h_decomp
    rw [hdef, C.add_zero] at h
    exact h

/-! ### Part 4: Six Distinct Connected Mathematical Systems in One Zero-Axiom Proof System -/

/-! #### System 1: Boolean Logic / Reachability Semiring (`Bool`, `or` / `and`) -/

def univBoolSemiring : UnivSemiringCore Bool where
  zero := false
  one := true
  add := Bool.or
  mul := Bool.and
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-! #### System 2: Tropical Min-Plus Timing / Shortest-Path Semiring (`TropNat`, `min` / `+`) -/

def uNatAdd : Nat → Nat → Nat
  | 0, b => b
  | a + 1, b => (uNatAdd a b) + 1

def uNatMin : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => (uNatMin a b) + 1

theorem shared_980_uNatAdd_zero_right : ∀ a : Nat, uNatAdd a 0 = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (shared_980_uNatAdd_zero_right a)
private theorem uNatAdd_succ_right : ∀ a b : Nat, uNatAdd a (b + 1) = (uNatAdd a b) + 1
  | 0, _ => rfl
  | a + 1, b => congrArg Nat.succ (uNatAdd_succ_right a b)

private theorem uNatAdd_assoc : ∀ a b c : Nat, uNatAdd (uNatAdd a b) c = uNatAdd a (uNatAdd b c)
  | 0, _, _ => rfl
  | a + 1, b, c => congrArg Nat.succ (uNatAdd_assoc a b c)

theorem shared_46_uNatAdd_comm : ∀ a b : Nat, uNatAdd a b = uNatAdd b a
  | 0, b => (_root_.AxiomaticCircuits.shared_980_uNatAdd_zero_right b).symm
  | a + 1, b => (congrArg Nat.succ (shared_46_uNatAdd_comm a b)).trans (uNatAdd_succ_right b a).symm
private theorem uNatAdd_cancel_left : ∀ c a b : Nat, uNatAdd c a = uNatAdd c b → a = b
  | 0, _, _, h => h
  | c + 1, a, b, h => uNatAdd_cancel_left c a b (Nat.succ.inj h)

private theorem uNatMin_assoc : ∀ a b c : Nat, uNatMin (uNatMin a b) c = uNatMin a (uNatMin b c)
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, 0 => rfl
  | a + 1, b + 1, c + 1 => congrArg Nat.succ (uNatMin_assoc a b c)

private theorem uNatMin_comm : ∀ a b : Nat, uNatMin a b = uNatMin b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => congrArg Nat.succ (uNatMin_comm a b)

private theorem uNatAdd_min_left : ∀ a b c : Nat,
    uNatAdd a (uNatMin b c) = uNatMin (uNatAdd a b) (uNatAdd a c)
  | 0, _, _ => rfl
  | a + 1, b, c => congrArg Nat.succ (uNatAdd_min_left a b c)

private theorem uNatAdd_min_right (a b c : Nat) :
    uNatAdd (uNatMin a b) c = uNatMin (uNatAdd a c) (uNatAdd b c) := by
  rw [_root_.AxiomaticCircuits.shared_46_uNatAdd_comm (uNatMin a b) c, uNatAdd_min_left c a b,
      _root_.AxiomaticCircuits.shared_46_uNatAdd_comm c a, _root_.AxiomaticCircuits.shared_46_uNatAdd_comm c b]

/-- Tropical Min-Plus Timing & Routing Semiring `(ℕ ∪ {+∞}, min, +)`. -/
inductive TropNat : Type
  | fin : Nat → TropNat
  | inf : TropNat

def tropAdd : TropNat → TropNat → TropNat
  | .inf, y => y
  | x, .inf => x
  | .fin a, .fin b => .fin (uNatMin a b)

def tropMul : TropNat → TropNat → TropNat
  | .inf, _ => .inf
  | _, .inf => .inf
  | .fin a, .fin b => .fin (uNatAdd a b)

def univTropNatSemiring : UnivSemiringCore TropNat where
  zero := .inf
  one := .fin 0
  add := tropAdd
  mul := tropMul
  add_assoc := fun x y z => by
    cases x <;> cases y <;> cases z <;> try rfl
    exact congrArg TropNat.fin (uNatMin_assoc _ _ _)
  add_comm := fun x y => by
    cases x <;> cases y <;> try rfl
    exact congrArg TropNat.fin (uNatMin_comm _ _)
  zero_add := fun x => by cases x <;> rfl
  add_zero := fun x => by cases x <;> rfl
  mul_assoc := fun x y z => by
    cases x <;> cases y <;> cases z <;> try rfl
    exact congrArg TropNat.fin (uNatAdd_assoc _ _ _)
  one_mul := fun x => by cases x <;> rfl
  mul_one := fun x => by
    cases x with
    | inf => rfl
    | fin a => exact congrArg TropNat.fin (_root_.AxiomaticCircuits.shared_980_uNatAdd_zero_right a)
  zero_mul := fun x => by cases x <;> rfl
  mul_zero := fun x => by cases x <;> rfl
  left_distrib := fun x y z => by
    cases x <;> cases y <;> cases z <;> try rfl
    exact congrArg TropNat.fin (uNatAdd_min_left _ _ _)
  right_distrib := fun x y z => by
    cases x <;> cases y <;> cases z <;> try rfl
    exact congrArg TropNat.fin (uNatAdd_min_right _ _ _)

def univBoolToTropHom : UnivSemiringHom univBoolSemiring univTropNatSemiring where
  toFun := fun b => match b with | false => .inf | true => .fin 0
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by cases a <;> cases b <;> rfl
  map_mul := fun a b => by cases a <;> cases b <;> rfl

def univTropToBoolHom : UnivSemiringHom univTropNatSemiring univBoolSemiring where
  toFun := fun t => match t with | .inf => false | .fin _ => true
  map_zero := rfl
  map_one := rfl
  map_add := fun x y => by cases x <;> cases y <;> rfl
  map_mul := fun x y => by cases x <;> cases y <;> rfl

/-- **Theorem UM.17 (`univ_bool_trop_adjunction_retract`)**:
    `univBoolToTropHom` is injective and `univTropToBoolHom ∘ univBoolToTropHom = id_Bool`. -/
theorem univ_bool_trop_adjunction_retract :
    (∀ b : Bool, univTropToBoolHom.toFun (univBoolToTropHom.toFun b) = b) ∧
    (∀ a b : Bool, univBoolToTropHom.toFun a = univBoolToTropHom.toFun b → a = b) := by
  refine ⟨fun b => by cases b <;> rfl, fun a b h => ?_⟩
  cases a <;> cases b
  · rfl
  · exact TropNat.noConfusion h
  · exact TropNat.noConfusion h
  · rfl

/-! #### System 3: Constructive Signed Integers (`ZPair`, Grothendieck Group `(ℕ × ℕ, ≈)`) -/

/-- Constructive signed integer pair `(pos, neg)`, canonically unified onto `FieldLean.Core.UGrothPair Nat`. -/
abbrev ZPair : Type := FieldLean.Core.UGrothPair Nat

def zPairEquiv (a b : ZPair) : Prop :=
  uNatAdd a.pos b.neg = uNatAdd b.pos a.neg

def zPairZero : ZPair := ⟨0, 0⟩
def zPairOne  : ZPair := ⟨1, 0⟩
def zPairAdd (a b : ZPair) : ZPair := ⟨uNatAdd a.pos b.pos, uNatAdd a.neg b.neg⟩
def zPairNeg (a : ZPair) : ZPair := ⟨a.neg, a.pos⟩

private theorem uNatAdd_add_add_comm (a b c d : Nat) :
    uNatAdd (uNatAdd a b) (uNatAdd c d) = uNatAdd (uNatAdd a c) (uNatAdd b d) := by
  calc uNatAdd (uNatAdd a b) (uNatAdd c d)
    _ = uNatAdd a (uNatAdd b (uNatAdd c d)) := uNatAdd_assoc a b _
    _ = uNatAdd a (uNatAdd (uNatAdd b c) d) := by rw [← uNatAdd_assoc b c d]
    _ = uNatAdd a (uNatAdd (uNatAdd c b) d) := by rw [_root_.AxiomaticCircuits.shared_46_uNatAdd_comm b c]
    _ = uNatAdd a (uNatAdd c (uNatAdd b d)) := by rw [uNatAdd_assoc c b d]
    _ = uNatAdd (uNatAdd a c) (uNatAdd b d) := (uNatAdd_assoc a c _).symm

/-- **Theorem UM.18 (`univ_zpair_setoid_group_laws`)**:
    `zPairEquiv` is an equivalence relation on `ZPair` and `(ZPair, zPairAdd, zPairNeg, zPairZero)`
    satisfies additive inverse and group laws constructively! -/
theorem univ_zpair_setoid_group_laws :
    (∀ a : ZPair, zPairEquiv a a) ∧
    (∀ {a b : ZPair}, zPairEquiv a b → zPairEquiv b a) ∧
    (∀ {a b c : ZPair}, zPairEquiv a b → zPairEquiv b c → zPairEquiv a c) ∧
    (∀ a : ZPair, zPairEquiv (zPairAdd a (zPairNeg a)) zPairZero) := by
  refine ⟨fun _ => rfl, fun h => h.symm, ?_, ?_⟩
  · intro a b c hab hbc
    unfold zPairEquiv at *
    apply uNatAdd_cancel_left (uNatAdd b.pos b.neg)
    calc uNatAdd (uNatAdd b.pos b.neg) (uNatAdd a.pos c.neg)
      _ = uNatAdd (uNatAdd b.pos a.pos) (uNatAdd b.neg c.neg) := uNatAdd_add_add_comm _ _ _ _
      _ = uNatAdd (uNatAdd a.pos b.pos) (uNatAdd b.neg c.neg) := by rw [_root_.AxiomaticCircuits.shared_46_uNatAdd_comm b.pos a.pos]
      _ = uNatAdd (uNatAdd a.pos b.neg) (uNatAdd b.pos c.neg) := uNatAdd_add_add_comm _ _ _ _
      _ = uNatAdd (uNatAdd b.pos a.neg) (uNatAdd c.pos b.neg) := by rw [hab, hbc]
      _ = uNatAdd (uNatAdd b.pos c.pos) (uNatAdd a.neg b.neg) := uNatAdd_add_add_comm _ _ _ _
      _ = uNatAdd (uNatAdd b.pos c.pos) (uNatAdd b.neg a.neg) := by rw [_root_.AxiomaticCircuits.shared_46_uNatAdd_comm a.neg b.neg]
      _ = uNatAdd (uNatAdd b.pos b.neg) (uNatAdd c.pos a.neg) := uNatAdd_add_add_comm _ _ _ _
  · intro a
    unfold zPairEquiv zPairAdd zPairNeg zPairZero
    dsimp [uNatAdd]
    rw [_root_.AxiomaticCircuits.shared_980_uNatAdd_zero_right]
    exact _root_.AxiomaticCircuits.shared_46_uNatAdd_comm a.pos a.neg

/-- Canonical `ℕ → R` cast into ANY `m177_CommRingCore R`. -/
def univNatCast {R : Type u} (C : m177_CommRingCore R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (univNatCast C n) C.one

private theorem univNatCast_zero {R : Type u} (C : m177_CommRingCore R) :
    univNatCast C 0 = C.zero := rfl

private theorem univNatCast_succ {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univNatCast C (n + 1) = C.add (univNatCast C n) C.one := rfl

/-- Canonical initial integer evaluation `ZPair → R` into ANY `m177_CommRingCore R`. -/
def univZPairEval {R : Type u} (C : m177_CommRingCore R) (z : ZPair) : R :=
  C.sub (univNatCast C z.pos) (univNatCast C z.neg)

private theorem univ_nat_cast_add {R : Type u} (C : m177_CommRingCore R) :
    ∀ a b : Nat, univNatCast C (uNatAdd a b) = C.add (univNatCast C a) (univNatCast C b)
  | 0, b => by
    change univNatCast C b = C.add C.zero (univNatCast C b)
    exact (C.zero_add _).symm
  | a + 1, b => by
    change univNatCast C ((uNatAdd a b) + 1) = C.add (univNatCast C (a + 1)) (univNatCast C b)
    rw [univNatCast_succ, univNatCast_succ, univ_nat_cast_add C a b]
    calc C.add (C.add (univNatCast C a) (univNatCast C b)) C.one
      _ = C.add (univNatCast C a) (C.add (univNatCast C b) C.one) := C.add_assoc _ _ _
      _ = C.add (univNatCast C a) (C.add C.one (univNatCast C b)) := by rw [C.add_comm _ C.one]
      _ = C.add (C.add (univNatCast C a) C.one) (univNatCast C b) := (C.add_assoc _ _ _).symm

/-- **Theorem UM.19 (`univ_zpair_initial_ring_eval_well_defined_and_additive`)**:
    For ANY `m177_CommRingCore R`, `univZPairEval C : ZPair → R` respects `zPairEquiv`
    (`z1 ≈ z2 → eval(z1) = eval(z2)`) and preserves `0`, `1`, and `+`! -/
theorem univ_zpair_initial_ring_eval_well_defined_and_additive {R : Type u}
    (C : m177_CommRingCore R) :
    (univZPairEval C zPairZero = C.zero) ∧
    (univZPairEval C zPairOne = C.one) ∧
    (∀ {z1 z2 : ZPair}, zPairEquiv z1 z2 → univZPairEval C z1 = univZPairEval C z2) ∧
    (∀ z1 z2 : ZPair,
      univZPairEval C (zPairAdd z1 z2) = C.add (univZPairEval C z1) (univZPairEval C z2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold univZPairEval zPairZero
    rw [univNatCast_zero, C.sub_def, C.add_neg_cancel]
  · unfold univZPairEval zPairOne
    rw [univNatCast_succ, univNatCast_zero, C.zero_add, C.sub_def]
    have hz : C.neg C.zero = C.zero := by
      have h := C.neg_add_cancel C.zero; rw [C.add_zero] at h; exact h
    rw [hz, C.add_zero]
  · intro z1 z2 heq
    unfold univZPairEval
    have hcast := congrArg (univNatCast C) heq
    rw [univ_nat_cast_add C z1.pos z2.neg, univ_nat_cast_add C z2.pos z1.neg] at hcast
    let p1 := univNatCast C z1.pos
    let n1 := univNatCast C z1.neg
    let p2 := univNatCast C z2.pos
    let n2 := univNatCast C z2.neg
    change C.add p1 n2 = C.add p2 n1 at hcast
    rw [C.sub_def p1 n1, C.sub_def p2 n2]
    have h1 := congrArg (fun t => C.add t (C.add (C.neg n2) (C.neg n1))) hcast
    dsimp at h1
    have hL : C.add (C.add p1 n2) (C.add (C.neg n2) (C.neg n1)) = C.add p1 (C.neg n1) := by
      rw [C.add_assoc p1 n2 _, ← C.add_assoc n2 (C.neg n2) _, C.add_neg_cancel, C.zero_add]
    have hR : C.add (C.add p2 n1) (C.add (C.neg n2) (C.neg n1)) = C.add p2 (C.neg n2) := by
      rw [C.add_comm (C.neg n2) (C.neg n1), C.add_assoc p2 n1 _,
          ← C.add_assoc n1 (C.neg n1) _, C.add_neg_cancel, C.zero_add]
    rw [hL, hR] at h1
    exact h1
  · intro z1 z2
    unfold univZPairEval zPairAdd
    dsimp
    rw [univ_nat_cast_add C z1.pos z2.pos, univ_nat_cast_add C z1.neg z2.neg,
        C.sub_def, C.sub_def, C.sub_def, _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_add]
    let p1 := univNatCast C z1.pos
    let p2 := univNatCast C z2.pos
    let n1 := univNatCast C z1.neg
    let n2 := univNatCast C z2.neg
    calc C.add (C.add p1 p2) (C.add (C.neg n1) (C.neg n2))
      _ = C.add p1 (C.add p2 (C.add (C.neg n1) (C.neg n2))) := C.add_assoc _ _ _
      _ = C.add p1 (C.add (C.add p2 (C.neg n1)) (C.neg n2)) := by rw [← C.add_assoc p2 _ _]
      _ = C.add p1 (C.add (C.add (C.neg n1) p2) (C.neg n2)) := by rw [C.add_comm p2 (C.neg n1)]
      _ = C.add p1 (C.add (C.neg n1) (C.add p2 (C.neg n2))) := by rw [C.add_assoc (C.neg n1) _ _]
      _ = C.add (C.add p1 (C.neg n1)) (C.add p2 (C.neg n2)) := (C.add_assoc _ _ _).symm

/-! #### Systems 4, 5 & 6: `GF5` (`𝔽₅`), `ComplexExt F` (`F[i]`), & `OrderedField F` -/

def univGF5CommRingCore : m177_CommRingCore GF5 :=
  univNoFToCommRingCore GF5

def univGF5Semiring : UnivSemiringCore GF5 :=
  univCommRingToSemiring univGF5CommRingCore

def univComplexCommRingCore (F : Type u) [OrderedField F] : m177_CommRingCore (ComplexExt F) :=
  univNoFToCommRingCore (ComplexExt F)

def univComplexSemiring (F : Type u) [OrderedField F] : UnivSemiringCore (ComplexExt F) :=
  univCommRingToSemiring (univComplexCommRingCore F)

def univOrderedCommRingCore (F : Type u) [OrderedField F] : m177_CommRingCore F :=
  univNoFToCommRingCore F

def univOrderedSemiring (F : Type u) [OrderedField F] : UnivSemiringCore F :=
  univCommRingToSemiring (univOrderedCommRingCore F)

/-- Canonical Semiring Embedding `OrderedField F ↪ ComplexExt F` (`x ↦ x + 0·i`). -/
def univOrderedToComplexHom (F : Type u) [OrderedField F] :
    UnivSemiringHom (univOrderedSemiring F) (univComplexSemiring F) where
  toFun := ComplexExt.ofReal
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by
    show ComplexExt.mk (a + b) 0 = ComplexExt.mk (a + b) (0 + 0)
    rw [add_zero]
  map_mul := fun a b => by
    show ComplexExt.mk (a * b) 0 = ComplexExt.mk (a * b - 0 * 0) (a * 0 + 0 * b)
    rw [mul_zero, sub_zero, mul_zero, zero_mul, add_zero]

/-- **Theorem UM.20 (`univ_six_math_systems_unified_cohomology_and_functors`)**:
    **Master Six-System Categorical Unification Theorem** connecting `Bool`, `TropNat`,
    `ZPair`, `GF5`, `ComplexExt F`, and `OrderedField F` inside ONE zero-axiom proof graph! -/
theorem univ_six_math_systems_unified_cohomology_and_functors
    {F : Type u} [OrderedField F] {V E : Nat} (G : CircuitGraph V E)
    (φ5 : Fin V → GF5) (J5 : Fin E → GF5)
    (φC : Fin V → ComplexExt F) (JC : Fin E → ComplexExt F)
    (φR : Fin V → F) (JR : Fin E → F) :
    (∀ b : Bool, univTropToBoolHom.toFun (univBoolToTropHom.toFun b) = b) ∧
    (univZPairEval univGF5CommRingCore ⟨5, 0⟩ = GF5.z0) ∧
    (∀ a b : F, (univOrderedToComplexHom F).toFun a = (univOrderedToComplexHom F).toFun b → a = b) ∧
    (univGF5CommRingCore.add
      (univRingDot univGF5CommRingCore (univRingCoboundary univGF5CommRingCore G φ5) J5)
      (univRingDot univGF5CommRingCore φ5 (univRingDivergence univGF5CommRingCore G J5)) = GF5.z0) ∧
    ((univComplexCommRingCore F).add
      (univRingDot (univComplexCommRingCore F) (univRingCoboundary (univComplexCommRingCore F) G φC) JC)
      (univRingDot (univComplexCommRingCore F) φC (univRingDivergence (univComplexCommRingCore F) G JC)) =
        ComplexExt.zero) ∧
    ((univOrderedCommRingCore F).add
      (univRingDot (univOrderedCommRingCore F) (univRingCoboundary (univOrderedCommRingCore F) G φR) JR)
      (univRingDot (univOrderedCommRingCore F) φR (univRingDivergence (univOrderedCommRingCore F) G JR)) =
        (0 : F)) := by
  refine ⟨univ_bool_trop_adjunction_retract.1, rfl, ?_,
          univ_ring_green_gauss_tellegen univGF5CommRingCore G φ5 J5,
          univ_ring_green_gauss_tellegen (univComplexCommRingCore F) G φC JC,
          univ_ring_green_gauss_tellegen (univOrderedCommRingCore F) G φR JR⟩
  intro a b h
  exact congrArg ComplexExt.re h



/-! ### Part 7: Wave 2 Canonical `m177_CommRingCore` & Open-Relation Stock Coherence API -/


/-- Canonical `mul_zero` / `zero_mul` / `neg_zero` / `neg_neg` / `neg_add` / `neg_mul`
    bundle over ANY `m177_CommRingCore R`. -/
theorem univ_cr_ring_core_bundle {R : Type u} (C : m177_CommRingCore R) :
    (∀ a : R, C.mul a C.zero = C.zero) ∧
    (∀ a : R, C.mul C.zero a = C.zero) ∧
    (C.neg C.zero = C.zero) ∧
    (∀ a : R, C.neg (C.neg a) = a) ∧
    (∀ a b : R, C.neg (C.add a b) = C.add (C.neg a) (C.neg b)) ∧
    (∀ a b : R, C.mul (C.neg a) b = C.neg (C.mul a b)) := by
  have h_mz : ∀ a : R, C.mul a C.zero = C.zero := fun a =>
    _root_.AxiomaticCircuits.AlgebraStd.Ring.add_left_cancel C (a := C.mul a C.zero) (by
      rw [← C.left_distrib, C.add_zero, C.add_zero])
  have h_zm : ∀ a : R, C.mul C.zero a = C.zero := fun a => by
    rw [C.mul_comm]; exact h_mz a
  have h_nz : C.neg C.zero = C.zero := by
    have h := C.neg_add_cancel C.zero; rw [C.add_zero] at h; exact h
  have h_nn : ∀ a : R, C.neg (C.neg a) = a := fun a =>
    _root_.AxiomaticCircuits.AlgebraStd.Ring.add_left_cancel C (a := C.neg a) (by
      rw [C.add_neg_cancel, C.neg_add_cancel])
  have h_na : ∀ a b : R, C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := fun a b =>
    _root_.AxiomaticCircuits.AlgebraStd.Ring.add_left_cancel C (a := C.add a b) (by
      rw [C.add_neg_cancel]
      have h1 : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) =
                C.add (C.add a (C.neg a)) (C.add b (C.neg b)) := by
        rw [C.add_assoc a b _, ← C.add_assoc b (C.neg a) (C.neg b),
            C.add_comm b (C.neg a), C.add_assoc (C.neg a) b (C.neg b),
            ← C.add_assoc a (C.neg a) _]
      rw [h1, C.add_neg_cancel, C.add_neg_cancel, C.add_zero])
  have h_nm : ∀ a b : R, C.mul (C.neg a) b = C.neg (C.mul a b) := fun a b =>
    _root_.AxiomaticCircuits.AlgebraStd.Ring.add_left_cancel C (a := C.mul a b) (by
      rw [← C.right_distrib, C.add_neg_cancel, h_zm, C.add_neg_cancel])
  exact ⟨h_mz, h_zm, h_nz, h_nn, h_na, h_nm⟩





theorem _root_.AxiomaticCircuits.t08_mul_interchange {R : Type u} (C : m177_CommRingCore R) (a b c d : R) :
    C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
  rw [C.mul_assoc a b (C.mul c d), ← C.mul_assoc b c d, C.mul_comm b c,
      C.mul_assoc c b d, ← C.mul_assoc a c (C.mul b d)]


/-- Traced-monoidal-to-open-port categorical stock coherence under `UnivOpenRelDagger`. -/
theorem univ_traced_open_port_stock_coherence {K : Type u} {m n k U : Nat}
    (R : m177_ExtOpenPortRel K (m + U) (n + U))
    (S : m177_ExtOpenPortRel K (n + U) (k + U)) :
    (UnivOpenRelECat (K × K)).equiv
      ((UnivOpenRelDagger (K × K)).dagger
        ((UnivOpenRelECat (K × K)).comp
          (univEmbedExtOpenPort R) (univEmbedExtOpenPort S)))
      ((UnivOpenRelECat (K × K)).comp
        ((UnivOpenRelDagger (K × K)).dagger (univEmbedExtOpenPort S))
        ((UnivOpenRelDagger (K × K)).dagger (univEmbedExtOpenPort R))) :=
  (UnivOpenRelDagger (K × K)).dagger_comp
    (univEmbedExtOpenPort R) (univEmbedExtOpenPort S)

/-- Feedback-loop stock substitution congruence in `UnivOpenRelTraced`. -/
theorem univ_open_rel_stock_trace_substitution {S : Type u} {A B U : Type}
    (R1 R2 : UnivOpenRel S (Sum A U) (Sum B U))
    (h_eq : (UnivOpenRelECat S).equiv R1 R2) :
    (UnivOpenRelECat S).equiv
      ((UnivOpenRelTraced S).trace R1)
      ((UnivOpenRelTraced S).trace R2) :=
  (UnivOpenRelTraced S).trace_congr h_eq

/-- Feedback-loop yanking elimination for direct cross-wired COTS buses. -/
theorem univ_open_rel_stock_yanking {S : Type u} (A : Type) :
    (UnivOpenRelECat S).equiv
      ((UnivOpenRelTraced S).trace ((UnivOpenRelSymMonoidal S).braid A A))
      ((UnivOpenRelECat S).id A) :=
  (UnivOpenRelTraced S).trace_yanking A

/-- **Wave 2 Coherence 1 (`univ_open_rel_boucherot_self_adjoint_dagger`)**:
    In `UnivOpenRelDagger S`, any symmetric relation `Q : UnivOpenRel S A A`
    (`Q.rel a b ↔ Q.rel b a`) is self-adjoint (`Q† ≈ Q`), and dagger is involutive
    on every morphism `R : UnivOpenRel S A B` (`R†† ≈ R`). -/
theorem univ_open_rel_boucherot_self_adjoint_dagger {S : Type u} {A B : Type}
    (R : UnivOpenRel S A B) (Q : UnivOpenRel S A A)
    (h_sym : ∀ (a b : A → S), Q.rel a b ↔ Q.rel b a) :
    (UnivOpenRelECat S).equiv
      ((UnivOpenRelDagger S).dagger ((UnivOpenRelDagger S).dagger R)) R ∧
    (UnivOpenRelECat S).equiv
      ((UnivOpenRelDagger S).dagger Q) Q := by
  refine ⟨(UnivOpenRelDagger S).dagger_involutive R, ?_⟩
  intro x y
  exact h_sym y x

/-- **Wave 2 Coherence 2 (`univ_open_rel_trace_postcomp_natural`)**:
    Post-composition naturality (tightening) for `(UnivOpenRelTraced S).trace`
    across a lifted stateless port adapter `id_B ⊗ T` on the external output port. -/
theorem univ_open_rel_trace_postcomp_natural {S : Type u} {A B C U : Type}
    (F : UnivOpenRel S (Sum A U) (Sum B U))
    (H : UnivOpenRel S B C) :
    (UnivOpenRelECat S).equiv
      ((UnivOpenRelTraced S).trace
        ((UnivOpenRelECat S).comp F ((UnivOpenRelSymMonoidal S).tensorHom H ((UnivOpenRelECat S).id U))))
      ((UnivOpenRelECat S).comp ((UnivOpenRelTraced S).trace F) H) := by
  have ht := (UnivOpenRelTraced S).trace_tightening ((UnivOpenRelECat S).id A) F H
  have hidL : (UnivOpenRelECat S).equiv
      ((UnivOpenRelSymMonoidal S).tensorHom ((UnivOpenRelECat S).id A) ((UnivOpenRelECat S).id U))
      ((UnivOpenRelECat S).id (Sum A U)) :=
    (UnivOpenRelSymMonoidal S).tensor_id A U
  have hL : (UnivOpenRelECat S).equiv
      ((UnivOpenRelTraced S).trace
        ((UnivOpenRelECat S).comp
          ((UnivOpenRelSymMonoidal S).tensorHom ((UnivOpenRelECat S).id A) ((UnivOpenRelECat S).id U))
          ((UnivOpenRelECat S).comp F
            ((UnivOpenRelSymMonoidal S).tensorHom H ((UnivOpenRelECat S).id U)))))
      ((UnivOpenRelTraced S).trace
        ((UnivOpenRelECat S).comp F
          ((UnivOpenRelSymMonoidal S).tensorHom H ((UnivOpenRelECat S).id U)))) :=
    (UnivOpenRelTraced S).trace_congr
      ((UnivOpenRelECat S).equiv_trans
        ((UnivOpenRelECat S).comp_congr hidL
          ((UnivOpenRelECat S).equiv_refl _))
        ((UnivOpenRelECat S).id_comp _))
  have hR : (UnivOpenRelECat S).equiv
      ((UnivOpenRelECat S).comp ((UnivOpenRelECat S).id A)
        ((UnivOpenRelECat S).comp ((UnivOpenRelTraced S).trace F) H))
      ((UnivOpenRelECat S).comp ((UnivOpenRelTraced S).trace F) H) :=
    (UnivOpenRelECat S).id_comp _
  exact (UnivOpenRelECat S).equiv_trans
    ((UnivOpenRelECat S).equiv_symm hL)
    ((UnivOpenRelECat S).equiv_trans ht hR)



private def sumAssocFwd {A B D : Type} : Sum (Sum A B) D → Sum A (Sum B D)
  | .inl (.inl a) => .inl a | .inl (.inr b) => .inr (.inl b) | .inr d => .inr (.inr d)
private def sumAssocBwd {A B D : Type} : Sum A (Sum B D) → Sum (Sum A B) D
  | .inl a => .inl (.inl a) | .inr (.inl b) => .inl (.inr b) | .inr (.inr d) => .inr d
private def sumLeftFwd {A : Type} : A → Sum Empty A := .inr
private def sumRightFwd {A : Type} : A → Sum A Empty := .inl
private def univReindexRel {S : Type u} {X Y : Type} (j : Y → X) : UnivOpenRel S X Y where
  rel := fun x y => univFnEq (fun b => x (j b)) y
  ext_congr := fun hx hy hxy b => (hx (j b)).symm.trans ((hxy b).trans (hy b))
private def univCorankRel {S : Type u} {X Y : Type} (i : X → Y) : UnivOpenRel S X Y where
  rel := fun x y => univFnEq x (fun a => y (i a))
  ext_congr := fun hx hy hxy a => (hx a).symm.trans ((hxy a).trans (hy (i a)))

/-- Full Mac Lane Coherent Symmetric Monoidal E-Category structure on `UnivOpenRelECat S`
    satisfying pentagon, triangle, hexagon, and naturality of `α, λ, ρ` with zero axioms. -/
def UnivOpenRelCoherentSymMonoidal (S : Type u) :
    CoherentSymMonoidalECat (UnivOpenRelECat S) :=
  { UnivOpenRelSymMonoidal S with
    assocHom := fun _ _ _ => univReindexRel sumAssocBwd
    assocInv := fun _ _ _ => univReindexRel sumAssocFwd
    assoc_hom_inv := fun _ _ _ x z =>
      ⟨fun ⟨_, hxy, hyz⟩ p => by
        cases p with
        | inl ab => cases ab with
          | inl a => exact (hxy (.inl a)).trans (hyz (.inl (.inl a)))
          | inr b => exact (hxy (.inr (.inl b))).trans (hyz (.inl (.inr b)))
        | inr d => exact (hxy (.inr (.inr d))).trans (hyz (.inr d)),
       fun hxz => ⟨fun q => x (sumAssocBwd q), fun _ => rfl, fun p => by
        cases p with
        | inl ab => cases ab <;> exact hxz _
        | inr d => exact hxz (.inr d)⟩⟩
    assoc_inv_hom := fun _ _ _ x z =>
      ⟨fun ⟨_, hxy, hyz⟩ q => by
        cases q with
        | inl a => exact (hxy (.inl (.inl a))).trans (hyz (.inl a))
        | inr bd => cases bd with
          | inl b => exact (hxy (.inl (.inr b))).trans (hyz (.inr (.inl b)))
          | inr d => exact (hxy (.inr d)).trans (hyz (.inr (.inr d))),
       fun hxz => ⟨fun p => x (sumAssocFwd p), fun _ => rfl, fun q => by
        cases q with
        | inl a => exact hxz (.inl a)
        | inr bd => cases bd <;> exact hxz _⟩⟩
    leftUnitorHom := fun _ => univReindexRel sumLeftFwd
    leftUnitorInv := fun _ => univCorankRel sumLeftFwd
    leftUnitor_hom_inv := fun _ x z =>
      ⟨fun ⟨_, hxy, hyz⟩ p => match p with | .inl e => Empty.elim e | .inr a => (hxy a).trans (hyz a),
       fun hxz => ⟨fun a => x (.inr a), fun _ => rfl, fun a => hxz (.inr a)⟩⟩
    leftUnitor_inv_hom := fun _ x z =>
      ⟨fun ⟨_, hxy, hyz⟩ a => (hxy a).trans (hyz a),
       fun hxz => ⟨fun p => match p with | .inl e => Empty.elim e | .inr a => x a, fun _ => rfl, fun a => hxz a⟩⟩
    rightUnitorHom := fun _ => univReindexRel sumRightFwd
    rightUnitorInv := fun _ => univCorankRel sumRightFwd
    rightUnitor_hom_inv := fun _ x z =>
      ⟨fun ⟨_, hxy, hyz⟩ p => match p with | .inl a => (hxy a).trans (hyz a) | .inr e => Empty.elim e,
       fun hxz => ⟨fun a => x (.inl a), fun _ => rfl, fun a => hxz (.inl a)⟩⟩
    rightUnitor_inv_hom := fun _ x z =>
      ⟨fun ⟨_, hxy, hyz⟩ a => (hxy a).trans (hyz a),
       fun hxz => ⟨fun p => match p with | .inl a => x a | .inr e => Empty.elim e, fun _ => rfl, fun a => hxz a⟩⟩
    assoc_nat := fun f g h x z =>
      ⟨fun ⟨_, ⟨⟨hf, hg⟩, hh⟩, hyz⟩ =>
        ⟨fun q => x (sumAssocBwd q), fun _ => rfl,
         ⟨f.ext_congr (fun _ => rfl) (fun a => hyz (.inl a)) hf,
          g.ext_congr (fun _ => rfl) (fun b => hyz (.inr (.inl b))) hg,
          h.ext_congr (fun _ => rfl) (fun d => hyz (.inr (.inr d))) hh⟩⟩,
       fun ⟨_, hxy, ⟨hf, hg, hh⟩⟩ =>
        ⟨fun p => z (sumAssocFwd p),
         ⟨⟨f.ext_congr (fun a => (hxy (.inl a)).symm) (fun _ => rfl) hf,
           g.ext_congr (fun b => (hxy (.inr (.inl b))).symm) (fun _ => rfl) hg⟩,
          h.ext_congr (fun d => (hxy (.inr (.inr d))).symm) (fun _ => rfl) hh⟩,
         fun q => by cases q with | inl a => rfl | inr bd => cases bd <;> rfl⟩⟩
    leftUnitor_nat := fun f x z =>
      ⟨fun ⟨_, ⟨_, hf⟩, hyz⟩ => ⟨fun a => x (.inr a), fun _ => rfl, f.ext_congr (fun _ => rfl) hyz hf⟩,
       fun ⟨_, hxy, hf⟩ =>
        ⟨fun p => match p with | .inl e => Empty.elim e | .inr a => z a,
         ⟨fun e => Empty.elim e, f.ext_congr (univ_fn_eq_symm hxy) (fun _ => rfl) hf⟩, fun _ => rfl⟩⟩
    rightUnitor_nat := fun f x z =>
      ⟨fun ⟨_, ⟨hf, _⟩, hyz⟩ => ⟨fun a => x (.inl a), fun _ => rfl, f.ext_congr (fun _ => rfl) hyz hf⟩,
       fun ⟨_, hxy, hf⟩ =>
        ⟨fun p => match p with | .inl a => z a | .inr e => Empty.elim e,
         ⟨f.ext_congr (univ_fn_eq_symm hxy) (fun _ => rfl) hf, fun e => Empty.elim e⟩, fun _ => rfl⟩⟩
    pentagon := fun _ _ _ _ x z =>
      ⟨fun ⟨_, h1, h2⟩ =>
        ⟨univSumAppend (fun q => x (.inl (sumAssocBwd q))) (univSumRight x),
         ⟨fun q => by cases q with | inl a => rfl | inr bd => cases bd <;> rfl, fun _ => rfl⟩,
         ⟨fun r => match r with
            | .inl a => x (.inl (.inl (.inl a)))
            | .inr (.inl (.inl b)) => x (.inl (.inl (.inr b)))
            | .inr (.inl (.inr d)) => x (.inl (.inr d))
            | .inr (.inr e) => x (.inr e),
          fun r => by
            cases r with
            | inl a => rfl
            | inr bde => cases bde with | inl bd => cases bd <;> rfl | inr e => rfl,
          ⟨fun a => (h1 (.inl (.inl a))).trans (h2 (.inl a)),
           fun s => by
            cases s with
            | inl b => exact (h1 (.inl (.inr b))).trans (h2 (.inr (.inl b)))
            | inr de => cases de with
              | inl d => exact (h1 (.inr (.inl d))).trans (h2 (.inr (.inr (.inl d))))
              | inr e => exact (h1 (.inr (.inr e))).trans (h2 (.inr (.inr (.inr e))))⟩⟩⟩,
       fun ⟨_, ⟨h1L, h1R⟩, _, h2, ⟨h3L, h3R⟩⟩ =>
        ⟨fun q => match q with
          | .inl (.inl a) => x (.inl (.inl (.inl a))) | .inl (.inr b) => x (.inl (.inl (.inr b)))
          | .inr (.inl d) => x (.inl (.inr d)) | .inr (.inr e) => x (.inr e),
         fun q => by cases q with | inl ab => cases ab <;> rfl | inr de => cases de <;> rfl,
         fun r => by
          cases r with
          | inl a => exact ((h1L (.inl a)).trans (h2 (.inl a))).trans (h3L a)
          | inr bde => cases bde with
            | inl b => exact ((h1L (.inr (.inl b))).trans (h2 (.inr (.inl (.inl b))))).trans (h3R (.inl b))
            | inr de => cases de with
              | inl d => exact ((h1L (.inr (.inr d))).trans (h2 (.inr (.inl (.inr d))))).trans (h3R (.inr (.inl d)))
              | inr e => exact ((h1R e).trans (h2 (.inr (.inr e)))).trans (h3R (.inr (.inr e)))⟩⟩
    triangle := fun _ _ x _ =>
      ⟨fun ⟨_, h1, ⟨h2L, h2R⟩⟩ =>
        ⟨fun a => (h1 (.inl a)).trans (h2L a), fun b => (h1 (.inr (.inr b))).trans (h2R b)⟩,
       fun ⟨hL, hR⟩ =>
        ⟨fun q => match q with | .inl a => x (.inl (.inl a)) | .inr (.inl e) => Empty.elim e | .inr (.inr b) => x (.inr b),
         fun q => by cases q with | inl a => rfl | inr eb => cases eb with | inl e => exact Empty.elim e | inr b => rfl,
         ⟨hL, hR⟩⟩⟩
    hexagon := fun _ _ _ x z =>
      ⟨fun ⟨_, h1, _, ⟨hb1, hb2⟩, h3⟩ =>
        ⟨univSumAppend (fun p => match p with | .inl b => x (.inl (.inr b)) | .inr a => x (.inl (.inl a))) (univSumRight x),
         ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩,
         ⟨fun q => match q with | .inl b => x (.inl (.inr b)) | .inr (.inl a) => x (.inl (.inl a)) | .inr (.inr d) => x (.inr d),
          fun q => by cases q with | inl b => rfl | inr ad => cases ad <;> rfl,
          ⟨fun b => ((h1 (.inr (.inl b))).trans (hb2 (.inl b))).trans (h3 (.inl b)),
           ⟨fun a => ((h1 (.inl a)).trans (hb1 a)).trans (h3 (.inr (.inr a))),
            fun d => ((h1 (.inr (.inr d))).trans (hb2 (.inr d))).trans (h3 (.inr (.inl d)))⟩⟩⟩⟩,
       fun ⟨_, ⟨⟨hb1, hb2⟩, h1R⟩, _, h2, ⟨h3L, ⟨ha, hd⟩⟩⟩ =>
        ⟨fun q => match q with | .inl a => x (.inl (.inl a)) | .inr (.inl b) => x (.inl (.inr b)) | .inr (.inr d) => x (.inr d),
         fun q => by cases q with | inl a => rfl | inr bd => cases bd <;> rfl,
         ⟨fun q => match q with | .inl (.inl b) => z (.inl b) | .inl (.inr d) => z (.inr (.inl d)) | .inr a => z (.inr (.inr a)),
          ⟨fun a => (((hb1 a).trans (h2 (.inr (.inl a)))).trans (ha a)),
           fun bd => match bd with
            | .inl b => ((hb2 b).trans (h2 (.inl b))).trans (h3L b)
            | .inr d => ((h1R d).trans (h2 (.inr (.inr d)))).trans (hd d)⟩,
          fun q => by cases q with | inl b => rfl | inr da => cases da <;> rfl⟩⟩⟩ }


/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/
section SharedKernelDedup

theorem lift01_ring_sub_eq_zero_iff {R : Type u} (CR : m177_CommRingCore R) (a b : R) :
    CR.sub a b = CR.zero ↔ a = b := by
  constructor
  · intro h
    calc a
      _ = CR.add a CR.zero := (CR.add_zero a).symm
      _ = CR.add a (CR.add (CR.neg b) b) := by rw [CR.neg_add_cancel b]
      _ = CR.add (CR.add a (CR.neg b)) b := (CR.add_assoc a (CR.neg b) b).symm
      _ = CR.add (CR.sub a b) b := by rw [← CR.sub_def a b]
      _ = CR.add CR.zero b := by rw [h]
      _ = b := CR.zero_add b
  · intro h
    rw [h, CR.sub_def, CR.add_neg_cancel]

theorem shared_31_ib_subNatNat_self (n : Nat) : Int.subNatNat n n = 0 := by
  unfold Int.subNatNat; rw [Nat.sub_self n]; rfl

section
variable {R : Type u} {F : Type u}
theorem shared_53_sub_add_sub (cr : m177_CommRingCore R) (a b c d : R) :
    cr.sub (cr.add a b) (cr.add c d) = cr.add (cr.sub a c) (cr.sub b d) := by
  rw [cr.sub_def, cr.sub_def, cr.sub_def, _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_add, _root_.AxiomaticCircuits.lift01_ring_add_add_add_comm]
end

theorem shared_68_ib_add_zero (a : Int) : a + 0 = a := by cases a <;> rfl

theorem shared_81_ct_int_mul_one : ∀ x : Int, x * (1 : Int) = x
  | Int.ofNat n => by change Int.ofNat (n * 1) = Int.ofNat n; rw [Nat.mul_one]
  | Int.negSucc n => by change Int.negOfNat (Nat.succ n * 1) = Int.negSucc n; rw [Nat.mul_one]; rfl

section
variable {R : Type u}
theorem lift01_ring_add_right_cancel (cr : m177_CommRingCore R) {a b c : R}
    (h : cr.add a c = cr.add b c) : a = b :=
  have h1 := congrArg (fun x => cr.add x (cr.neg c)) h
  have hl : cr.add (cr.add a c) (cr.neg c) = a :=
    calc
      cr.add (cr.add a c) (cr.neg c)
          = cr.add a (cr.add c (cr.neg c)) := cr.add_assoc a c (cr.neg c)
      _   = cr.add a cr.zero := congrArg (cr.add a) (cr.add_neg_cancel c)
      _   = a := cr.add_zero a
  have hr : cr.add (cr.add b c) (cr.neg c) = b :=
    calc
      cr.add (cr.add b c) (cr.neg c)
          = cr.add b (cr.add c (cr.neg c)) := cr.add_assoc b c (cr.neg c)
      _   = cr.add b cr.zero := congrArg (cr.add b) (cr.add_neg_cancel c)
      _   = b := cr.add_zero b
  hl.symm.trans (h1.trans hr)
end

theorem shared_149_i_zero_add (a : Int) : (0 : Int) + a = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => rfl

theorem shared_164_spec15s49_neg_neg {F : Type u} [O : OrderedField F] (a : F) :
    -(-a) = a := by
  have h1 : (-a) + a = O.zero := O.neg_add_cancel a
  have h2 : -(-a) + ((-a) + a) = -(-a) + O.zero :=
    congrArg (fun x => -(-a) + x) h1
  rw [← O.add_assoc, O.neg_add_cancel, O.zero_add, O.add_zero] at h2
  exact h2.symm

theorem nat_add_sub_cancel : ∀ (n m : Nat), n + m - m = n
  | n, 0 => by rw [Nat.add_zero, Nat.sub_zero]
  | n, m + 1 => by
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact nat_add_sub_cancel n m

section
variable {F : Type u} [OrderedField F]
theorem shared_183_of_mul_div_cancel_left {s x : F} (hs : s ≠ OrderedField.zero) :
    s * (x / s) = x := by
  rw [OrderedField.div_def, OrderedField.mul_comm x (OrderedField.inv s),
      ← OrderedField.mul_assoc s (OrderedField.inv s) x,
      OrderedField.mul_inv_cancel hs, OrderedField.one_mul]
end

theorem t08_of_add_left_cancel {F : Type u} [OrderedField F] {a b c : F}
    (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun x => (-c) + x) h
  dsimp only at h1
  rw [← OrderedField.add_assoc (-c) c a, ← OrderedField.add_assoc (-c) c b,
      OrderedField.neg_add_cancel, OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem shared_235_ib_add_comm (a b : Int) : a + b = b + a := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.add_comm m n)
    | negSucc n => rfl
  | negSucc m => cases b with
    | ofNat n => rfl
    | negSucc n =>
      change Int.negSucc (Nat.succ (m + n)) = Int.negSucc (Nat.succ (n + m))
      exact congrArg (fun x => Int.negSucc (Nat.succ x)) (Nat.add_comm m n)

section
variable {R : Type u}
theorem shared_238_cr_add4_rev (cr : m177_CommRingCore R) (a b c d : R) :
    cr.add (cr.add (cr.add a b) c) d = cr.add (cr.add (cr.add d c) b) a := by
  rw [cr.add_comm (cr.add (cr.add a b) c) d,
      cr.add_comm (cr.add a b) c,
      cr.add_comm a b,
      ← cr.add_assoc d c,
      ← cr.add_assoc (cr.add d c) b a]
end

theorem shared_253_f_mul_div_cancel {K : Type u} [NonOrderedField K] {a b : K}
    (hb : b ≠ NonOrderedField.zero) : b * (a / b) = a := by
  calc
    b * (a / b) = b * (a * NonOrderedField.inv b) := by rw [NonOrderedField.div_def a b]
    _ = b * (NonOrderedField.inv b * a) := by rw [NonOrderedField.mul_comm a (NonOrderedField.inv b)]
    _ = (b * NonOrderedField.inv b) * a := (NonOrderedField.mul_assoc b (NonOrderedField.inv b) a).symm
    _ = NonOrderedField.one * a := by rw [NonOrderedField.mul_inv_cancel hb]
    _ = a := NonOrderedField.one_mul a

theorem shared_261_b10_of_mul_z {F : Type u} [OF : OrderedField F] (a : F) :
    a * OF.zero = OF.zero := mul_zero a

theorem shared_272_cwInt_neg_ofNat_eq_sub (n : Nat) : -(Int.ofNat n) = Int.subNatNat 0 n := by
  cases n <;> rfl

theorem shared_276_zi_sub_eq (a b : Int) : a - b = a + (-b) := Int.sub_eq_add_neg

theorem shared_329_i_mul_comm (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n =>
      change -(Int.ofNat (m * (n + 1))) = -(Int.ofNat ((n + 1) * m))
      exact congrArg (fun x => -(Int.ofNat x)) (Nat.mul_comm m (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n =>
      change -(Int.ofNat ((m + 1) * n)) = -(Int.ofNat (n * (m + 1)))
      exact congrArg (fun x => -(Int.ofNat x)) (Nat.mul_comm (m + 1) n)
    | negSucc n =>
      change Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat ((n + 1) * (m + 1))
      exact congrArg Int.ofNat (Nat.mul_comm (m + 1) (n + 1))

theorem shared_578_i_toSub (a : Int) : ∃ m n : Nat, a = Int.subNatNat m n := by
  cases a with
  | ofNat m => exact ⟨m, 0, (_root_.FieldLean.Core.shared_593_subNatNat_zero_right m).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem shared_353_cwInt_mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub a with ⟨a1, a2, rfl⟩
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub b with ⟨b1, b2, rfl⟩
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub c with ⟨c1, c2, rfl⟩
  rw [_root_.FieldLean.Core.uInt_subNatNat_add, _root_.FieldLean.Core.uInt_subNatNat_mul, _root_.FieldLean.Core.uInt_subNatNat_mul, _root_.FieldLean.Core.uInt_subNatNat_mul,
      _root_.FieldLean.Core.uInt_subNatNat_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  exact congr (congrArg Int.subNatNat (_root_.AxiomaticCircuits.shared_248_n_swap_inner_b _ _ _ _)) (_root_.AxiomaticCircuits.shared_248_n_swap_inner_b _ _ _ _)

theorem lift01_ring_sub_add_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add (C.sub a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.neg_add_cancel, C.add_zero]

theorem shared_388_zi_mul_zero (a : Int) : a * 0 = 0 := Int.mul_zero a

theorem shared_392_b10s07_of_sub_pos_of_lt {F : Type u} [OrderedField F] {a b : F}
    (hab : a < b) : OrderedField.zero < b - a := by
  have h := OrderedField.add_lt_add_left hab (-a)
  rw [OrderedField.neg_add_cancel a, OrderedField.add_comm (-a) b, ← OrderedField.sub_def b a] at h
  exact h

theorem shared_472_fl_int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub x with ⟨a, b, rfl⟩
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub y with ⟨c, d, rfl⟩
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub z with ⟨e, f, rfl⟩
  rw [_root_.FieldLean.Core.uInt_subNatNat_add, _root_.FieldLean.Core.uInt_subNatNat_add, _root_.FieldLean.Core.uInt_subNatNat_add, _root_.FieldLean.Core.uInt_subNatNat_add,
      Nat.add_assoc, Nat.add_assoc]

theorem shared_512_w1a5_zn_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  have : ∀ (x y z : Nat), x + y ≤ z → x ≤ z - y := by
    intro x y
    induction y generalizing x with
    | zero => intro z hz; exact hz
    | succ k ih =>
      intro z hz
      cases z with
      | zero => exact absurd hz (Nat.not_succ_le_zero (x + k))
      | succ m =>
        rw [Nat.succ_sub_succ]
        exact ih x m (Nat.le_of_succ_le_succ hz)
  exact this a b c h

theorem lift_finSum_zero {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univRingFinSum C n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show C.add (univRingFinSum C k (fun _ => C.zero)) C.zero = C.zero
    rw [ih, C.add_zero]

section
variable {R : Type u} {K : Type u}
theorem lift01_ring_eq_zero_of_neg_eq_zero (cr : m177_CommRingCore R) {a : R}
    (h : cr.neg a = cr.zero) : a = cr.zero := by
  calc
    a = cr.neg (cr.neg a) := (_root_.AxiomaticCircuits.AlgebraStd.Ring.neg_neg cr a).symm
    _ = cr.neg cr.zero := by rw [h]
    _ = cr.zero := _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_zero cr
end

theorem shared_563_of_neg_mul_neg {F : Type u} [O : OrderedField F] (a b : F) :
    (-a) * (-b) = a * b := by
  have hmul_zero : ∀ x : F, x * O.zero = O.zero := fun x => by
    have hsum : x * O.zero + x * O.zero = x * O.zero + O.zero := by
      rw [← O.left_distrib, O.zero_add, O.add_zero]
    have h2 := congrArg (fun z => -(x * O.zero) + z) hsum
    dsimp only at h2
    rw [← O.add_assoc, O.neg_add_cancel, O.zero_add,
        ← O.add_assoc, O.neg_add_cancel, O.zero_add] at h2
    exact h2
  have hmul_neg : ∀ x y : F, x * (-y) = -(x * y) := fun x y => by
    have h1 : x * y + x * (-y) = O.zero := by
      rw [← O.left_distrib, O.add_neg_cancel, hmul_zero]
    have h2 := congrArg (fun z => -(x * y) + z) h1
    dsimp only at h2
    rw [← O.add_assoc, O.neg_add_cancel, O.zero_add, O.add_zero] at h2
    exact h2
  have hneg_mul : ∀ x y : F, (-x) * y = -(x * y) := fun x y => by
    rw [O.mul_comm, hmul_neg, O.mul_comm]
  have hneg_neg : ∀ x : F, -(-x) = x := fun x => by
    have h2 := congrArg (fun z => z + x) (O.neg_add_cancel (-x))
    dsimp only at h2
    rw [O.add_assoc, O.neg_add_cancel, O.add_zero, O.zero_add] at h2
    exact h2
  rw [hneg_mul, hmul_neg, hneg_neg]

theorem shared_581_b10_of_add_left_cancel {F : Type u} [OF : OrderedField F]
    {a b c : F} (h : a + b = a + c) : b = c :=
  calc b
    _ = OF.zero + b := (OF.zero_add b).symm
    _ = ((-a) + a) + b := by rw [OF.neg_add_cancel a]
    _ = (-a) + (a + b) := OF.add_assoc (-a) a b
    _ = (-a) + (a + c) := by rw [h]
    _ = ((-a) + a) + c := (OF.add_assoc (-a) a c).symm
    _ = OF.zero + c := by rw [OF.neg_add_cancel a]
    _ = c := OF.zero_add c

theorem shared_590_fl_int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [_root_.AxiomaticCircuits.shared_329_i_mul_comm, _root_.FieldLean.Core.uInt_neg_mul, _root_.AxiomaticCircuits.shared_329_i_mul_comm]

section
variable {K : Type u} [NonOrderedField K]
end

theorem shared_614_mul_neg {F : Type u} [OrderedField F] (a b : F) : a * (-b) = -(a * b) := by
  rw [mul_comm a (-b), neg_mul, mul_comm b a]

theorem shared_618_pdisc_nof_eq_of_mul_left_cancel {K : Type u} [NonOrderedField K]
    {c x y : K} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have h1 := congrArg (NonOrderedField.inv c * ·) h
  dsimp only at h1
  rw [← _root_.AxiomaticCircuits.NonOrderedField.mul_assoc, ← _root_.AxiomaticCircuits.NonOrderedField.mul_assoc,
      NonOrderedField.inv_mul_cancel hc,
      NonOrderedField.one_mul, NonOrderedField.one_mul] at h1
  exact h1

theorem shared_631_foc_neg_add {F : Type u} [OrderedField F] (a b : F) : -(a + b) = (-a) + (-b) := by
  have hcancel : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
      _ = a + (b + ((-a) + (-b))) := add_assoc a b _
      _ = a + ((b + (-a)) + (-b)) := by rw [← add_assoc b (-a) (-b)]
      _ = a + (((-a) + b) + (-b)) := by rw [add_comm b (-a)]
      _ = a + ((-a) + (b + (-b))) := by rw [add_assoc (-a) b (-b)]
      _ = a + ((-a) + 0) := by rw [add_neg_cancel b]
      _ = a + (-a) := by rw [add_zero (-a)]
      _ = 0 := add_neg_cancel a
  calc -(a + b)
    _ = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [hcancel]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

section
variable {R : Type u} (cr : m177_CommRingCore R)
theorem shared_660_spec15s42_add_right_comm (a b c : R) :
    cr.add (cr.add a b) c = cr.add (cr.add a c) b := by
  rw [cr.add_assoc, cr.add_comm b c, ← cr.add_assoc]
end

theorem shared_663_i_one_mul (a : Int) : (1 : Int) * a = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.one_mul n)
  | negSucc n => exact congrArg (fun x => -(Int.ofNat x)) (Nat.one_mul (n + 1))

section
variable {F : Type u} [OrderedField F]
theorem m190_s04_sub_eq_zero_mp {a b : F} (h : a - b = 0) : a = b := by
  have h1 := congrArg (fun t => t + b) h
  dsimp at h1
  rw [sub_add_cancel, zero_add] at h1
  exact h1
end

theorem shared_699_zero_mul {F : Type u} [O : OrderedField F] (a : F) :
    O.zero * a = O.zero := by
  have h1 : O.zero * a + O.zero * a = O.zero * a := by
    rw [← O.right_distrib, O.zero_add]
  have h2 : (O.zero * a + O.zero * a) + (-(O.zero * a)) = O.zero * a + (-(O.zero * a)) :=
    congrArg (fun x => x + (-(O.zero * a))) h1
  rw [O.add_assoc, O.add_neg_cancel, O.add_zero] at h2
  exact h2

theorem shared_713_zi_neg_neg (a : Int) : -(-a) = a := Int.neg_neg a

theorem shared_714_ecg_zero_mul {F : Type u} [OrderedField F] (a : F) : (0 : F) * a = 0 := by
  have h : (0 : F) * a + (0 : F) * a = (0 : F) * a + 0 := by
    rw [← add_mul, zero_add, add_zero]
  calc (0 : F) * a
    _ = 0 + (0 : F) * a := (zero_add _).symm
    _ = (-((0 : F) * a) + (0 : F) * a) + (0 : F) * a := by rw [neg_add_cancel]
    _ = -((0 : F) * a) + ((0 : F) * a + (0 : F) * a) := add_assoc _ _ _
    _ = -((0 : F) * a) + ((0 : F) * a + 0) := by rw [h]
    _ = (-((0 : F) * a) + (0 : F) * a) + 0 := (add_assoc _ _ _).symm
    _ = 0 + 0 := by rw [neg_add_cancel]
    _ = 0 := add_zero 0

section
variable {F : Type u} [OrderedField F]
theorem shared_995_f_inv_pos {a : F} (ha : OrderedField.zero < a) :
    OrderedField.zero < OrderedField.inv a := by
  have ha_ne : a ≠ OrderedField.zero := fun h => OrderedField.lt_irrefl _ (h ▸ ha)
  match OrderedField.lt_trichotomy OrderedField.zero (OrderedField.inv a) with
  | Or.inl h => exact h
  | Or.inr (Or.inl h) =>
    exfalso
    have h01 : (OrderedField.one : F) = OrderedField.zero := by
      rw [← OrderedField.mul_inv_cancel ha_ne, ← h, _root_.AxiomaticCircuits.shared_261_b10_of_mul_z]
    exact OrderedField.lt_irrefl _ (h01 ▸ OrderedField.zero_lt_one)
  | Or.inr (Or.inr h) =>
    exfalso
    have hneg : OrderedField.zero < -OrderedField.inv a := by
      have h1 := OrderedField.add_lt_add_left h (-OrderedField.inv a)
      rw [OrderedField.neg_add_cancel, OrderedField.add_zero] at h1
      exact h1
    have hp : OrderedField.zero < a * (-OrderedField.inv a) := OrderedField.mul_pos ha hneg
    rw [_root_.AxiomaticCircuits.shared_614_mul_neg, OrderedField.mul_inv_cancel ha_ne] at hp
    have h1 := OrderedField.add_lt_add_left hp OrderedField.one
    rw [OrderedField.add_zero, OrderedField.add_neg_cancel] at h1
    exact OrderedField.lt_irrefl _ (OrderedField.lt_trans OrderedField.zero_lt_one h1)
end

theorem t07_of_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : OrderedField.zero < a) (hb : OrderedField.zero < b) :
    OrderedField.zero < a / b := by
  rw [OrderedField.div_def]
  exact OrderedField.mul_pos ha (_root_.AxiomaticCircuits.shared_995_f_inv_pos hb)

theorem shared_723_i_add_left_neg (a : Int) : (-a) + a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => exact _root_.AxiomaticCircuits.shared_31_ib_subNatNat_self (k + 1)
  | negSucc n => exact _root_.AxiomaticCircuits.shared_31_ib_subNatNat_self (n + 1)

theorem shared_726_of_neg_zero {F : Type u} [OrderedField F] :
    -(OrderedField.zero : F) = OrderedField.zero := by
  have h := OrderedField.add_neg_cancel (OrderedField.zero : F)
  rw [OrderedField.zero_add] at h
  exact h

section
variable {K : Type u} [NonOrderedField K]
theorem shared_764_nf_eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  calc a = a + 0 := (_root_.AxiomaticCircuits.add_zero a).symm
    _ = a + ((-b) + b) := by rw [_root_.AxiomaticCircuits.neg_add_cancel]
    _ = (a + (-b)) + b := (NonOrderedField.add_assoc a (-b) b).symm
    _ = (a - b) + b := by rw [← NonOrderedField.sub_def]
    _ = 0 + b := by rw [h]
    _ = b := _root_.AxiomaticCircuits.zero_add b
end

section
variable {K : Type u} [NonOrderedField K]
end

theorem shared_881_i_add_right_neg (a : Int) : a + (-a) = 0 := by
  rw [_root_.AxiomaticCircuits.shared_235_ib_add_comm, _root_.AxiomaticCircuits.shared_723_i_add_left_neg]

theorem shared_781_zi_neg_add (a b : Int) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    rw [_root_.AxiomaticCircuits.shared_472_fl_int_add_assoc a b ((-a) + (-b)), ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc b (-a) (-b),
        _root_.AxiomaticCircuits.shared_235_ib_add_comm b (-a), _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-a) b (-b), _root_.AxiomaticCircuits.shared_881_i_add_right_neg, _root_.AxiomaticCircuits.shared_68_ib_add_zero, _root_.AxiomaticCircuits.shared_881_i_add_right_neg]
  calc -(a + b)
    _ = -(a + b) + 0 := (_root_.AxiomaticCircuits.shared_68_ib_add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [← h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (_root_.AxiomaticCircuits.shared_472_fl_int_add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [_root_.AxiomaticCircuits.shared_723_i_add_left_neg]
    _ = (-a) + (-b) := _root_.AxiomaticCircuits.shared_149_i_zero_add _

theorem shared_791_b10s07_of_lt_of_sub_pos {F : Type u} [OrderedField F] {a b : F}
    (h : OrderedField.zero < b - a) : a < b := by
  have h1 := OrderedField.add_lt_add_left h a
  rw [OrderedField.add_zero a, OrderedField.sub_def b a, OrderedField.add_comm b (-a),
      ← OrderedField.add_assoc a (-a) b, OrderedField.add_neg_cancel a,
      OrderedField.zero_add b] at h1
  exact h1

theorem shared_809_list_append_assoc {α : Type} (l₁ l₂ l₃ : List α) :
    (l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    change a :: ((as ++ l₂) ++ l₃) = a :: (as ++ (l₂ ++ l₃))
    rw [ih]

theorem shared_828_neg_mul {F : Type u} [OrderedField F] (a b : F) : (-a) * b = -(a * b) :=
  neg_mul a b

abbrev OrderedField.mul_nonneg {F : Type u} [self : OrderedField F] {a b : F}
    (ha : OrderedField.zero ≤ a) (hb : OrderedField.zero ≤ b) :
    OrderedField.zero ≤ a * b :=
  _root_.AxiomaticCircuits.mul_nonneg ha hb

theorem lift01_ring_neg_sub {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.sub a b) = C.sub b a := by
  rw [C.sub_def, _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_add, _root_.AxiomaticCircuits.AlgebraStd.Ring.neg_neg, C.add_comm, ← C.sub_def]

theorem shared_880_cwInt_mul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub a with ⟨a1, a2, rfl⟩
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub b with ⟨b1, b2, rfl⟩
  rcases _root_.AxiomaticCircuits.shared_578_i_toSub c with ⟨c1, c2, rfl⟩
  rw [_root_.FieldLean.Core.uInt_subNatNat_mul, _root_.FieldLean.Core.uInt_subNatNat_mul, _root_.FieldLean.Core.uInt_subNatNat_mul, _root_.FieldLean.Core.uInt_subNatNat_mul]
  apply (fun {_dx0} {_dx1} {_dx2} {_dx3} _dx4 => @_root_.FieldLean.Core.shared_522_uGrothToInt_congr_aux _dx0 _dx1 _dx2 _dx3 _dx4)
  rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      _root_.FieldLean.Core.uNat_mul_assoc_aux, _root_.FieldLean.Core.uNat_mul_assoc_aux, _root_.FieldLean.Core.uNat_mul_assoc_aux, _root_.FieldLean.Core.uNat_mul_assoc_aux,
      _root_.FieldLean.Core.uNat_mul_assoc_aux, _root_.FieldLean.Core.uNat_mul_assoc_aux, _root_.FieldLean.Core.uNat_mul_assoc_aux, _root_.FieldLean.Core.uNat_mul_assoc_aux]
  rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b (a1 * (b1 * c1)) (a2 * (b2 * c1)) (a1 * (b2 * c2)) (a2 * (b1 * c2))]
  rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b (a1 * (b1 * c2)) (a2 * (b2 * c2)) (a1 * (b2 * c1)) (a2 * (b1 * c1))]
  rw [Nat.add_comm (a2 * (b2 * c1)) (a2 * (b1 * c2)),
      Nat.add_comm (a2 * (b1 * c1)) (a2 * (b2 * c2))]

section
variable {F : Type u} [OrderedField F]
theorem shared_974_b10s10_of_sub_self (a : F) : a - a = OrderedField.zero := by
  rw [OrderedField.sub_def, OrderedField.add_neg_cancel]
end

theorem shared_983_z_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih =>
    exact ih (Nat.succ.inj h)

end SharedKernelDedup

end AxiomaticCircuits
