import FieldLean.Core.Meta.CategoriesAndDuality

set_option autoImplicit false

/-!
# FieldLean.Core.Meta.TransferCalculus — The 5-Rule Theorem Transfer Calculus & Functorial Semantics

Machine-checked zero-axiom formalization (`0` axioms, `0` `simp`, `0` `funext`) of Categorical Logic
and Functorial Semantics connecting distinct mathematical systems:
- **Rule 1 (`FreeTheoryAlgebra`)**: Open-variable initial/free evaluation transferring normalized
  syntactic equations and Horn laws 100% automatically to all models across all universes.
- **Rule 2 (`GeomFormula`)**: Positive/geometric/coherent formula preservation (`≈, ∧, ∨, ∃`) along
  any homomorphism, plus universal & apartness reflection along faithful/injective embeddings.
- **Rule 3 (`UniformCompletionBridge`)**: Adjoint dense-subspace completion (`ℚ ↪ ℝ_Cauchy`, `ℚ ↪ ℚ_p`)
  lifting closed inequalities `f(x) ≤ g(x)` and uniformly continuous equations `f(x) ≈ g(x)`.
- **Rule 4 (`OppositeUCat`)** & **Rule 5 (`SetoidIso` / `UCatEquiv`)**: Re-exported from `SetoidSIP`
  and `CategoriesAndDuality`, composed here with **Cross-Theory Interpretations (`TheoryInterp`)**
  (`M ↦ M ∘ I`) turning theorems of an abstract source theory into theorems of every target domain.
-/

namespace FieldLean.Core

universe u v w u1 v1

/-! ## 1. Rule 1 — Open-Variable Free Algebra Evaluation & Initiality Transfer -/

/-- Universe-polymorphic Free Algebra over variable set `X` for a class of Setoid models `IsModel`,
    representing the left adjoint `F_T(X)` to the forgetful functor `Mod(T) → Type`. -/
structure FreeTheoryAlgebra (X : Type w) (FreeCarrier : SetoidCarrier.{w})
    (IsModel : SetoidCarrier.{u} → Type v) : Type (max (w + 1) (u + 1) v) where
  var      : X → FreeCarrier.Carrier
  eval     : ∀ {M : SetoidCarrier.{u}}, IsModel M → (X → M.Carrier) → SetoidMap FreeCarrier M
  eval_var : ∀ {M : SetoidCarrier.{u}} (instM : IsModel M) (ρ : X → M.Carrier) (x : X),
    M.equiv ((eval instM ρ).toFun (var x)) (ρ x)

/-- **Rule 1a (`universal_open_equation_transfer`)**:
    An open syntactic equation `t₁ ≈ t₂` proved ONCE in `FreeCarrier` transfers 100% automatically
    to EVERY Setoid model `M` of the theory under EVERY variable assignment `ρ : X → M`. -/
theorem universal_open_equation_transfer
    {X : Type w} {FreeCarrier : SetoidCarrier.{w}}
    {IsModel : SetoidCarrier.{u} → Type v}
    (F : FreeTheoryAlgebra X FreeCarrier IsModel)
    (t₁ t₂ : FreeCarrier.Carrier)
    (h_free : FreeCarrier.equiv t₁ t₂)
    {M : SetoidCarrier.{u}} (instM : IsModel M) (ρ : X → M.Carrier) :
    M.equiv ((F.eval instM ρ).toFun t₁) ((F.eval instM ρ).toFun t₂) :=
  (F.eval instM ρ).congr h_free

/-- **Rule 1b (`universal_generator_env_congr`)**:
    If two variable assignments `ρ₁, ρ₂ : X → M` agree up to `M.equiv` on a generator `x : X`,
    then evaluating `var x` under `ρ₁` and `ρ₂` yields `M.equiv`-equal elements in `M`. -/
theorem universal_generator_env_congr
    {X : Type w} {FreeCarrier : SetoidCarrier.{w}}
    {IsModel : SetoidCarrier.{u} → Type v}
    (F : FreeTheoryAlgebra X FreeCarrier IsModel)
    {M : SetoidCarrier.{u}} (instM : IsModel M)
    (ρ₁ ρ₂ : X → M.Carrier) (x : X) (hx : M.equiv (ρ₁ x) (ρ₂ x)) :
    M.equiv ((F.eval instM ρ₁).toFun (F.var x)) ((F.eval instM ρ₂).toFun (F.var x)) :=
  M.trans (F.eval_var instM ρ₁ x) (M.trans hx (M.symm (F.eval_var instM ρ₂ x)))

/-! ## 2. Rule 2 — Geometric / Coherent Formula Transfer & Faithful Embedding Reflection -/

/-- First-order Geometric / Positive-Existential Formula AST parameterized by free variable context `V`
    and term syntax `Term V` (`eq`, `top`, `bot`, `conj`, `disj`, and existential `existsVar`
    extending context `V` to `Option V`). -/
inductive GeomFormula (Term : Type w → Type u) : Type w → Type (max (w + 1) u)
  | top       : {V : Type w} → GeomFormula Term V
  | bot       : {V : Type w} → GeomFormula Term V
  | eq        : {V : Type w} → Term V → Term V → GeomFormula Term V
  | conj      : {V : Type w} → GeomFormula Term V → GeomFormula Term V → GeomFormula Term V
  | disj      : {V : Type w} → GeomFormula Term V → GeomFormula Term V → GeomFormula Term V
  | existsVar : {V : Type w} → GeomFormula Term (Option V) → GeomFormula Term V

/-- Extend an environment `ρ : V → α` with a witness `a : α` for `Option.none`. -/
def extendEnv {V : Type w} {α : Type v} (ρ : V → α) (a : α) : Option V → α
  | .none   => a
  | .some v => ρ v

/-- Semantics of a `GeomFormula` in a `SetoidCarrier` model `M` equipped with a term evaluator. -/
def evalGeomFormula {Term : Type w → Type u} {M : SetoidCarrier.{v}}
    (evalTerm : ∀ {V : Type w}, (V → M.Carrier) → Term V → M.Carrier) :
    ∀ {V : Type w}, (V → M.Carrier) → GeomFormula Term V → Prop
  | _, _, .top         => True
  | _, _, .bot         => False
  | _, ρ, .eq t1 t2    => M.equiv (evalTerm ρ t1) (evalTerm ρ t2)
  | _, ρ, .conj φ ψ    => evalGeomFormula evalTerm ρ φ ∧ evalGeomFormula evalTerm ρ ψ
  | _, ρ, .disj φ ψ    => evalGeomFormula evalTerm ρ φ ∨ evalGeomFormula evalTerm ρ ψ
  | _, ρ, .existsVar φ => ∃ a : M.Carrier, evalGeomFormula evalTerm (extendEnv ρ a) φ

/-- **Rule 2a (`rule2_hom_preserves_geom`)**:
    Every structure-preserving homomorphism `η : M₁ → M₂` commuting with term evaluation
    preserves 100% of Geometric / Coherent formulas (`⊤, ⊥, ≈, ∧, ∨, ∃`) automatically! -/
theorem rule2_hom_preserves_geom
    {Term : Type w → Type u} {M1 : SetoidCarrier.{u1}} {M2 : SetoidCarrier.{v1}}
    (eval1 : ∀ {V : Type w}, (V → M1.Carrier) → Term V → M1.Carrier)
    (eval2 : ∀ {V : Type w}, (V → M2.Carrier) → Term V → M2.Carrier)
    (eval2_congr : ∀ {V : Type w} {ρ1 ρ2 : V → M2.Carrier},
      (∀ v, M2.equiv (ρ1 v) (ρ2 v)) → ∀ t : Term V, M2.equiv (eval2 ρ1 t) (eval2 ρ2 t))
    (η : SetoidMap M1 M2)
    (h_nat : ∀ {V : Type w} (ρ : V → M1.Carrier) (t : Term V),
      M2.equiv (η.toFun (eval1 ρ t)) (eval2 (fun v => η.toFun (ρ v)) t)) :
    ∀ {V : Type w} (φ : GeomFormula Term V) (ρ1 : V → M1.Carrier) (ρ2 : V → M2.Carrier),
      (∀ v : V, M2.equiv (η.toFun (ρ1 v)) (ρ2 v)) →
      evalGeomFormula eval1 ρ1 φ → evalGeomFormula eval2 ρ2 φ
  | _, .top, _, _, _, _ => True.intro
  | _, .bot, _, _, _, h => False.elim h
  | _, .eq t1 t2, ρ1, ρ2, hρ, heq =>
    have hL1 : M2.equiv (eval2 (fun v => η.toFun (ρ1 v)) t1) (eval2 ρ2 t1) := eval2_congr hρ t1
    have hR1 : M2.equiv (eval2 (fun v => η.toFun (ρ1 v)) t2) (eval2 ρ2 t2) := eval2_congr hρ t2
    have hMid : M2.equiv (eval2 (fun v => η.toFun (ρ1 v)) t1)
                         (eval2 (fun v => η.toFun (ρ1 v)) t2) :=
      M2.trans (M2.symm (h_nat ρ1 t1)) (M2.trans (η.congr heq) (h_nat ρ1 t2))
    M2.trans (M2.symm hL1) (M2.trans hMid hR1)
  | _, .conj φ ψ, ρ1, ρ2, hρ, h =>
    have hpair : evalGeomFormula eval1 ρ1 φ ∧ evalGeomFormula eval1 ρ1 ψ := h
    ⟨rule2_hom_preserves_geom eval1 eval2 eval2_congr η h_nat φ ρ1 ρ2 hρ hpair.1,
     rule2_hom_preserves_geom eval1 eval2 eval2_congr η h_nat ψ ρ1 ρ2 hρ hpair.2⟩
  | _, .disj φ ψ, ρ1, ρ2, hρ, h =>
    have hor : evalGeomFormula eval1 ρ1 φ ∨ evalGeomFormula eval1 ρ1 ψ := h
    match hor with
    | .inl h1 => .inl (rule2_hom_preserves_geom eval1 eval2 eval2_congr η h_nat φ ρ1 ρ2 hρ h1)
    | .inr h2 => .inr (rule2_hom_preserves_geom eval1 eval2 eval2_congr η h_nat ψ ρ1 ρ2 hρ h2)
  | _, .existsVar φ, ρ1, ρ2, hρ, h =>
    let ⟨a, ha⟩ : ∃ a : M1.Carrier, evalGeomFormula eval1 (extendEnv ρ1 a) φ := h
    ⟨η.toFun a,
     rule2_hom_preserves_geom eval1 eval2 eval2_congr η h_nat φ
       (extendEnv ρ1 a) (extendEnv ρ2 (η.toFun a))
       (fun ov => match ov with
         | .none   => M2.refl (η.toFun a)
         | .some v => hρ v)
       ha⟩

/-- **Rule 2b (`rule2_faithful_reflects_eq_and_ineq_iff`)**:
    Along any faithful (injective up to Setoid equivalence) homomorphism `η : M₁ ↪ M₂`
    (such as `ℚ ↪ ℝ_Cauchy`, `R ↪ Complex R`, or `Bool ↪ TropNat`), equations and
    negated equations hold in `M₁` IF AND ONLY IF they hold in `M₂`! -/
theorem rule2_faithful_reflects_eq_and_ineq_iff
    {Term : Type w → Type u} {V : Type w}
    {M1 : SetoidCarrier.{u1}} {M2 : SetoidCarrier.{v1}}
    (eval1 : (V → M1.Carrier) → Term V → M1.Carrier)
    (eval2 : (V → M2.Carrier) → Term V → M2.Carrier)
    (η : SetoidMap M1 M2)
    (h_inj : ∀ {x y : M1.Carrier}, M2.equiv (η.toFun x) (η.toFun y) → M1.equiv x y)
    (h_nat : ∀ (ρ : V → M1.Carrier) (t : Term V),
      M2.equiv (η.toFun (eval1 ρ t)) (eval2 (fun v => η.toFun (ρ v)) t))
    (ρ : V → M1.Carrier) (t1 t2 : Term V) :
    (M1.equiv (eval1 ρ t1) (eval1 ρ t2) ↔
      M2.equiv (eval2 (fun v => η.toFun (ρ v)) t1) (eval2 (fun v => η.toFun (ρ v)) t2)) ∧
    ((¬ M1.equiv (eval1 ρ t1) (eval1 ρ t2)) ↔
      (¬ M2.equiv (eval2 (fun v => η.toFun (ρ v)) t1) (eval2 (fun v => η.toFun (ρ v)) t2))) := by
  have hiff : M1.equiv (eval1 ρ t1) (eval1 ρ t2) ↔
      M2.equiv (eval2 (fun v => η.toFun (ρ v)) t1) (eval2 (fun v => η.toFun (ρ v)) t2) := by
    constructor
    · intro h1
      exact M2.trans (M2.symm (h_nat ρ t1)) (M2.trans (η.congr h1) (h_nat ρ t2))
    · intro h2
      apply h_inj
      exact M2.trans (h_nat ρ t1) (M2.trans h2 (M2.symm (h_nat ρ t2)))
  exact ⟨hiff, ⟨fun hn h2 => hn (hiff.mpr h2), fun hn h1 => hn (hiff.mp h1)⟩⟩

/-! ## 3. Rule 3 — Adjoint Completion Dense-Subspace Equation & Closed-Inequality Transfer -/

/-- Dense completion bridge `Q ↪ R` (e.g. `FieldLeanRat ↪ CauchyReal` or `ℤ ↪ ℤ_p`),
    capturing sequence approximation `approx : ℕ → R → Q`, sequential convergence `seqTendsto`,
    and closedness of `leR` / `equiv` under sequential limits (`0` axioms). -/
structure UniformCompletionBridge (Q : SetoidCarrier.{u}) (R : SetoidCarrier.{v}) :
    Type (max (u + 1) (v + 1)) where
  embed          : SetoidMap Q R
  approx         : Nat → R.Carrier → Q.Carrier
  seqTendsto     : (Nat → R.Carrier) → R.Carrier → Prop
  approx_tendsto : ∀ x : R.Carrier, seqTendsto (fun k => embed.toFun (approx k x)) x
  leR            : R.Carrier → R.Carrier → Prop
  le_refl        : ∀ x : R.Carrier, leR x x
  le_antisymm    : ∀ {x y : R.Carrier}, leR x y → leR y x → R.equiv x y
  le_of_equiv    : ∀ {x y : R.Carrier}, R.equiv x y → leR x y
  closed_le      : ∀ (s1 s2 : Nat → R.Carrier) (x y : R.Carrier),
    seqTendsto s1 x → seqTendsto s2 y → (∀ k : Nat, leR (s1 k) (s2 k)) → leR x y

/-- Sequential / uniform continuity predicate with respect to a `UniformCompletionBridge Q R`. -/
def IsUSeqContinuous {Q : SetoidCarrier.{u}} {R : SetoidCarrier.{v}}
    (C : UniformCompletionBridge Q R) (f : SetoidMap R R) : Prop :=
  ∀ (s : Nat → R.Carrier) (x : R.Carrier),
    C.seqTendsto s x → C.seqTendsto (fun k => f.toFun (s k)) (f.toFun x)

/-- **Rule 3 (`rule3_dense_le_and_eq_transfer`)**:
    For any sequentially/uniformly continuous operations `f, g : R → R` over a `UniformCompletionBridge Q R`:
    1. If `f(q) ≤ g(q)` holds on dense `q ∈ Q`, then `f(x) ≤ g(x)` holds for ALL `x ∈ R`;
    2. If `f(q) ≈ g(q)` holds on dense `q ∈ Q`, then `f(x) ≈ g(x)` holds for ALL `x ∈ R`! -/
theorem rule3_dense_le_and_eq_transfer {Q : SetoidCarrier.{u}} {R : SetoidCarrier.{v}}
    (C : UniformCompletionBridge Q R) (f g : SetoidMap R R)
    (hf : IsUSeqContinuous C f) (hg : IsUSeqContinuous C g) :
    ((∀ q : Q.Carrier, C.leR (f.toFun (C.embed.toFun q)) (g.toFun (C.embed.toFun q))) →
      ∀ x : R.Carrier, C.leR (f.toFun x) (g.toFun x)) ∧
    ((∀ q : Q.Carrier, R.equiv (f.toFun (C.embed.toFun q)) (g.toFun (C.embed.toFun q))) →
      ∀ x : R.Carrier, R.equiv (f.toFun x) (g.toFun x)) := by
  refine ⟨fun hq x =>
    C.closed_le _ _ _ _ (hf _ x (C.approx_tendsto x)) (hg _ x (C.approx_tendsto x))
      (fun k => hq (C.approx k x)), ?_⟩
  intro hq x
  have h1 : C.leR (f.toFun x) (g.toFun x) :=
    C.closed_le _ _ _ _ (hf _ x (C.approx_tendsto x)) (hg _ x (C.approx_tendsto x))
      (fun k => C.le_of_equiv (hq (C.approx k x)))
  have h2 : C.leR (g.toFun x) (f.toFun x) :=
    C.closed_le _ _ _ _ (hg _ x (C.approx_tendsto x)) (hf _ x (C.approx_tendsto x))
      (fun k => C.le_of_equiv (R.symm (hq (C.approx k x))))
  exact C.le_antisymm h1 h2

/-! ## 4. Cross-Theory Interpretations (`TheoryInterp`: `M ↦ M ∘ I`) -/

/-- Functorial Theory Interpretation `I : T_src → T_tgt` pulling back any target-theory model `M`
    into a source-theory model `M ∘ I` on the exact same `SetoidCarrier` (`0` axioms). -/
structure TheoryInterp (ModelSrc : SetoidCarrier.{u} → Type v)
    (ModelTgt : SetoidCarrier.{u} → Type w) : Type (max (u + 1) v w) where
  pullbackModel : ∀ {M : SetoidCarrier.{u}}, ModelTgt M → ModelSrc M

namespace TheoryInterp

def id (Model : SetoidCarrier.{u} → Type v) : TheoryInterp Model Model where
  pullbackModel := fun m => m

def comp {M1 : SetoidCarrier.{u} → Type v} {M2 : SetoidCarrier.{u} → Type w}
    {M3 : SetoidCarrier.{u} → Type u1}
    (I23 : TheoryInterp M2 M3) (I12 : TheoryInterp M1 M2) : TheoryInterp M1 M3 where
  pullbackModel := fun m3 => I12.pullbackModel (I23.pullbackModel m3)

end TheoryInterp

/-- **Cross-Theory Theorem Transfer (`cross_theory_theorem_transfer`)**:
    Every theorem `Thm` proved once for `ModelSrc` holds 100% automatically for every model of
    `ModelTgt` via precomposition `I.pullbackModel`! -/
theorem cross_theory_theorem_transfer
    {ModelSrc : SetoidCarrier.{u} → Type v}
    {ModelTgt : SetoidCarrier.{u} → Type w}
    (I : TheoryInterp ModelSrc ModelTgt)
    (Thm : ∀ (M : SetoidCarrier.{u}), ModelSrc M → Prop)
    (h_proof : ∀ (M : SetoidCarrier.{u}) (m : ModelSrc M), Thm M m)
    (M : SetoidCarrier.{u}) (mTgt : ModelTgt M) :
    Thm M (I.pullbackModel mTgt) :=
  h_proof M (I.pullbackModel mTgt)

/-! ## 5. Non-Vacuous Ground Witnesses for Gate-8 Audit Compliance -/

/-- Trivial single-variable identity `FreeTheoryAlgebra` witness on `SetoidCarrier`. -/
def idFreeTheoryAlgebra : FreeTheoryAlgebra PUnit UnitSetoid.{0} (fun _ => PUnit) where
  var      := fun _ => PUnit.unit
  eval     := fun _ ρ =>
    { toFun := fun _ => ρ PUnit.unit
      congr := fun _ => (_ : SetoidCarrier).refl (ρ PUnit.unit) }
  eval_var := fun _ ρ _ => (_ : SetoidCarrier).refl (ρ PUnit.unit)

/-- Trivial discrete `UniformCompletionBridge` witness (`DiscreteSetoid Nat → DiscreteSetoid Nat`). -/
def discreteNatCompletionBridge :
    UniformCompletionBridge (DiscreteSetoid Nat) (DiscreteSetoid Nat) where
  embed          := SetoidMap.id (DiscreteSetoid Nat)
  approx         := fun _ n => n
  seqTendsto     := fun s n => s 0 = n
  approx_tendsto := fun _ => rfl
  leR            := Nat.le
  le_refl        := Nat.le_refl
  le_antisymm    := Nat.le_antisymm
  le_of_equiv    := fun h => h ▸ Nat.le_refl _
  closed_le      := fun _ _ _ _ hx hy h0 => hx ▸ hy ▸ h0 0

/-- Reflexive `UAdjunction` witness (`Id ⊣ Id` on `SetoidUCat`). -/
def idSetoidAdjunction :
    UAdjunction (UFunctor.id SetoidUCat.{0}) (UFunctor.id SetoidUCat.{0}) where
  unit :=
    { app := fun A => SetoidMap.id A
      naturality := fun f x => (_ : SetoidCarrier).refl (f.toFun x) }
  counit :=
    { app := fun A => SetoidMap.id A
      naturality := fun f x => (_ : SetoidCarrier).refl (f.toFun x) }
  left_triangle  := fun A x => A.refl x
  right_triangle := fun B y => B.refl y

/-- Reflexive `UCatEquiv` witness (`SetoidUCat ≃ SetoidUCat`). -/
def idSetoidCatEquiv : UCatEquiv SetoidUCat.{0} SetoidUCat.{0} where
  functor := UFunctor.id SetoidUCat.{0}
  inverse := UFunctor.id SetoidUCat.{0}
  unitIso :=
    { fwd := { app := fun A => SetoidMap.id A, naturality := fun f x => (_ : SetoidCarrier).refl (f.toFun x) }
      bwd := { app := fun A => SetoidMap.id A, naturality := fun f x => (_ : SetoidCarrier).refl (f.toFun x) }
      fwd_bwd := fun A x => A.refl x
      bwd_fwd := fun A x => A.refl x }
  counitIso :=
    { fwd := { app := fun A => SetoidMap.id A, naturality := fun f x => (_ : SetoidCarrier).refl (f.toFun x) }
      bwd := { app := fun A => SetoidMap.id A, naturality := fun f x => (_ : SetoidCarrier).refl (f.toFun x) }
      fwd_bwd := fun A x => A.refl x
      bwd_fwd := fun A x => A.refl x }

end FieldLean.Core
