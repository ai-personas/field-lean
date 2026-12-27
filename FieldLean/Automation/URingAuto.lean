import Lean
import FieldLean.Core.Normalizers

/-!
# FieldLean.Automation.URingAuto — Zero-Axiom Reflective Ring Automation (`u_ring_auto` & `u_ring_rw`)

Companion elaboration-time proof-producing automation outside `FieldLeanCore` and `FieldLean/All.lean`
(so the 113-file canonical mathematical DAG remains strictly `Init`-only with zero `import Lean`).

Provides two LCF-style, strictly zero-axiom tactics:
1. **`u_ring_auto` (`u_ring_auto R`)**:
   - Introduces leading `let` bindings, recursively splits `And` conjunctions, peels outer
     `SetoidMap.toFun` congruences (`f.congr`), and automatically locates a `USetoidCommRing S`
     instance in the local context (including via projections from `USetoidLocalRing`,
     `UHeytingField`, `USetoidOrderedField`, and `UCauchyCompleteField`).
   - Reifies `lhs` and `rhs` across **arbitrary parenthesization**, zeta-expanding local `let`
     bindings, concrete `unatCast` numerals, and transparent non-recursive carrier/projection
     definitions (`UQuat`, `UOct`, `UMat2`, `UMat3`, etc.) while interning opaque subexpressions
     as atoms; splits product/compound Setoids (`UQuatSetoid`, `UOctSetoid`, `SetoidProd`)
     automatically.
   - Emits the pure `Init`-only kernel proof term `@uCommRingNorm_decide S R ρ e1 e2 rfl`.
2. **`u_ring_rw [lhs => rhs]` (`u_ring_rw [lhs => rhs] using R`, `u_ring_rw [lhs => rhs] with hCongr`)**:
   - Automatically certifies `h : S.equiv lhs rhs` via `@uCommRingNorm_decide ... rfl` (0 axioms)
     and performs **deep zero-axiom Setoid subterm rewriting** inside compound goals:
     - `Prop`-valued predicates: `ExtPred.holds`, `USetoidOrderedField.le`, `S.equiv`,
       and compound logical formulas (`And`, `Or`, `Not`, non-dependent `→`, `Iff`);
     - `Type v`-valued constructive witnesses: `USetoidOrderedField.lt`,
       `UHeytingField.apartZero`, and `USetoidLocalRing.IsUnitW`;
     - **User-extensible `Prop` and `Type v` congruences** via `with hCongr` for arbitrary
       user-defined unary/binary predicates and relations (`∀ {x y}, S.equiv x y → P x → P y`
       or `P x ↔ P y`);
     - Nested carrier contexts: `SetoidMap.toFun`, `add`, `mul`, `sub`, `neg`.

Because `MetaM` executes strictly at elaboration time and emits pure `Init`-only proof terms,
every theorem or `Type`-valued witness proved by `u_ring_auto` / `u_ring_rw` depends on
**strictly zero kernel axioms** (`propext = Quot.sound = Classical.choice = sorryAx = 0`)
and **zero `Lean.*` constants**.
-/

namespace FieldLean.Automation

open Lean Meta Elab Tactic FieldLean.Core

private structure ReifyCtx where
  u     : Level
  S     : Expr
  R     : Expr
  rRing : Expr
  rSemi : Expr
  rMon  : Expr

private def mkReifyCtx (u : Level) (S R : Expr) : ReifyCtx :=
  let rRing := mkAppN (.const ``USetoidCommRing.toUSetoidRing [u]) #[S, R]
  let rSemi := mkAppN (.const ``USetoidRing.toUSetoidSemiring [u]) #[S, rRing]
  let rMon  := mkAppN (.const ``USetoidSemiring.toUSetoidCommMonoid [u]) #[S, rSemi]
  { u, S, R, rRing, rSemi, rMon }

private def internAtom (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Nat := do
  let cur ← atoms.get
  for h : i in [:cur.size] do
    if cur[i] == e || (← isDefEq cur[i] e) then
      return i
  let idx := cur.size
  atoms.modify (·.push e)
  return idx

private def mkNatExpr (n : Nat) : Expr := .lit (.natVal n)
private def mkURingZero : Expr := .const ``URingExpr.zero []
private def mkURingOne  : Expr := .const ``URingExpr.one []
private def mkURingVar (i : Nat) : Expr := .app (.const ``URingExpr.var []) (mkNatExpr i)
private def mkURingAdd (a b : Expr) : Expr := mkAppN (.const ``URingExpr.add []) #[a, b]
private def mkURingSub (a b : Expr) : Expr := mkAppN (.const ``URingExpr.sub []) #[a, b]
private def mkURingMul (a b : Expr) : Expr := mkAppN (.const ``URingExpr.mul []) #[a, b]
private def mkURingNeg (a : Expr) : Expr := .app (.const ``URingExpr.neg []) a

private def mkURingNatCast : Nat → Expr
  | 0     => mkURingZero
  | n + 1 => mkURingAdd (mkURingNatCast n) mkURingOne

private partial def extractNatLitMeta (e : Expr) : MetaM (Option Nat) := do
  let e' ← whnf e
  match e'.consumeMData with
  | .lit (.natVal k) => return some k
  | .const ``Nat.zero _ => return some 0
  | .app (.const ``Nat.succ _) a =>
    if let some k ← extractNatLitMeta a then return some (k + 1) else return none
  | _ => return none

private partial def isPureFVarProjChain : Expr → Bool
  | .fvar _ => true
  | .proj _ _ inner => isPureFVarProjChain inner
  | _ => false

private partial def reduceCarrierProj (fuel : Nat) (e : Expr) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let e0 := (← instantiateMVars e).consumeMData
  if isPureFVarProjChain e0 then return none
  if let .proj s i inner := e0 then
    if let some reduced ← reduceProj? e0 then
      return some reduced
    if let some inner' ← reduceCarrierProj (fuel - 1) inner then
      let stepped := Expr.proj s i inner'
      if let some reduced ← reduceProj? stepped then
        return some reduced
      return some stepped
    if let some innerUnf ← unfoldDefinition? inner then
      let stepped := Expr.proj s i innerUnf
      if let some reduced ← reduceProj? stepped then
        return some reduced
      return ← reduceCarrierProj (fuel - 1) stepped
    return none
  let fn := e0.getAppFn.consumeMData
  if let .const c _ := fn then
    if (← getEnv).isProjectionFn c then
      if let some unfolded ← unfoldDefinition? e0 then
        if let some reduced ← reduceCarrierProj (fuel - 1) unfolded then
          return some reduced
        return some unfolded
    else
      if let some unfolded ← unfoldDefinition? e0 then
        return some unfolded
  return none

private def isRingOpHead (ctx : ReifyCtx) (e : Expr) : MetaM Bool := do
  let e0 := e.consumeMData
  if e0.isLet then return true
  let fn := e0.getAppFn.consumeMData
  let args := e0.getAppArgs
  if let .const c _ := fn then
    if c == ``USetoidCommMonoid.zero && args.size == 2 then
      return ← isDefEq args[1]! ctx.rMon
    if c == ``USetoidSemiring.one && args.size == 2 then
      return ← isDefEq args[1]! ctx.rSemi
    if c == ``USetoidCommMonoid.add && args.size == 4 then
      return ← isDefEq args[1]! ctx.rMon
    if c == ``USetoidSemiring.mul && args.size == 4 then
      return ← isDefEq args[1]! ctx.rSemi
    if c == ``USetoidRing.sub && args.size == 4 then
      return ← isDefEq args[1]! ctx.rRing
    if c == ``USetoidRing.neg && args.size == 3 then
      return ← isDefEq args[1]! ctx.rRing
    if c == ``unatCast && args.size == 3 then
      return ← isDefEq args[1]! ctx.rSemi
  return false

private partial def reifyRingExpr (ctx : ReifyCtx) (atoms : IO.Ref (Array Expr)) (e : Expr)
    (unfoldFuel : Nat := 16) : MetaM Expr := do
  let e0 := (← instantiateMVars e).consumeMData
  if let .fvar fvarId := e0 then
    if let some ldecl := (← getLCtx).find? fvarId then
      if let some val := ldecl.value? then
        return ← reifyRingExpr ctx atoms val unfoldFuel
  if let .letE _ _ v b _ := e0 then
    return ← reifyRingExpr ctx atoms (b.instantiate1 v) unfoldFuel
  let fn := e0.getAppFn.consumeMData
  let args := e0.getAppArgs
  if let .const c _ := fn then
    if c == ``USetoidCommMonoid.zero && args.size == 2 then
      if ← isDefEq args[1]! ctx.rMon then
        return mkURingZero
    else if c == ``USetoidSemiring.one && args.size == 2 then
      if ← isDefEq args[1]! ctx.rSemi then
        return mkURingOne
    else if c == ``USetoidCommMonoid.add && args.size == 4 then
      if ← isDefEq args[1]! ctx.rMon then
        let a ← reifyRingExpr ctx atoms args[2]! unfoldFuel
        let b ← reifyRingExpr ctx atoms args[3]! unfoldFuel
        return mkURingAdd a b
    else if c == ``USetoidSemiring.mul && args.size == 4 then
      if ← isDefEq args[1]! ctx.rSemi then
        let a ← reifyRingExpr ctx atoms args[2]! unfoldFuel
        let b ← reifyRingExpr ctx atoms args[3]! unfoldFuel
        return mkURingMul a b
    else if c == ``USetoidRing.sub && args.size == 4 then
      if ← isDefEq args[1]! ctx.rRing then
        let a ← reifyRingExpr ctx atoms args[2]! unfoldFuel
        let b ← reifyRingExpr ctx atoms args[3]! unfoldFuel
        return mkURingSub a b
    else if c == ``USetoidRing.neg && args.size == 3 then
      if ← isDefEq args[1]! ctx.rRing then
        let a ← reifyRingExpr ctx atoms args[2]! unfoldFuel
        return mkURingNeg a
    else if c == ``unatCast && args.size == 3 then
      if ← isDefEq args[1]! ctx.rSemi then
        if let some k ← extractNatLitMeta args[2]! then
          return mkURingNatCast k
  -- Transparently reduce carrier projections (e.g. `(uMat3Mul R A B).a00`, `(uOctMul R x y).lo.q0`)
  -- and non-recursive ring definitions (`uMat3Det`, `uQuatNormSq`, `uOctNormSq`) when they expand
  -- into ring operations, while keeping opaque atoms (`x.lo.q0`, `f.toFun ...`) unexpanded.
  if unfoldFuel > 0 && !isPureFVarProjChain e0 then
    let isOpaqueMap := match fn with | .const ``SetoidMap.toFun _ => true | _ => false
    if !isOpaqueMap then
      let isProjFn ← match fn with
        | .const c _ => pure ((← getEnv).isProjectionFn c)
        | _ => pure false
      if e0.isProj || isProjFn then
        if let some reduced ← reduceCarrierProj 12 e0 then
          if reduced != e0 then
            return ← reifyRingExpr ctx atoms reduced (unfoldFuel - 1)
      else if let .const _ _ := fn then
        if let some unfolded ← unfoldDefinition? e0 then
          if ← isRingOpHead ctx unfolded then
            return ← reifyRingExpr ctx atoms unfolded (unfoldFuel - 1)
  let idx ← internAtom atoms e0
  return mkURingVar idx

/-- Locate a `USetoidCommRing S` instance in the local context, including automatic projections
    from `USetoidLocalRing`, `UHeytingField`, `USetoidOrderedField`, and `UCauchyCompleteField`. -/
private def findRingInContext (u : Level) (S : Expr) : MetaM (Option Expr) := do
  let targetTy := mkApp (.const ``USetoidCommRing [u]) S
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if ← isDefEq ldecl.type targetTy then
        return some ldecl.toExpr
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      let ty ← whnf ldecl.type
      let fn := ty.getAppFn.consumeMData
      let args := ty.getAppArgs
      if let .const c lvls := fn then
        if args.size == 1 then
          if ← isDefEq args[0]! S then
            match c, lvls with
            | ``USetoidLocalRing, [u', v'] =>
              return some (mkAppN (.const ``USetoidLocalRing.toUSetoidCommRing [u', v']) #[args[0]!, ldecl.toExpr])
            | ``UHeytingField, [u', v'] =>
              return some (mkAppN (.const ``UHeytingField.toUSetoidCommRing [u', v']) #[args[0]!, ldecl.toExpr])
            | ``USetoidOrderedField, [u', v'] =>
              let hf := mkAppN (.const ``USetoidOrderedField.toUHeytingField [u', v']) #[args[0]!, ldecl.toExpr]
              return some (mkAppN (.const ``UHeytingField.toUSetoidCommRing [u', v']) #[args[0]!, hf])
            | ``UCauchyCompleteField, [u', v'] =>
              let of := mkAppN (.const ``UCauchyCompleteField.toUSetoidOrderedField [u', v']) #[args[0]!, ldecl.toExpr]
              let hf := mkAppN (.const ``USetoidOrderedField.toUHeytingField [u', v']) #[args[0]!, of]
              return some (mkAppN (.const ``UHeytingField.toUSetoidCommRing [u', v']) #[args[0]!, hf])
            | _, _ => pure ()
  return none

private def mkCarrierList (u : Level) (carrierTy : Expr) (atoms : Array Expr) : Expr :=
  atoms.foldr (init := mkApp (.const ``List.nil [u]) carrierTy) fun a acc =>
    mkAppN (.const ``List.cons [u]) #[carrierTy, a, acc]

/-- Synthesize a strictly zero-axiom kernel proof of `S.equiv lhs rhs` using `@uCommRingNorm_decide ... rfl`. -/
private def proveRingEquiv (u : Level) (S R lhs rhs : Expr) : MetaM Expr := do
  let ctx := mkReifyCtx u S R
  let atomsRef ← IO.mkRef (#[] : Array Expr)
  let e1 ← reifyRingExpr ctx atomsRef lhs
  let e2 ← reifyRingExpr ctx atomsRef rhs
  let atoms ← atomsRef.get
  let carrierTy := mkApp (.const ``SetoidCarrier.Carrier [u]) S
  let zeroExpr := mkAppN (.const ``USetoidCommMonoid.zero [u]) #[S, ctx.rMon]
  let atomList := mkCarrierList u carrierTy atoms
  let rho := mkAppN (.const ``uEnvLookup [u]) #[carrierTy, zeroExpr, atomList]
  let norm1 := mkApp (.const ``uNormRing []) e1
  let norm2 := mkApp (.const ``uNormRing []) e2
  unless ← isDefEq norm1 norm2 do
    throwError "u_ring_auto: normalized polynomials do not match:\n  LHS normal form: {← whnf norm1}\n  RHS normal form: {← whnf norm2}"
  let polyListTy :=
    mkApp (.const ``List [Level.zero])
      (mkAppN (.const ``Prod [Level.zero, Level.zero])
        #[.const ``Bool [],
          mkAppN (.const ``Prod [Level.zero, Level.zero])
            #[.const ``Nat [], mkApp (.const ``List [Level.zero]) (.const ``Nat [])]])
  let reflPf := mkAppN (.const ``Eq.refl [Level.succ Level.zero]) #[polyListTy, norm1]
  let proof := mkAppN (.const ``uCommRingNorm_decide [u]) #[S, R, rho, e1, e2, reflPf]
  let goalTy := mkAppN (.const ``SetoidCarrier.equiv [u]) #[S, lhs, rhs]
  unless ← isDefEq (← inferType proof) goalTy do
    throwError "u_ring_auto: reified evaluation failed definitional equality with goal"
  return proof

/-- Recursively synthesize a proof of `target`, supporting `And` conjunctions, outer
    `SetoidMap.toFun` congruences (`f.congr`), and `S.equiv lhs rhs` ring equations. -/
private partial def proveCompoundRingGoal (optR : Option Expr) (target : Expr) : MetaM Expr := do
  let tgt := (← instantiateMVars target).consumeMData
  let fn := tgt.getAppFn.consumeMData
  let args := tgt.getAppArgs
  if fn.isConstOf ``And && args.size == 2 then
    let p1 ← proveCompoundRingGoal optR args[0]!
    let p2 ← proveCompoundRingGoal optR args[1]!
    return mkAppN (.const ``And.intro []) #[args[0]!, args[1]!, p1, p2]
  unless fn.isConstOf ``SetoidCarrier.equiv && args.size == 3 do
    throwError "u_ring_auto: expected `S.equiv lhs rhs` (or conjunction thereof), got:\n  {tgt}"
  let u := match fn with | .const _ (u :: _) => u | _ => Level.zero
  let S := args[0]!
  let lhs := (← instantiateMVars args[1]!).consumeMData
  let rhs := (← instantiateMVars args[2]!).consumeMData
  -- Peel matching outer `SetoidMap.toFun` applications via `f.congr`
  let lfn := lhs.getAppFn.consumeMData
  let rfn := rhs.getAppFn.consumeMData
  let largs := lhs.getAppArgs
  let rargs := rhs.getAppArgs
  if lfn.isConstOf ``SetoidMap.toFun && rfn.isConstOf ``SetoidMap.toFun &&
     largs.size == 4 && rargs.size == 4 then
    if (← isDefEq largs[0]! rargs[0]!) && (← isDefEq largs[2]! rargs[2]!) then
      let (uA, uB) := match lfn with | .const _ [u1, u2] => (u1, u2) | _ => (Level.zero, u)
      let innerGoal := mkAppN (.const ``SetoidCarrier.equiv [uA]) #[largs[0]!, largs[3]!, rargs[3]!]
      let innerPf ← proveCompoundRingGoal optR innerGoal
      return mkAppN (.const ``SetoidMap.congr [uA, uB])
        #[largs[0]!, largs[1]!, largs[2]!, largs[3]!, rargs[3]!, innerPf]
  let R ← match optR with
    | some r => pure r
    | none =>
      match ← findRingInContext u S with
      | some r => pure r
      | none =>
        -- Compound/product Setoid (e.g. `UQuatSetoid`, `UOctSetoid`, `UComplexSetoid`, `SetoidProd`):
        -- whnf-expand `S.equiv lhs rhs` into its component conjunction and recurse.
        let tgtWhnf ← whnf tgt
        if tgtWhnf != tgt then
          return ← proveCompoundRingGoal optR tgtWhnf
        throwError "u_ring_auto: could not locate a `USetoidCommRing` instance for {S} in the local context"
  proveRingEquiv u S R lhs rhs

private def runURingAuto (optRStx : Option Term) : TacticM Unit := do
  let mut mvarId ← getMainGoal
  let mut target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  while target.isLet do
    let (_, nextId) ← mvarId.intro1
    mvarId := nextId
    target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  replaceMainGoal [mvarId]
  withMainContext do
    let optR ← match optRStx with
      | some stxR => pure (some (← elabTerm stxR none))
      | none => pure none
    let target ← instantiateMVars (← getMainTarget)
    let proof ← proveCompoundRingGoal optR target
    closeMainGoal `u_ring_auto proof

/-! ## Deep Zero-Axiom Subterm Rewriting (`u_ring_rw`) -/

private def mkSetoidRefl (u : Level) (S x : Expr) : Expr :=
  mkAppN (.const ``SetoidCarrier.refl [u]) #[S, x]

private def mkSetoidSymm (u : Level) (S x y h : Expr) : Expr :=
  mkAppN (.const ``SetoidCarrier.symm [u]) #[S, x, y, h]

private def mkSetoidTrans (u : Level) (S x y z h1 h2 : Expr) : Expr :=
  mkAppN (.const ``SetoidCarrier.trans [u]) #[S, x, y, z, h1, h2]

/-- Recursively rewrite occurrences of `lhs` into `rhs` inside a Setoid carrier expression `t`,
    synthesizing `(t', pf : B.equiv t t')` strictly via zero-axiom congruence combinators. -/
private partial def rewriteCarrierSubterm
    (uS : Level) (S lhs rhs hEq : Expr) (uB : Level) (B t : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let t0 := (← instantiateMVars t).consumeMData
  if ← isDefEq B S then
    if t0 == lhs || (← isDefEq t0 lhs) then
      return some (rhs, hEq)
  let fn := t0.getAppFn.consumeMData
  let args := t0.getAppArgs
  if let .const c lvls := fn then
    if c == ``SetoidMap.toFun && args.size == 4 then
      let (uA, uB') := match lvls with | [u1, u2] => (u1, u2) | _ => (Level.zero, uB)
      if let some (x', hx) ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[3]! then
        let newT := mkAppN fn #[args[0]!, args[1]!, args[2]!, x']
        let pf := mkAppN (.const ``SetoidMap.congr [uA, uB'])
          #[args[0]!, args[1]!, args[2]!, args[3]!, x', hx]
        return some (newT, pf)
    else if c == ``USetoidCommMonoid.add && args.size == 4 then
      let ra ← rewriteCarrierSubterm uS S lhs rhs hEq uB args[0]! args[2]!
      let rb ← rewriteCarrierSubterm uS S lhs rhs hEq uB args[0]! args[3]!
      if ra.isSome || rb.isSome then
        let (a', ha) := ra.getD (args[2]!, mkSetoidRefl uB args[0]! args[2]!)
        let (b', hb) := rb.getD (args[3]!, mkSetoidRefl uB args[0]! args[3]!)
        let newT := mkAppN fn #[args[0]!, args[1]!, a', b']
        let pf := mkAppN (.const ``USetoidCommMonoid.add_congr [uB])
          #[args[0]!, args[1]!, args[2]!, a', args[3]!, b', ha, hb]
        return some (newT, pf)
    else if c == ``USetoidSemiring.mul && args.size == 4 then
      let ra ← rewriteCarrierSubterm uS S lhs rhs hEq uB args[0]! args[2]!
      let rb ← rewriteCarrierSubterm uS S lhs rhs hEq uB args[0]! args[3]!
      if ra.isSome || rb.isSome then
        let (a', ha) := ra.getD (args[2]!, mkSetoidRefl uB args[0]! args[2]!)
        let (b', hb) := rb.getD (args[3]!, mkSetoidRefl uB args[0]! args[3]!)
        let newT := mkAppN fn #[args[0]!, args[1]!, a', b']
        let pf := mkAppN (.const ``USetoidSemiring.mul_congr [uB])
          #[args[0]!, args[1]!, args[2]!, a', args[3]!, b', ha, hb]
        return some (newT, pf)
    else if c == ``USetoidRing.sub && args.size == 4 then
      let ra ← rewriteCarrierSubterm uS S lhs rhs hEq uB args[0]! args[2]!
      let rb ← rewriteCarrierSubterm uS S lhs rhs hEq uB args[0]! args[3]!
      if ra.isSome || rb.isSome then
        let (a', ha) := ra.getD (args[2]!, mkSetoidRefl uB args[0]! args[2]!)
        let (b', hb) := rb.getD (args[3]!, mkSetoidRefl uB args[0]! args[3]!)
        let newT := mkAppN fn #[args[0]!, args[1]!, a', b']
        let pf := mkAppN (.const ``uRing_sub_congr [uB])
          #[args[0]!, args[1]!, args[2]!, a', args[3]!, b', ha, hb]
        return some (newT, pf)
    else if c == ``USetoidRing.neg && args.size == 3 then
      if let some (a', ha) ← rewriteCarrierSubterm uS S lhs rhs hEq uB args[0]! args[2]! then
        let newT := mkAppN fn #[args[0]!, args[1]!, a']
        let pf := mkAppN (.const ``USetoidRing.neg_congr [uB])
          #[args[0]!, args[1]!, args[2]!, a', ha]
        return some (newT, pf)
  return none

private structure GoalRewriteResult where
  newGoal : Expr
  bwd     : Expr → Expr  -- transforms a proof of `newGoal` into a proof of `oldGoal`
  fwd     : Expr → Expr  -- transforms a proof of `oldGoal` into a proof of `newGoal`

/-- Try applying a user-supplied Setoid congruence lemma `hCongr` (supporting both `Prop` and `Type v`
    predicates/relations via `S.equiv x y → P x → P y` or `S.equiv x y → (P x ↔ P y)`) to rewrite
    carrier subterms inside an arbitrary goal atom `g`. -/
private def tryUserCongrRewrite
    (uS : Level) (S lhs rhs hEq hCongr g : Expr) :
    MetaM (Option GoalRewriteResult) := do
  let fn := g.getAppFn.consumeMData
  let args := g.getAppArgs
  if args.isEmpty then return none
  let mut newArgs := args
  let mut eqProofs : Array (Expr × Expr × Expr) := #[]
  for h : i in [:args.size] do
    let arg := args[i]
    let argTy ← instantiateMVars (← inferType arg)
    let carrierTy := mkApp (.const ``SetoidCarrier.Carrier [uS]) S
    if ← isDefEq argTy carrierTy then
      if let some (arg', hArg) ← rewriteCarrierSubterm uS S lhs rhs hEq uS S arg then
        newArgs := newArgs.set! i arg'
        eqProofs := eqProofs.push (arg, arg', hArg)
  if eqProofs.isEmpty then return none
  let newGoal := mkAppN fn newArgs
  let buildDir (srcGoal dstGoal : Expr) (flip : Bool) : MetaM (Option (Expr → Expr)) := do
    let congrTy ← inferType hCongr
    let (mvars, _, concl) ← forallMetaTelescopeReducing congrTy
    let mut eqIdx := 0
    let mut pfArgMVar : Option Expr := none
    for mv in mvars do
      let mvTy ← instantiateMVars (← inferType mv)
      let mvFn := mvTy.getAppFn.consumeMData
      let mvArgs := mvTy.getAppArgs
      if mvFn.isConstOf ``SetoidCarrier.equiv && mvArgs.size == 3 && eqIdx < eqProofs.size then
        let (aOld, aNew, hA) := eqProofs[eqIdx]!
        let pfUse := if flip then mkSetoidSymm uS S aOld aNew hA else hA
        if ← isDefEq mv pfUse then
          eqIdx := eqIdx + 1
      else if pfArgMVar.isNone then
        if ← isDefEq mvTy srcGoal then
          pfArgMVar := some mv
    let concl' ← instantiateMVars concl
    if let some mvPf := pfArgMVar then
      if ← isDefEq concl' dstGoal then
        let appBase ← instantiateMVars (mkAppN hCongr mvars)
        let mvId := mvPf.mvarId!
        return some (fun pfIn =>
          let rec substMV (e : Expr) : Expr :=
            match e with
            | .mvar id => if id == mvId then pfIn else e
            | .app f a => .app (substMV f) (substMV a)
            | .lam n d b bi => .lam n (substMV d) (substMV b) bi
            | .forallE n d b bi => .forallE n (substMV d) (substMV b) bi
            | .letE n t v b nd => .letE n (substMV t) (substMV v) (substMV b) nd
            | .mdata md inner => .mdata md (substMV inner)
            | .proj s i inner => .proj s i (substMV inner)
            | _ => e
          substMV appBase)
    let cFn := concl'.getAppFn.consumeMData
    let cArgs := concl'.getAppArgs
    if cFn.isConstOf ``Iff && cArgs.size == 2 then
      let appBase ← instantiateMVars (mkAppN hCongr mvars)
      if (← isDefEq cArgs[0]! srcGoal) && (← isDefEq cArgs[1]! dstGoal) then
        return some (fun pfIn => mkAppN (.const ``Iff.mp []) #[srcGoal, dstGoal, appBase, pfIn])
      if (← isDefEq cArgs[0]! dstGoal) && (← isDefEq cArgs[1]! srcGoal) then
        return some (fun pfIn => mkAppN (.const ``Iff.mpr []) #[dstGoal, srcGoal, appBase, pfIn])
    return none
  let some bwd ← buildDir newGoal g true | return none
  let fwd := match ← buildDir g newGoal false with
    | some f => f
    | none => fun pfOld => pfOld
  return some { newGoal, bwd, fwd }

/-- Rewrite occurrences of `lhs` into `rhs` inside compound goals (both `Prop` and `Type v`),
    returning zero-axiom bidirectional proof transformers `(bwd, fwd)`. -/
private partial def rewriteCompoundGoal
    (uS : Level) (S lhs rhs hEq : Expr) (optCongr : Option Expr) (goal : Expr) :
    MetaM (Option GoalRewriteResult) := do
  let g := (← instantiateMVars goal).consumeMData
  -- Handle non-dependent implication `A → B` (including `Not A := A → False`)
  if let .forallE n dom body bi := g then
    if !body.hasLooseBVars then
      let rDom ← rewriteCompoundGoal uS S lhs rhs hEq optCongr dom
      let rBody ← rewriteCompoundGoal uS S lhs rhs hEq optCongr body
      if rDom.isSome || rBody.isSome then
        let newDom := match rDom with | some r => r.newGoal | none => dom
        let newBody := match rBody with | some r => r.newGoal | none => body
        let newGoal := Expr.forallE n newDom newBody bi
        let bwd : Expr → Expr := fun pfNew =>
          Expr.lam n dom
            (let arg := match rDom with | some r => r.fwd (.bvar 0) | none => .bvar 0
             let res := Expr.app pfNew arg
             match rBody with | some r => r.bwd res | none => res)
            bi
        let fwd : Expr → Expr := fun pfOld =>
          Expr.lam n newDom
            (let arg := match rDom with | some r => r.bwd (.bvar 0) | none => .bvar 0
             let res := Expr.app pfOld arg
             match rBody with | some r => r.fwd res | none => res)
            bi
        return some { newGoal, bwd, fwd }
    return none
  let fn := g.getAppFn.consumeMData
  let args := g.getAppArgs
  let .const c lvls := fn | do
    if let some hCongr := optCongr then
      return ← tryUserCongrRewrite uS S lhs rhs hEq hCongr g
    return none
  if c == ``Not && args.size == 1 then
    if let some r ← rewriteCompoundGoal uS S lhs rhs hEq optCongr args[0]! then
      let newGoal := mkApp (.const ``Not []) r.newGoal
      let bwd : Expr → Expr := fun pfNew =>
        Expr.lam `h args[0]! (Expr.app pfNew (r.fwd (.bvar 0))) .default
      let fwd : Expr → Expr := fun pfOld =>
        Expr.lam `h r.newGoal (Expr.app pfOld (r.bwd (.bvar 0))) .default
      return some { newGoal, bwd, fwd }
  else if c == ``And && args.size == 2 then
    let r1 ← rewriteCompoundGoal uS S lhs rhs hEq optCongr args[0]!
    let r2 ← rewriteCompoundGoal uS S lhs rhs hEq optCongr args[1]!
    if r1.isSome || r2.isSome then
      let g1 := match r1 with | some r => r.newGoal | none => args[0]!
      let g2 := match r2 with | some r => r.newGoal | none => args[1]!
      let newGoal := mkAppN (.const ``And []) #[g1, g2]
      let bwd : Expr → Expr := fun pfNew =>
        let p1 := mkAppN (.const ``And.left []) #[g1, g2, pfNew]
        let p2 := mkAppN (.const ``And.right []) #[g1, g2, pfNew]
        mkAppN (.const ``And.intro [])
          #[args[0]!, args[1]!,
            match r1 with | some r => r.bwd p1 | none => p1,
            match r2 with | some r => r.bwd p2 | none => p2]
      let fwd : Expr → Expr := fun pfOld =>
        let p1 := mkAppN (.const ``And.left []) #[args[0]!, args[1]!, pfOld]
        let p2 := mkAppN (.const ``And.right []) #[args[0]!, args[1]!, pfOld]
        mkAppN (.const ``And.intro [])
          #[g1, g2,
            match r1 with | some r => r.fwd p1 | none => p1,
            match r2 with | some r => r.fwd p2 | none => p2]
      return some { newGoal, bwd, fwd }
  else if c == ``Or && args.size == 2 then
    let r1 ← rewriteCompoundGoal uS S lhs rhs hEq optCongr args[0]!
    let r2 ← rewriteCompoundGoal uS S lhs rhs hEq optCongr args[1]!
    if r1.isSome || r2.isSome then
      let g1 := match r1 with | some r => r.newGoal | none => args[0]!
      let g2 := match r2 with | some r => r.newGoal | none => args[1]!
      let newGoal := mkAppN (.const ``Or []) #[g1, g2]
      let bwd : Expr → Expr := fun pfNew =>
        let f1 := Expr.lam `h1 g1
          (mkAppN (.const ``Or.inl []) #[args[0]!, args[1]!,
            match r1 with | some r => r.bwd (.bvar 0) | none => .bvar 0]) .default
        let f2 := Expr.lam `h2 g2
          (mkAppN (.const ``Or.inr []) #[args[0]!, args[1]!,
            match r2 with | some r => r.bwd (.bvar 0) | none => .bvar 0]) .default
        mkAppN (.const ``Or.elim []) #[g1, g2, g, pfNew, f1, f2]
      let fwd : Expr → Expr := fun pfOld =>
        let f1 := Expr.lam `h1 args[0]!
          (mkAppN (.const ``Or.inl []) #[g1, g2,
            match r1 with | some r => r.fwd (.bvar 0) | none => .bvar 0]) .default
        let f2 := Expr.lam `h2 args[1]!
          (mkAppN (.const ``Or.inr []) #[g1, g2,
            match r2 with | some r => r.fwd (.bvar 0) | none => .bvar 0]) .default
        mkAppN (.const ``Or.elim []) #[args[0]!, args[1]!, newGoal, pfOld, f1, f2]
      return some { newGoal, bwd, fwd }
  else if c == ``Iff && args.size == 2 then
    let r1 ← rewriteCompoundGoal uS S lhs rhs hEq optCongr args[0]!
    let r2 ← rewriteCompoundGoal uS S lhs rhs hEq optCongr args[1]!
    if r1.isSome || r2.isSome then
      let g1 := match r1 with | some r => r.newGoal | none => args[0]!
      let g2 := match r2 with | some r => r.newGoal | none => args[1]!
      let newGoal := mkAppN (.const ``Iff []) #[g1, g2]
      let bwd : Expr → Expr := fun pfNew =>
        let mp := Expr.lam `h1 args[0]!
          (let a1 := match r1 with | some r => r.fwd (.bvar 0) | none => .bvar 0
           let b2 := Expr.app (mkAppN (.const ``Iff.mp []) #[g1, g2, pfNew]) a1
           match r2 with | some r => r.bwd b2 | none => b2) .default
        let mpr := Expr.lam `h2 args[1]!
          (let a2 := match r2 with | some r => r.fwd (.bvar 0) | none => .bvar 0
           let b1 := Expr.app (mkAppN (.const ``Iff.mpr []) #[g1, g2, pfNew]) a2
           match r1 with | some r => r.bwd b1 | none => b1) .default
        mkAppN (.const ``Iff.intro []) #[args[0]!, args[1]!, mp, mpr]
      let fwd : Expr → Expr := fun pfOld =>
        let mp := Expr.lam `h1 g1
          (let a1 := match r1 with | some r => r.bwd (.bvar 0) | none => .bvar 0
           let b2 := Expr.app (mkAppN (.const ``Iff.mp []) #[args[0]!, args[1]!, pfOld]) a1
           match r2 with | some r => r.fwd b2 | none => b2) .default
        let mpr := Expr.lam `h2 g2
          (let a2 := match r2 with | some r => r.bwd (.bvar 0) | none => .bvar 0
           let b1 := Expr.app (mkAppN (.const ``Iff.mpr []) #[args[0]!, args[1]!, pfOld]) a2
           match r1 with | some r => r.fwd b1 | none => b1) .default
        mkAppN (.const ``Iff.intro []) #[g1, g2, mp, mpr]
      return some { newGoal, bwd, fwd }
  else if c == ``ExtPred.holds && args.size == 3 then
    let uA := match lvls with | [u1] => u1 | _ => uS
    if let some (x', hx) ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[2]! then
      let newGoal := mkAppN fn #[args[0]!, args[1]!, x']
      let respFwd := mkAppN (.const ``ExtPred.resp [uA]) #[args[0]!, args[1]!, args[2]!, x', hx]
      let bwd : Expr → Expr := fun pfNew =>
        mkAppN (.const ``Iff.mpr []) #[g, newGoal, respFwd, pfNew]
      let fwd : Expr → Expr := fun pfOld =>
        mkAppN (.const ``Iff.mp []) #[g, newGoal, respFwd, pfOld]
      return some { newGoal, bwd, fwd }
  else if c == ``USetoidOrderedField.lt && args.size == 4 then
    let (uA, vA) := match lvls with | [u1, v1] => (u1, v1) | _ => (uS, Level.zero)
    let ra ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[2]!
    let rb ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[3]!
    if ra.isSome || rb.isSome then
      let (a', ha) := ra.getD (args[2]!, mkSetoidRefl uA args[0]! args[2]!)
      let (b', hb) := rb.getD (args[3]!, mkSetoidRefl uA args[0]! args[3]!)
      let newGoal := mkAppN fn #[args[0]!, args[1]!, a', b']
      let bwd : Expr → Expr := fun pfNew =>
        mkAppN (.const ``USetoidOrderedField.lt_congr [uA, vA])
          #[args[0]!, args[1]!, a', args[2]!, b', args[3]!,
            mkSetoidSymm uA args[0]! args[2]! a' ha,
            mkSetoidSymm uA args[0]! args[3]! b' hb, pfNew]
      let fwd : Expr → Expr := fun pfOld =>
        mkAppN (.const ``USetoidOrderedField.lt_congr [uA, vA])
          #[args[0]!, args[1]!, args[2]!, a', args[3]!, b', ha, hb, pfOld]
      return some { newGoal, bwd, fwd }
  else if c == ``USetoidOrderedField.le && args.size == 4 then
    let (uA, vA) := match lvls with | [u1, v1] => (u1, v1) | _ => (uS, Level.zero)
    let ra ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[2]!
    let rb ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[3]!
    if ra.isSome || rb.isSome then
      let (a', ha) := ra.getD (args[2]!, mkSetoidRefl uA args[0]! args[2]!)
      let (b', hb) := rb.getD (args[3]!, mkSetoidRefl uA args[0]! args[3]!)
      let newGoal := mkAppN fn #[args[0]!, args[1]!, a', b']
      let bwd : Expr → Expr := fun pfNew =>
        mkAppN (.const ``uOrderedField_le_congr [uA, vA])
          #[args[0]!, args[1]!, a', args[2]!, b', args[3]!,
            mkSetoidSymm uA args[0]! args[2]! a' ha,
            mkSetoidSymm uA args[0]! args[3]! b' hb, pfNew]
      let fwd : Expr → Expr := fun pfOld =>
        mkAppN (.const ``uOrderedField_le_congr [uA, vA])
          #[args[0]!, args[1]!, args[2]!, a', args[3]!, b', ha, hb, pfOld]
      return some { newGoal, bwd, fwd }
  else if c == ``UHeytingField.apartZero && args.size == 3 then
    let (uA, vA) := match lvls with | [u1, v1] => (u1, v1) | _ => (uS, Level.zero)
    if let some (x', hx) ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[2]! then
      let newGoal := mkAppN fn #[args[0]!, args[1]!, x']
      let bwd : Expr → Expr := fun pfNew =>
        mkAppN (.const ``UHeytingField.apart_congr [uA, vA])
          #[args[0]!, args[1]!, x', args[2]!, mkSetoidSymm uA args[0]! args[2]! x' hx, pfNew]
      let fwd : Expr → Expr := fun pfOld =>
        mkAppN (.const ``UHeytingField.apart_congr [uA, vA])
          #[args[0]!, args[1]!, args[2]!, x', hx, pfOld]
      return some { newGoal, bwd, fwd }
  else if c == ``USetoidLocalRing.IsUnitW && args.size == 3 then
    let (uA, vA) := match lvls with | [u1, v1] => (u1, v1) | _ => (uS, Level.zero)
    if let some (x', hx) ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[2]! then
      let newGoal := mkAppN fn #[args[0]!, args[1]!, x']
      let bwd : Expr → Expr := fun pfNew =>
        mkAppN (.const ``USetoidLocalRing.unit_congr [uA, vA])
          #[args[0]!, args[1]!, x', args[2]!, mkSetoidSymm uA args[0]! args[2]! x' hx, pfNew]
      let fwd : Expr → Expr := fun pfOld =>
        mkAppN (.const ``USetoidLocalRing.unit_congr [uA, vA])
          #[args[0]!, args[1]!, args[2]!, x', hx, pfOld]
      return some { newGoal, bwd, fwd }
  else if c == ``SetoidCarrier.equiv && args.size == 3 then
    let uA := match lvls with | [u1] => u1 | _ => uS
    let ra ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[1]!
    let rb ← rewriteCarrierSubterm uS S lhs rhs hEq uA args[0]! args[2]!
    if ra.isSome || rb.isSome then
      let (a', ha) := ra.getD (args[1]!, mkSetoidRefl uA args[0]! args[1]!)
      let (b', hb) := rb.getD (args[2]!, mkSetoidRefl uA args[0]! args[2]!)
      let newGoal := mkAppN fn #[args[0]!, a', b']
      let bwd : Expr → Expr := fun pfNew =>
        mkSetoidTrans uA args[0]! args[1]! a' args[2]! ha
          (mkSetoidTrans uA args[0]! a' b' args[2]! pfNew
            (mkSetoidSymm uA args[0]! args[2]! b' hb))
      let fwd : Expr → Expr := fun pfOld =>
        mkSetoidTrans uA args[0]! a' args[1]! b'
          (mkSetoidSymm uA args[0]! args[1]! a' ha)
          (mkSetoidTrans uA args[0]! args[1]! args[2]! b' pfOld hb)
      return some { newGoal, bwd, fwd }
  -- Fallback: user-supplied congruence lemma `with hCongr` (handles both `.const` and `.fvar` predicates/relations)
  if let some hCongr := optCongr then
    if let some res ← tryUserCongrRewrite uS S lhs rhs hEq hCongr g then
      return some res
  return none

private def extractSetoidCarrier? (ty : Expr) : MetaM (Option (Level × Expr)) := do
  let ty0 := (← instantiateMVars ty).consumeMData
  let fn := ty0.getAppFn.consumeMData
  let args := ty0.getAppArgs
  if fn.isConstOf ``SetoidCarrier.Carrier && args.size == 1 then
    let u := match fn with | .const _ (u :: _) => u | _ => Level.zero
    return some (u, args[0]!)
  if let .proj ``SetoidCarrier 0 S := ty0 then
    let sTy ← whnf (← inferType S)
    let u := match sTy.getAppFn.consumeMData with | .const _ (u :: _) => u | _ => Level.zero
    return some (u, S)
  let tyW ← whnf ty0
  if let .proj ``SetoidCarrier 0 S := tyW.consumeMData then
    let sTy ← whnf (← inferType S)
    let u := match sTy.getAppFn.consumeMData with | .const _ (u :: _) => u | _ => Level.zero
    return some (u, S)
  return none

private def runURingRw (optRStx : Option Term) (optCongrStx : Option Term)
    (lhsStx rhsStx : Term) : TacticM Unit := do
  withMainContext do
    let lhs ← elabTerm lhsStx none
    let lhsTy ← instantiateMVars (← inferType lhs)
    let rhs ← elabTerm rhsStx (some lhsTy)
    let some (uS, S) ← extractSetoidCarrier? lhsTy
      | throwError "u_ring_rw: expected rewritten term to have type `S.Carrier`, got:\n  {lhsTy}"
    let R ← match optRStx with
      | some stxR => elabTerm stxR (some (mkApp (.const ``USetoidCommRing [uS]) S))
      | none =>
        match ← findRingInContext uS S with
        | some r => pure r
        | none => throwError "u_ring_rw: could not locate a `USetoidCommRing` instance for {S} in the local context"
    let optCongr ← match optCongrStx with
      | some stxC => pure (some (← elabTerm stxC none))
      | none => pure none
    let hEq ← proveRingEquiv uS S R lhs rhs
    let mvarId ← getMainGoal
    let target ← instantiateMVars (← getMainTarget)
    match ← rewriteCompoundGoal uS S lhs rhs hEq optCongr target with
    | none =>
      throwError "u_ring_rw: did not find a congruence-rewritable occurrence of:\n  {lhs}\nin goal:\n  {target}"
    | some res =>
      let newMVar ← mkFreshExprSyntheticOpaqueMVar res.newGoal (← mvarId.getTag)
      let pf := res.bwd newMVar
      mvarId.assign pf
      replaceMainGoal [newMVar.mvarId!]

/-- Automatic `MetaM` goal-reifying zero-axiom commutative-ring tactic (`u_ring_auto` / `u_ring_auto R`).
    Closes `S.equiv lhs rhs`, compound product Setoids (`UQuatSetoid`, `UOctSetoid`, `UComplexSetoid`),
    outer `SetoidMap.toFun` congruences, and `And` conjunctions thereof with strictly zero kernel axioms
    via `@uCommRingNorm_decide ... rfl`. -/
syntax (name := uRingAutoTac) "u_ring_auto" (ppSpace term:max)? : tactic

@[tactic uRingAutoTac]
def evalURingAuto : Tactic := fun stx =>
  match stx with
  | `(tactic| u_ring_auto $[$r:term]?) => runURingAuto r
  | _ => throwUnsupportedSyntax

/-- Deep zero-axiom Setoid subterm rewriter (`u_ring_rw [lhs => rhs]` / `using R` / `with hCongr`).
    Proves `S.equiv lhs rhs` automatically via `@uCommRingNorm_decide ... rfl` and rewrites every
    occurrence of `lhs` inside compound `Prop` (`ExtPred.holds`, `F.le`, `S.equiv`, `∧`, `∨`, `¬`,
    `→`, `↔`), `Type v` (`F.lt`, `K.apartZero`, `L.IsUnitW`), and user-supplied `with hCongr`
    predicates/relations through nested `SetoidMap.toFun` and ring operations — emitting strictly
    zero kernel axioms. -/
syntax (name := uRingRwTac) "u_ring_rw" " [" term " => " term "]" (" using " term)? (" with " term)? : tactic

@[tactic uRingRwTac]
def evalURingRw : Tactic := fun stx =>
  match stx with
  | `(tactic| u_ring_rw [ $lhs:term => $rhs:term ] $[using $r:term]? $[with $c:term]?) =>
    runURingRw r c lhs rhs
  | _ => throwUnsupportedSyntax

end FieldLean.Automation
