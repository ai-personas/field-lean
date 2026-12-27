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
     bindings and concrete `unatCast` numerals while interning opaque subexpressions as atoms.
   - Emits the pure `Init`-only kernel proof term `@uCommRingNorm_decide S R ρ e1 e2 rfl`.
2. **`u_ring_rw [lhs => rhs]` (`u_ring_rw R [lhs => rhs]`)**:
   - Automatically certifies `h : S.equiv lhs rhs` via `@uCommRingNorm_decide ... rfl` (0 axioms)
     and performs **deep zero-axiom Setoid subterm rewriting** inside compound goals:
     - `Prop`-valued predicates: `ExtPred.holds`, `USetoidOrderedField.le`, `S.equiv`,
       and compound logical formulas (`And`, `Or`, `Not`, non-dependent `→`, `Iff`);
     - `Type v`-valued constructive witnesses: `USetoidOrderedField.lt`,
       `UHeytingField.apartZero`, and `USetoidLocalRing.IsUnitW`;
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

private partial def reifyRingExpr (ctx : ReifyCtx) (atoms : IO.Ref (Array Expr)) (e : Expr) :
    MetaM Expr := do
  let e0 := (← instantiateMVars e).consumeMData
  if let .fvar fvarId := e0 then
    if let some ldecl := (← getLCtx).find? fvarId then
      if let some val := ldecl.value? then
        return ← reifyRingExpr ctx atoms val
  if let .letE _ _ v b _ := e0 then
    return ← reifyRingExpr ctx atoms (b.instantiate1 v)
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
        let a ← reifyRingExpr ctx atoms args[2]!
        let b ← reifyRingExpr ctx atoms args[3]!
        return mkURingAdd a b
    else if c == ``USetoidSemiring.mul && args.size == 4 then
      if ← isDefEq args[1]! ctx.rSemi then
        let a ← reifyRingExpr ctx atoms args[2]!
        let b ← reifyRingExpr ctx atoms args[3]!
        return mkURingMul a b
    else if c == ``USetoidRing.sub && args.size == 4 then
      if ← isDefEq args[1]! ctx.rRing then
        let a ← reifyRingExpr ctx atoms args[2]!
        let b ← reifyRingExpr ctx atoms args[3]!
        return mkURingSub a b
    else if c == ``USetoidRing.neg && args.size == 3 then
      if ← isDefEq args[1]! ctx.rRing then
        let a ← reifyRingExpr ctx atoms args[2]!
        return mkURingNeg a
    else if c == ``unatCast && args.size == 3 then
      if ← isDefEq args[1]! ctx.rSemi then
        if let some k ← extractNatLitMeta args[2]! then
          return mkURingNatCast k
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
      | none => throwError "u_ring_auto: could not locate a `USetoidCommRing` instance for {S} in the local context"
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

/-- Rewrite occurrences of `lhs` into `rhs` inside compound goals (both `Prop` and `Type v`),
    returning zero-axiom bidirectional proof transformers `(bwd, fwd)`. -/
private partial def rewriteCompoundGoal
    (uS : Level) (S lhs rhs hEq : Expr) (goal : Expr) :
    MetaM (Option GoalRewriteResult) := do
  let g := (← instantiateMVars goal).consumeMData
  -- Handle non-dependent implication `A → B` (including `Not A := A → False`)
  if let .forallE n dom body bi := g then
    if !body.hasLooseBVars then
      let rDom ← rewriteCompoundGoal uS S lhs rhs hEq dom
      let rBody ← rewriteCompoundGoal uS S lhs rhs hEq body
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
  let .const c lvls := fn | return none
  if c == ``Not && args.size == 1 then
    if let some r ← rewriteCompoundGoal uS S lhs rhs hEq args[0]! then
      let newGoal := mkApp (.const ``Not []) r.newGoal
      let bwd : Expr → Expr := fun pfNew =>
        Expr.lam `h args[0]! (Expr.app pfNew (r.fwd (.bvar 0))) .default
      let fwd : Expr → Expr := fun pfOld =>
        Expr.lam `h r.newGoal (Expr.app pfOld (r.bwd (.bvar 0))) .default
      return some { newGoal, bwd, fwd }
  else if c == ``And && args.size == 2 then
    let r1 ← rewriteCompoundGoal uS S lhs rhs hEq args[0]!
    let r2 ← rewriteCompoundGoal uS S lhs rhs hEq args[1]!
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
    let r1 ← rewriteCompoundGoal uS S lhs rhs hEq args[0]!
    let r2 ← rewriteCompoundGoal uS S lhs rhs hEq args[1]!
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
    let r1 ← rewriteCompoundGoal uS S lhs rhs hEq args[0]!
    let r2 ← rewriteCompoundGoal uS S lhs rhs hEq args[1]!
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

private def runURingRw (optRStx : Option Term) (lhsStx rhsStx : Term) : TacticM Unit := do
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
    let hEq ← proveRingEquiv uS S R lhs rhs
    let mvarId ← getMainGoal
    let target ← instantiateMVars (← getMainTarget)
    match ← rewriteCompoundGoal uS S lhs rhs hEq target with
    | none =>
      throwError "u_ring_rw: did not find a congruence-rewritable occurrence of:\n  {lhs}\nin goal:\n  {target}"
    | some res =>
      let newMVar ← mkFreshExprSyntheticOpaqueMVar res.newGoal (← mvarId.getTag)
      let pf := res.bwd newMVar
      mvarId.assign pf
      replaceMainGoal [newMVar.mvarId!]

/-- Automatic `MetaM` goal-reifying zero-axiom commutative-ring tactic (`u_ring_auto` / `u_ring_auto R`).
    Closes `S.equiv lhs rhs`, outer `SetoidMap.toFun` congruences, and `And` conjunctions thereof
    with strictly zero kernel axioms via `@uCommRingNorm_decide ... rfl`. -/
syntax (name := uRingAutoTac) "u_ring_auto" (ppSpace term:max)? : tactic

@[tactic uRingAutoTac]
def evalURingAuto : Tactic := fun stx =>
  match stx with
  | `(tactic| u_ring_auto $[$r:term]?) => runURingAuto r
  | _ => throwUnsupportedSyntax

/-- Deep zero-axiom Setoid subterm rewriter (`u_ring_rw [lhs => rhs]` / `u_ring_rw [lhs => rhs] using R`).
    Proves `S.equiv lhs rhs` automatically via `@uCommRingNorm_decide ... rfl` and rewrites every
    occurrence of `lhs` inside compound `Prop` (`ExtPred.holds`, `F.le`, `S.equiv`, `∧`, `∨`, `¬`,
    `→`, `↔`) and `Type v` (`F.lt`, `K.apartZero`, `L.IsUnitW`) goals through nested `SetoidMap.toFun`
    and ring operations — emitting strictly zero kernel axioms. -/
syntax (name := uRingRwTac) "u_ring_rw" " [" term " => " term "]" (" using " term)? : tactic

@[tactic uRingRwTac]
def evalURingRw : Tactic := fun stx =>
  match stx with
  | `(tactic| u_ring_rw [ $lhs:term => $rhs:term ] $[using $r:term]?) => runURingRw r lhs rhs
  | _ => throwUnsupportedSyntax

end FieldLean.Automation
