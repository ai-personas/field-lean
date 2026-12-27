import Lean
import FieldLean.Core.Normalizers

/-!
# FieldLean.Tactics.URingAuto — Genuine `MetaM` Goal-Reifying Ring Tactic (Zero Kernel Axioms)

Companion elaboration-time tactic outside `FieldLeanCore` (so `FieldLeanCore` and `FieldLean.All`
remain strictly `Init`-only with zero `import Lean`). Given any goal `S.equiv lhs rhs` over a
`USetoidCommRing S`:
1. Introduces leading `let` bindings and locates `R : USetoidCommRing S` automatically from the
   local context (or uses the explicit `u_ring_auto R` argument).
2. Recursively inspects the actual Lean proof goal (`lhs` and `rhs`), zeta-expanding local `let`
   bindings and concrete `unatCast` numerals, handling **arbitrary parenthesization**, and
   automatically discovering/deduplicating free variables and subexpression atoms.
3. Emits the exact zero-axiom kernel proof term `@uCommRingNorm_decide S R ρ e1 e2 rfl`.
   Consequently, any theorem proved by `u_ring_auto` depends on **strictly zero axioms**
   (`propext = Quot.sound = Classical.choice = sorryAx = 0`) and zero `Lean.*` constants.
-/

namespace FieldLean.Tactics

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

private def mkNatExpr (n : Nat) : Expr :=
  .lit (.natVal n)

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
  -- Zeta-expand local `let` variables transparently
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

private def findRingInContext (u : Level) (S : Expr) : MetaM (Option Expr) := do
  let targetTy := mkApp (.const ``USetoidCommRing [u]) S
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if ← isDefEq ldecl.type targetTy then
        return some ldecl.toExpr
  return none

private def mkCarrierList (u : Level) (carrierTy : Expr) (atoms : Array Expr) : Expr :=
  atoms.foldr (init := mkApp (.const ``List.nil [u]) carrierTy) fun a acc =>
    mkAppN (.const ``List.cons [u]) #[carrierTy, a, acc]

private def runURingAuto (optR : Option Term) : TacticM Unit := do
  -- Introduce any top-level `let` bindings in the goal statement
  let mut mvarId ← getMainGoal
  let mut target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  while target.isLet do
    let (_, nextId) ← mvarId.intro1
    mvarId := nextId
    target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  replaceMainGoal [mvarId]
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let fn := target.getAppFn.consumeMData
    let args := target.getAppArgs
    unless fn.isConstOf ``SetoidCarrier.equiv && args.size == 3 do
      throwError "u_ring_auto: expected goal of the form `S.equiv lhs rhs`, got:\n  {target}"
    let u := match fn with | .const _ (u :: _) => u | _ => Level.zero
    let S := args[0]!
    let lhs := args[1]!
    let rhs := args[2]!
    let R ← match optR with
      | some stxR => elabTerm stxR (some (mkApp (.const ``USetoidCommRing [u]) S))
      | none =>
        match ← findRingInContext u S with
        | some r => pure r
        | none => throwError "u_ring_auto: could not locate a `USetoidCommRing` instance for {S} in the local context"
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
    unless ← isDefEq (← inferType proof) target do
      throwError "u_ring_auto: reified evaluation failed definitional equality with goal"
    closeMainGoal `u_ring_auto proof

/-- Automatic `MetaM` goal-reifying zero-axiom commutative-ring tactic (`u_ring_auto` / `u_ring_auto R`).
    Inspects the proof goal directly, handles arbitrary parenthesization & local `let` bindings,
    and emits a pure zero-axiom kernel proof term `@uCommRingNorm_decide ... rfl`. -/
syntax (name := uRingAutoTac) "u_ring_auto" (ppSpace term:max)? : tactic

@[tactic uRingAutoTac]
def evalURingAuto : Tactic := fun stx =>
  match stx with
  | `(tactic| u_ring_auto $[$r:term]?) => runURingAuto r
  | _ => throwUnsupportedSyntax

end FieldLean.Tactics
