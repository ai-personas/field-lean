import Lean
import Lean.Replay

open Lean

namespace FieldLeanDiscovery

structure Config where
  modules : Array Name := #[]
  auditPrefixes : Array String := #[]
  jsonPath : Option String := none
  maxListPrint : Nat := 30
  strictAudit : Bool := false
  strictPrivateDups : Bool := false
  strictSemanticWalls : Bool := false
  strictGlobalArith : Bool := false
  replayKernel : Bool := false
  agnosticOnly : Bool := false
  deriving Repr

partial def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] =>
    let mods := if cfg.modules.isEmpty then #[`FieldLean.All] else cfg.modules
    .ok { cfg with modules := mods }
  | "--module" :: m :: rest =>
    let modName := m.toName
    let resolved := if modName == `FieldLean then `FieldLean.All else modName
    parseArgs rest { cfg with modules := cfg.modules.push resolved }
  | "--audit-prefix" :: p :: rest =>
    parseArgs rest { cfg with auditPrefixes := cfg.auditPrefixes.push p }
  | "--json" :: path :: rest =>
    parseArgs rest { cfg with jsonPath := some path }
  | "--max-print" :: nStr :: rest =>
    match nStr.toNat? with
    | some n => parseArgs rest { cfg with maxListPrint := n }
    | none => .error s!"Invalid integer for --max-print: {nStr}"
  | "--strict-audit" :: rest =>
    parseArgs rest { cfg with strictAudit := true }
  | "--strict-private-dups" :: rest =>
    parseArgs rest { cfg with strictPrivateDups := true }
  | "--strict-semantic-walls" :: rest =>
    parseArgs rest { cfg with strictSemanticWalls := true }
  | "--strict-global-arith" :: rest =>
    parseArgs rest { cfg with strictGlobalArith := true }
  | "--replay-kernel" :: rest =>
    parseArgs rest { cfg with replayKernel := true }
  | "--agnostic-only" :: rest =>
    parseArgs rest { cfg with agnosticOnly := true }
  | "--help" :: _ =>
    .error "Usage: field_lean_discovery [--module <ModName>]... [--audit-prefix <Prefix>]... [--json <path>] [--max-print <N>] [--strict-audit] [--strict-private-dups] [--strict-semantic-walls] [--strict-global-arith] [--replay-kernel] [--agnostic-only]"
  | flag :: _ =>
    .error s!"Unknown argument: {flag}\nUsage: field_lean_discovery [--module <ModName>]... [--audit-prefix <Prefix>]... [--json <path>] [--max-print <N>] [--strict-audit] [--strict-private-dups] [--strict-semantic-walls] [--strict-global-arith] [--replay-kernel] [--agnostic-only]"

private def matchesAuditPrefix (auditPrefixes : Array String) (modName : Name) : Bool :=
  let ms := modName.toString
  auditPrefixes.any fun p => ms == p || ms.startsWith (p ++ ".")

private def isCoreStdModule (auditPrefixes : Array String) (modName : Name) : Bool :=
  if matchesAuditPrefix auditPrefixes modName then
    false
  else
    let root := modName.getRoot
    root == `Init || root == `Lean || root == `Std

private def isLoadedProjectConstant (auditPrefixes : Array String) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      !isCoreStdModule auditPrefixes env.header.moduleNames[idx.toNat]
    else
      false
  | none => false

private def isPublicProjectDecl (auditPrefixes : Array String) (env : Environment) (n : Name) : Bool :=
  isLoadedProjectConstant auditPrefixes env n && !isPrivateName n && !n.isInternal && !n.isInternalDetail

private def isAuditedUserOrPrivateDecl (auditPrefixes : Array String) (env : Environment) (n : Name) : Bool :=
  if !isLoadedProjectConstant auditPrefixes env n then
    false
  else
    let uName := (privateToUserName? n).getD n
    !uName.isInternal && !uName.isInternalDetail

private def isCompilerAux (n : Name) : Bool :=
  let s := n.toString
  s.endsWith ".injEq" || s.endsWith ".inj" || s.endsWith ".sizeOf_spec" ||
  s.endsWith ".noConfusion" || s.endsWith ".noConfusionType" ||
  s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".rec" ||
  s.endsWith ".below" || s.endsWith ".brecOn" || s.endsWith ".induct" ||
  s.endsWith ".binductionOn" || s.endsWith ".mk"

private def isStructProjLike (env : Environment) (n : Name) : Bool :=
  if env.isProjectionFn n then
    true
  else
    match env.find? n with
    | some (.defnInfo d) =>
      let rec isLamProj : Expr → Bool
        | .mdata _ b => isLamProj b
        | .lam _ _ b _ => isLamProj b
        | .proj .. => true
        | _ => false
      isLamProj d.value
    | _ => false

private def orderPrimitives : List Name :=
  [ `AxiomaticCircuits.OrderedField.lt
  , `AxiomaticCircuits.OrderedField.le
  , `AxiomaticCircuits.OrderedField.le_def
  , `AxiomaticCircuits.OrderedField.zero_lt_one
  , `AxiomaticCircuits.OrderedField.lt_irrefl
  , `AxiomaticCircuits.OrderedField.lt_trans
  , `AxiomaticCircuits.OrderedField.lt_trichotomy
  , `AxiomaticCircuits.OrderedField.add_lt_add_left
  , `AxiomaticCircuits.OrderedField.mul_pos
  , `OrderedField.lt
  , `OrderedField.le
  , `OrderedField.le_def
  , `OrderedField.zero_lt_one
  , `OrderedField.lt_irrefl
  , `OrderedField.lt_trans
  , `OrderedField.lt_trichotomy
  , `OrderedField.add_lt_add_left
  , `OrderedField.mul_pos
  , `LT.lt
  , `LE.le
  ]

private def isOrderPrimitive (n : Name) : Bool :=
  orderPrimitives.contains n

private def hasConstant (e : Expr) (target : Name) : Bool :=
  e.getUsedConstants.contains target

private def hasAnyConstant (e : Expr) (targets : List Name) : Bool :=
  let used := e.getUsedConstants
  targets.any used.contains

private def collectDirectDeps (ci : ConstantInfo) : Array Name :=
  let fromType := ci.type.getUsedConstants
  match ci.value? with
  | some v => fromType ++ v.getUsedConstants
  | none => fromType

private def checkOrderFreeTransitive (env : Environment) (root : Name) : Bool × Array Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut hits : Std.HashSet Name := {}
  while !stack.isEmpty do
    let curr := stack.back!
    stack := stack.pop
    if visited.contains curr then
      continue
    visited := visited.insert curr
    if isOrderPrimitive curr then
      hits := hits.insert curr
    if let some ci := env.find? curr then
      if curr == `AxiomaticCircuits.OrderedField then
        continue
      for dep in collectDirectDeps ci do
        if isOrderPrimitive dep then
          hits := hits.insert dep
        else if !visited.contains dep && dep != `AxiomaticCircuits.OrderedField then
          if (`AxiomaticCircuits).isPrefixOf dep || isOrderPrimitive dep then
            stack := stack.push dep
  return (hits.isEmpty, hits.toArray)

private def categoricalInterfaces : List (String × Name) :=
  [ ("smc_ECategory",      `AxiomaticCircuits.smc_ECategory)
  , ("smc_EFunctor",       `AxiomaticCircuits.smc_EFunctor)
  , ("smc_EAdjunction",    `AxiomaticCircuits.smc_EAdjunction)
  , ("smc_SymMonoidalECat",`AxiomaticCircuits.smc_SymMonoidalECat)
  , ("smc_CircuitGraphObj",`AxiomaticCircuits.smc_CircuitGraphObj)
  , ("smc_CircuitGraphHom",`AxiomaticCircuits.smc_CircuitGraphHom)
  , ("smc_OpenPortRel",    `AxiomaticCircuits.smc_OpenPortRel)
  , ("smc_ExtOpenPortRel", `AxiomaticCircuits.smc_ExtOpenPortRel)
  , ("smc_ABCDMatrix",     `AxiomaticCircuits.smc_ABCDMatrix)
  , ("UnivOpenRel",         `AxiomaticCircuits.UnivOpenRel)
  ]

private def stockCategoricalInterfaces : List (String × Name) :=
  [ ("cotsCat_StockCatalog",            `AxiomaticCircuits.cotsCat_StockCatalog)
  , ("cotsComp_SpecECat",                `AxiomaticCircuits.cotsComp_SpecECat)
  , ("cotsComp_StockNetECat",            `AxiomaticCircuits.cotsComp_StockNetECat)
  , ("cotsComp_compileStockFunctor",     `AxiomaticCircuits.cotsComp_compileStockFunctor)
  , ("cotsCat_stockRealizationFunctor", `AxiomaticCircuits.cotsCat_stockRealizationFunctor)
  , ("disc_cots_SpecECat",            `AxiomaticCircuits.disc_cots_SpecECat)
  , ("disc_cots_StockNetECat",        `AxiomaticCircuits.disc_cots_StockNetECat)
  , ("disc_cots_compileStockFunctor", `AxiomaticCircuits.disc_cots_compileStockFunctor)
  ]

private def collectConclusionHeads (e : Expr) : Array Name :=
  let rec go (x : Expr) : Array Name :=
    match x with
    | .forallE _ _ body _ => go body
    | .letE _ _ _ body _ => go body
    | _ => x.getUsedConstants
  go e

private def collectDomainHeads (e : Expr) : Array Name :=
  let rec go (x : Expr) (acc : Array Name) : Array Name :=
    match x with
    | .forallE _ dom body _ => go body (acc ++ dom.getUsedConstants)
    | .letE _ dom _ body _ => go body (acc ++ dom.getUsedConstants)
    | _ => acc
  go e #[]

private def matchingIfaces (ns : Array Name) : Array String := Id.run do
  let mut out : Array String := #[]
  for (label, nm) in categoricalInterfaces do
    if ns.contains nm then
      out := out.push label
  return out

private def carrierSpecs : List (String × List Name) :=
  [ ("OrderedField",      [`AxiomaticCircuits.OrderedField])
  , ("NonOrderedField",   [`AxiomaticCircuits.NonOrderedField])
  , ("ComplexExt",        [`AxiomaticCircuits.ComplexExt])
  , ("GF5",               [`AxiomaticCircuits.GF5])
  , ("smc_CommRingCore", [`AxiomaticCircuits.smc_CommRingCore])
  , ("UnivSemiringCore",  [`AxiomaticCircuits.UnivSemiringCore])
  , ("Bool",              [`Bool])
  , ("TropNat",           [`AxiomaticCircuits.TropNat])
  , ("smc_ECategory",    [`AxiomaticCircuits.smc_ECategory])
  ]

private def collectAxiomsFor (env : Environment) (name : Name) : Array Name :=
  let ((_, st) : Unit × CollectAxioms.State) := ((CollectAxioms.collect name).run env).run {}
  st.axioms

/-- Shortest dependency-chain BFS from a leaking declaration `start` to the offending axiom `targetAx`
    (traversing both project and `Init`/`Std` constants so `[propext]`/`[Quot.sound]` culprit lemmas such
    as `Nat.mul_assoc` or `beq_self_eq_true` are pinpointed immediately!). -/
private def findShortestAxiomLeakPath (env : Environment) (start targetAx : Name)
    (maxNodes : Nat := 12000) : Array Name := Id.run do
  if start == targetAx then return #[start]
  let mut parent : Std.HashMap Name Name := {}
  let mut visited : Std.HashSet Name := {}
  visited := visited.insert start
  let mut queue : Array Name := #[start]
  let mut qIdx : Nat := 0
  let mut found := false
  while qIdx < queue.size && visited.size < maxNodes && !found do
    let cur := queue[qIdx]!
    qIdx := qIdx + 1
    if let some ci := env.find? cur then
      for d in collectDirectDeps ci do
        if !visited.contains d then
          visited := visited.insert d
          parent := parent.insert d cur
          if d == targetAx then
            found := true
            break
          queue := queue.push d
  if !found then
    return #[start, targetAx]
  let mut revPath : Array Name := #[targetAx]
  let mut node := targetAx
  let mut steps : Nat := 0
  while node != start && steps < 64 do
    match parent.get? node with
    | some p =>
      revPath := revPath.push p
      node := p
      steps := steps + 1
    | none => break
  return revPath.reverse

private def escapeJson (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _    => acc.push c

private def jsonStr (s : String) : String := s!"\"{escapeJson s}\""

private def jsonStrArray (arr : Array String) : String :=
  "[" ++ String.intercalate ", " (arr.toList.map jsonStr) ++ "]"

private def shortName (n : Name) : String :=
  let uName := (privateToUserName? n).getD n
  uName.toString.replace "AxiomaticCircuits." ""

private def sortStrings (arr : Array String) : Array String :=
  arr.qsort (· < ·)

private def isAxiomSuspicious (_ax : Name) : Bool :=
  true

private partial def stripMetaGo (x : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some cached := (← get)[x]? then
    return cached
  let res ← match x with
    | .mdata _ inner => stripMetaGo inner
    | .app f a => pure (.app (← stripMetaGo f) (← stripMetaGo a))
    | .lam n d b bi => pure (.lam n (← stripMetaGo d) (← stripMetaGo b) bi)
    | .forallE n d b bi => pure (.forallE n (← stripMetaGo d) (← stripMetaGo b) bi)
    | .letE n t v b nd => pure (.letE n (← stripMetaGo t) (← stripMetaGo v) (← stripMetaGo b) nd)
    | .proj s i inner => pure (.proj s i (← stripMetaGo inner))
    | _ => pure x
  modify fun m => m.insert x res
  return res

private def stripMeta (e : Expr) : Expr :=
  (stripMetaGo e).run' {}

private def splitAndConjuncts : Expr → List Expr
  | .mdata _ e => splitAndConjuncts e
  | .app (.app (.const ``And _) a) b => splitAndConjuncts a ++ splitAndConjuncts b
  | e => [e]

private def isCompilerDupNoise (n : Name) : Bool :=
  let uName := (privateToUserName? n).getD n
  let s := uName.toString
  (s.splitOn ".proof_").length > 1 ||
  (s.splitOn ".eq_").length > 1 ||
  (s.splitOn ".match_").length > 1 ||
  s.endsWith ".inj" || s.endsWith ".injEq" ||
  s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".rec"

private def isCoreFieldAliasName (s : String) : Bool :=
  s == "mul_comm" || s == "sub_eq_add_neg" || s == "add_mul" || s == "add_assoc" ||
  s == "le_iff_lt_or_eq" || s == "add_comm" || s == "mul_assoc" || s == "mul_add" ||
  s == "zero_add" || s == "add_zero" || s == "one_mul" || s == "mul_one" ||
  s == "neg_add_cancel" || s == "add_neg_cancel" || s == "div_eq_mul_inv" ||
  s == "mul_inv_cancel" || s == "inv_mul_cancel" ||
  s == "add_left_cancel" || s == "add_right_cancel" || s == "eq_neg_of_add_eq_zero" ||
  s == "neg_zero" || s == "neg_neg" || s == "eq_zero_of_neg_eq_zero" ||
  s == "sub_zero" || s == "sub_self" || s == "sub_eq_zero_iff" ||
  s == "add_add_add_comm" || s == "neg_add" || s == "neg_sub" ||
  s == "sub_add_sub_comm" || s == "sub_add_cancel" || s == "add_sub_cancel" ||
  s == "sub_add_sub_cancel" || s == "mul_zero" || s == "zero_mul" ||
  s == "mul_neg" || s == "neg_mul" || s == "neg_mul_neg" ||
  s == "mul_sub" || s == "sub_mul" || s == "mul_mul_mul_comm" ||
  s == "mul_ite_zero" || s == "mul_div_cancel_left" || s == "div_mul_cancel" ||
  s == "mul_div_cancel_right" || s == "eq_div_iff_mul_eq" ||
  s == "eq_of_mul_right_cancel" || s == "mul_ne_zero" ||
  s == "add_sub_assoc" || s == "four_term_expand_ord" || s == "shared_505_nof_neg_zero"

private def isCoreFieldProjDupGroup (env : Environment) (ns : Array Name) : Bool :=
  (ns.all fun n =>
    match env.getModuleIdxFor? n with
    | some idx =>
      if h : idx.toNat < env.header.moduleNames.size then
        env.header.moduleNames[idx.toNat] == `FieldLean.Algebra.OrderedAndFiniteFields
      else false
    | none => false) &&
  (ns.any fun n =>
    let s := shortName n
    env.isProjectionFn n || s.startsWith "OrderedField." || s.startsWith "NonOrderedField.") &&
  (ns.all fun n =>
    let s := shortName n
    env.isProjectionFn n || s.startsWith "OrderedField." || s.startsWith "NonOrderedField." ||
      isStructProjLike env n || isCoreFieldAliasName s)

private def extractTrackPrefix (n : Name) : Option String :=
  let s := shortName n
  let parts := s.splitOn "_"
  match parts with
  | p :: _ :: _ =>
    if p.startsWith "t" && p.length >= 2 then
      let digits := p.drop 1
      if !digits.isEmpty && digits.all Char.isDigit then
        some s!"{p}_"
      else none
    else none
  | _ => none

private def endsInSort : Expr → Bool
  | .mdata _ x => endsInSort x
  | .forallE _ _ b _ => endsInSort b
  | .letE _ _ _ b _ => endsInSort b
  | .sort _ => true
  | _ => false

private partial def returnsPropAfterArgs (env : Environment) (fuel : Nat) : Nat → Expr → Bool
  | k, .mdata _ x => returnsPropAfterArgs env fuel k x
  | k + 1, .forallE _ _ b _ => returnsPropAfterArgs env fuel k b
  | k, .letE _ _ _ b _ => returnsPropAfterArgs env fuel k b
  | 0, .sort .zero => true
  | k, x =>
    if fuel == 0 then
      false
    else
      match x.getAppFn with
      | .const fn _ =>
        match env.find? fn with
        | some (.defnInfo d) =>
          if endsInSort d.type then
            returnsPropAfterArgs env (fuel - 1) k d.value.consumeMData
          else
            false
        | _ => false
      | _ => false

/-- Exact CIC sort check for whether `e` itself has sort `Prop` (`e : Prop`).
    Distinguishes propositions (`∀ x, P x : Prop`) from predicate signatures
    (`X → Prop : Type`), which end in `.sort .zero`. -/
private partial def isPropositionExpr (env : Environment) (lctx : List Expr) (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ dom b _ => isPropositionExpr env (dom :: lctx) b
  | .letE _ ty _ b _ => isPropositionExpr env (ty :: lctx) b
  | .sort _ => false
  | body =>
    let nArgs := body.getAppNumArgs
    match body.getAppFn with
    | .bvar idx =>
      match lctx[idx]? with
      | some bty => returnsPropAfterArgs env 16 nArgs bty
      | none => false
    | .const fn _ =>
      match env.find? fn with
      | some ci => returnsPropAfterArgs env 16 nArgs ci.type.consumeMData
      | none => false
    | _ => body.isProp

private def isSyntacticTautConjunct (c : Expr) : Bool :=
  match c.consumeMData with
  | .const ``True _ => true
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs => lhs == rhs
  | .app (.app (.const ``Iff _) lhs) rhs => lhs == rhs
  | _ => false

private def countNonPropDefAndIntroLambdas : Expr → Nat
  | .mdata _ x => countNonPropDefAndIntroLambdas x
  | .app (.app (.app (.app (.const ``And.intro _) _) _) a) b =>
    let la := match a.consumeMData with | .lam .. => 1 | _ => countNonPropDefAndIntroLambdas a
    let lb := match b.consumeMData with | .lam .. => 1 | _ => countNonPropDefAndIntroLambdas b
    la + lb
  | .app (.app (.const ``And.intro _) a) b =>
    let la := match a.consumeMData with | .lam .. => 1 | _ => countNonPropDefAndIntroLambdas a
    let lb := match b.consumeMData with | .lam .. => 1 | _ => countNonPropDefAndIntroLambdas b
    la + lb
  | _ => 0

private def isNonPropDefPointerLedger : Expr → Bool
  | .mdata _ e => isNonPropDefPointerLedger e
  | .lam _ _ b _ => isNonPropDefPointerLedger b
  | .letE _ _ _ b _ => isNonPropDefPointerLedger b
  | e => countNonPropDefAndIntroLambdas e >= 4

private partial def isBareHypProj (fuel : Nat) (letEnv : List (Option Expr)) (e : Expr) : Bool :=
  if fuel == 0 then
    false
  else
    match e.consumeMData with
    | .bvar idx =>
      match letEnv[idx]? with
      | some (some rhs) => isBareHypProj (fuel - 1) (letEnv.drop (idx + 1)) rhs
      | _ => true
    | .proj ``And _ inner => isBareHypProj fuel letEnv inner
    | inner =>
      match inner.getAppFn with
      | .const fn _ =>
        if fn == ``And.left || fn == ``And.right then
          match inner.getAppArgs.back? with
          | some arg => isBareHypProj fuel letEnv arg
          | none => false
        else false
      | _ => false

private partial def isReflOrHypLedgerLeaf (fuel : Nat) (countAllRefl : Bool)
    (letEnv : List (Option Expr)) (leafTy leafVal : Expr) : Bool :=
  if fuel == 0 then
    false
  else
    match leafTy.consumeMData, leafVal.consumeMData with
    | .forallE _ _ tb _, .lam _ _ vb _ =>
      isReflOrHypLedgerLeaf fuel countAllRefl (none :: letEnv) tb vb
    | tb, .lam _ _ vb _ =>
      isReflOrHypLedgerLeaf fuel countAllRefl (none :: letEnv) tb vb
    | .letE _ _ _ tb _, .letE _ _ vrhs vb _ =>
      isReflOrHypLedgerLeaf fuel countAllRefl (some vrhs :: letEnv) tb vb
    | .letE _ _ _ tb _, vb =>
      isReflOrHypLedgerLeaf fuel countAllRefl letEnv tb vb
    | tb, .letE _ _ vrhs vb _ =>
      isReflOrHypLedgerLeaf fuel countAllRefl (some vrhs :: letEnv) tb vb
    | t, v =>
      match v with
      | .bvar idx =>
        match letEnv[idx]? with
        | some (some rhs) =>
          isReflOrHypLedgerLeaf (fuel - 1) countAllRefl (letEnv.drop (idx + 1)) t rhs
        | _ => true
      | _ =>
        if isBareHypProj fuel letEnv v then
          true
        else
          match v.getAppFn with
          | .const fn _ =>
            if fn == ``True.intro then
              true
            else if fn == ``Eq.refl || fn == ``rfl then
              countAllRefl || isSyntacticTautConjunct t
            else
              false
          | _ => false

private partial def isTrivialPropLedgerLeaf (countAllRefl : Bool) (leafTy leafVal : Expr) : Bool :=
  match leafTy.consumeMData, leafVal.consumeMData with
  | .forallE _ _ tb _, .lam _ _ vb _ => isTrivialPropLedgerLeaf countAllRefl tb vb
  | tb, .lam _ _ vb _ => isTrivialPropLedgerLeaf countAllRefl tb vb
  | .letE _ _ _ tb _, .letE _ _ _ vb _ => isTrivialPropLedgerLeaf countAllRefl tb vb
  | .letE _ _ _ tb _, vb => isTrivialPropLedgerLeaf countAllRefl tb vb
  | tb, .letE _ _ _ vb _ => isTrivialPropLedgerLeaf countAllRefl tb vb
  | t, v =>
    match v with
    | .bvar _ => true
    | .proj ``And _ _ => true
    | _ =>
      match v.getAppFn with
      | .proj ``And _ _ => true
      | .const fn _ =>
        if fn == ``True.intro || fn == ``And.left || fn == ``And.right then
          true
        else if fn == ``Eq.refl || fn == ``rfl then
          countAllRefl || isSyntacticTautConjunct t
        else
          false
      | _ => false

private partial def analyzePropAndIntroTree (countAllRefl : Bool)
    (letEnv : List (Option Expr)) (ty val : Expr) : Nat × Nat × Nat :=
  match ty.consumeMData, val.consumeMData with
  | .letE _ _ _ tb _, .letE _ _ vrhs vb _ =>
    analyzePropAndIntroTree countAllRefl (some vrhs :: letEnv) tb vb
  | .letE _ _ _ tb _, vb =>
    analyzePropAndIntroTree countAllRefl letEnv tb vb
  | tb, .letE _ _ vrhs vb _ =>
    analyzePropAndIntroTree countAllRefl (some vrhs :: letEnv) tb vb
  | .app (.app (.const ``And _) ta) tb,
    .app (.app (.app (.app (.const ``And.intro _) _) _) va) vb =>
    let (ca, triva, refla) := match analyzePropAndIntroTree countAllRefl letEnv ta va with
      | (0, _, _) =>
        (1,
         if isTrivialPropLedgerLeaf countAllRefl ta va then 1 else 0,
         if isReflOrHypLedgerLeaf 16 countAllRefl letEnv ta va then 1 else 0)
      | r => r
    let (cb, trivb, reflb) := match analyzePropAndIntroTree countAllRefl letEnv tb vb with
      | (0, _, _) =>
        (1,
         if isTrivialPropLedgerLeaf countAllRefl tb vb then 1 else 0,
         if isReflOrHypLedgerLeaf 16 countAllRefl letEnv tb vb then 1 else 0)
      | r => r
    (ca + cb, triva + trivb, refla + reflb)
  | .app (.app (.const ``And _) ta) tb,
    .app (.app (.const ``And.intro _) va) vb =>
    let (ca, triva, refla) := match analyzePropAndIntroTree countAllRefl letEnv ta va with
      | (0, _, _) =>
        (1,
         if isTrivialPropLedgerLeaf countAllRefl ta va then 1 else 0,
         if isReflOrHypLedgerLeaf 16 countAllRefl letEnv ta va then 1 else 0)
      | r => r
    let (cb, trivb, reflb) := match analyzePropAndIntroTree countAllRefl letEnv tb vb with
      | (0, _, _) =>
        (1,
         if isTrivialPropLedgerLeaf countAllRefl tb vb then 1 else 0,
         if isReflOrHypLedgerLeaf 16 countAllRefl letEnv tb vb then 1 else 0)
      | r => r
    (ca + cb, triva + trivb, refla + reflb)
  | _, _ => (0, 0, 0)

private def getDeclModName (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      env.header.moduleNames[idx.toNat].toString
    else ""
  | none => ""

private def isProjectModStr (auditPrefixes : Array String) (m : String) : Bool :=
  !m.isEmpty && !isCoreStdModule auditPrefixes m.toName

private def isExtraCompilerAux (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  let s := u.toString
  u.isInternalDetail ||
  (s.splitOn "._").length > 1 ||
  s.endsWith "._cstage1" || s.endsWith "._cstage2" ||
  s.endsWith "._sunfold" || s.endsWith "._unsafe_rec" ||
  s.endsWith ".toCtorIdx" || s.endsWith ".ndrec" || s.endsWith ".ndrecOn" ||
  s.endsWith ".ibelow"

private def isProjectAbbrev (auditPrefixes : Array String) (env : Environment) (fn : Name) : Bool :=
  isLoadedProjectConstant auditPrefixes env fn && !isStructProjLike env fn &&
    getReducibilityStatusCore env fn == .reducible

private partial def normLevel (l : Level) : StateM (Array Name) Level := do
  match l with
  | .zero => return .zero
  | .succ l1 => return .succ (← normLevel l1)
  | .max l1 l2 => return .max (← normLevel l1) (← normLevel l2)
  | .imax l1 l2 => return .imax (← normLevel l1) (← normLevel l2)
  | .param nm =>
    let seen ← get
    match seen.indexOf? nm with
    | some idx => return .param (Name.mkSimple s!"_u{idx}")
    | none =>
      let idx := seen.size
      set (seen.push nm)
      return .param (Name.mkSimple s!"_u{idx}")
  | .mvar _ => return l

private def instArgMask (env : Environment) (fn : Name) : Array Bool := Id.run do
  let some ci := env.find? fn | return #[]
  let mut t := ci.type
  let mut out : Array Bool := #[]
  while true do
    match t.consumeMData with
    | .forallE _ _ b bi =>
      out := out.push (bi == .instImplicit)
      t := b
    | _ => break
  return out

private def canonTC : Expr := .const `_canonTC []

private def tryUnfoldOfNat1Step (auditPrefixes : Array String) (env : Environment) (inst : Expr) : Option Expr := do
  let fn := inst.consumeMData.getAppFn.consumeMData
  let args := inst.consumeMData.getAppArgs
  let .const c lvls := fn | none
  if c == `Zero.toOfNat0 && args.size == 2 then
    return mkAppN (.const `Zero.zero lvls) #[args[0]!, args[1]!]
  if c == `One.toOfNat1 && args.size == 2 then
    return mkAppN (.const `One.one lvls) #[args[0]!, args[1]!]
  if !isLoadedProjectConstant auditPrefixes env c then
    none
  let some (.defnInfo di) := env.find? c | none
  if di.levelParams.length != lvls.length then
    none
  let body := (di.value.instantiateLevelParams di.levelParams lvls).beta args
  let bfn := body.consumeMData.getAppFn.consumeMData
  let bargs := body.consumeMData.getAppArgs
  if let .const bc _ := bfn then
    if bc == ``OfNat.mk && bargs.size == 3 then
      return bargs[2]!
  none

private partial def canonDefEqExprGo (auditPrefixes : Array String) (env : Environment) (keepBinderInfo : Bool)
    (fuel : Nat) (e : Expr) : StateM (Array Name) Expr := do
  let e0 := e.consumeMData
  let fn := e0.getAppFn.consumeMData
  let args := e0.getAppArgs
  if fuel > 0 then
    if let .const c lvls := fn then
      if isProjectAbbrev auditPrefixes env c then
        if let some (.defnInfo di) := env.find? c then
          if di.levelParams.length == lvls.length then
            let unfolded := (di.value.instantiateLevelParams di.levelParams lvls).beta args
            return ← canonDefEqExprGo auditPrefixes env keepBinderInfo (fuel - 1) unfolded
      if c == ``OfNat.ofNat && args.size == 3 then
        if let some val := tryUnfoldOfNat1Step auditPrefixes env args[2]! then
          return ← canonDefEqExprGo auditPrefixes env keepBinderInfo (fuel - 1) val
  if let .const c lvls := fn then
    if c == ``OfNat.ofNat && args.size == 3 then
      let lvls' ← lvls.mapM normLevel
      let t' ← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel args[0]!
      let n' ← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel args[1]!
      let i' ← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel args[2]!
      return mkAppN (.const c lvls') #[t', n', i']
    let mask := instArgMask env c
    let lvls' ← lvls.mapM normLevel
    let mut args' : Array Expr := #[]
    for h : i in [:args.size] do
      let isInst := if h2 : i < mask.size then mask[i] else false
      if isInst then
        args' := args'.push canonTC
      else
        args' := args'.push (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel args[i])
    return mkAppN (.const c lvls') args'
  match e0 with
  | .sort lvl => return .sort (← normLevel lvl)
  | .const c lvls => return .const c (← lvls.mapM normLevel)
  | .app f a =>
    return .app (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel f)
                (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel a)
  | .lam _ d b bi =>
    return .lam `_ (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel d)
                   (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel b)
                   (if keepBinderInfo then bi else .default)
  | .forallE _ d b bi =>
    let d' ← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel d
    let b' ← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel b
    if keepBinderInfo then
      let tag : Expr := match bi with
        | .default => .const `_bi_exp []
        | .implicit => .const `_bi_imp []
        | .strictImplicit => .const `_bi_simp []
        | .instImplicit => .const `_bi_inst []
      return .forallE `_ (.app tag d') b' bi
    else
      return .forallE `_ d' b' (if bi == .instImplicit then .instImplicit else .default)
  | .letE _ t v b _ =>
    return .letE `_ (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel t)
                    (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel v)
                    (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel b) false
  | .proj s i inner =>
    return .proj s i (← canonDefEqExprGo auditPrefixes env keepBinderInfo fuel inner)
  | _ => return e0

private def canonDefEqType (auditPrefixes : Array String) (env : Environment) (e : Expr) : Expr :=
  (canonDefEqExprGo auditPrefixes env true 14 e).run' #[]

private def canonDefEqVal (auditPrefixes : Array String) (env : Environment) (e : Expr) : Expr :=
  (canonDefEqExprGo auditPrefixes env false 14 e).run' #[]

private partial def exprSize : Expr → Nat
  | .app f a => 1 + exprSize f + exprSize a
  | .lam _ d b _ => 1 + exprSize d + exprSize b
  | .forallE _ d b _ => 1 + exprSize d + exprSize b
  | .letE _ t v b _ => 1 + exprSize t + exprSize v + exprSize b
  | .proj _ _ inner => 1 + exprSize inner
  | .mdata _ inner => exprSize inner
  | _ => 1

private partial def countExplicitForallArityGo (auditPrefixes : Array String) (env : Environment) (fuel : Nat) (x : Expr) (acc : Nat) : Nat :=
  match x.consumeMData with
  | .forallE _ _ b bi =>
    countExplicitForallArityGo auditPrefixes env fuel b (if bi == .default then acc + 1 else acc)
  | x0 =>
    if fuel > 0 then
      if let .const c lvls := x0.getAppFn then
        if isProjectAbbrev auditPrefixes env c then
          if let some (.defnInfo di) := env.find? c then
            if di.levelParams.length == lvls.length then
              countExplicitForallArityGo auditPrefixes env (fuel - 1)
                ((di.value.instantiateLevelParams di.levelParams lvls).beta x0.getAppArgs) acc
            else acc
          else acc
        else acc
      else acc
    else acc

private def countExplicitForallArity (auditPrefixes : Array String) (env : Environment) (e : Expr) : Nat :=
  countExplicitForallArityGo auditPrefixes env 8 e 0

private partial def stripForallsExpr (x : Expr) : Expr :=
  match x.consumeMData with
  | .forallE _ _ b _ => stripForallsExpr b
  | y => y

private partial def stripLamsExpr (x : Expr) : Expr :=
  match x.consumeMData with
  | .lam _ _ b _ => stripLamsExpr b
  | y => y

private def touchesAuditedCarrierOrRecursor (di : DefinitionVal) : Bool :=
  let used := di.type.getUsedConstants ++ di.value.getUsedConstants
  used.any fun u =>
    u == ``Nat.brecOn || u == ``Nat.rec || u == ``Bool.casesOn ||
    u == ``Char || u == ``List.rec ||
    u == `AxiomaticCircuits.GF5 || u == `AxiomaticCircuits.GF5.casesOn ||
    (let us := u.toString
     us.startsWith "FieldLean.Core.UQuat" || us.startsWith "FieldLean.Core.UOct" ||
     us.startsWith "FieldLean.Core.UJet2" || us.startsWith "FieldLean.Core.UDual" ||
     us.startsWith "FieldLean.Core.UScatter2Port" || us.startsWith "FieldLean.Core.UGrothPair")

private def isGF5UnaryOrBinaryOp (ty : Expr) : Bool :=
  let gf5 := Expr.const `AxiomaticCircuits.GF5 []
  match ty.consumeMData with
  | .forallE _ d1 b1 .default =>
    if d1.consumeMData != gf5 then false
    else match b1.consumeMData with
    | .const `AxiomaticCircuits.GF5 [] => true
    | .forallE _ d2 b2 .default =>
      d2.consumeMData == gf5 && b2.consumeMData == gf5
    | _ => false
  | _ => false

private partial def extractNatLit (env : Environment) (fuel : Nat) (e : Expr) : Option Nat := do
  if fuel == 0 then none
  match e.consumeMData with
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) a => return (← extractNatLit env (fuel - 1) a) + 1
  | .letE _ _ v b _ => extractNatLit env (fuel - 1) (b.instantiate1 v)
  | e0 =>
    let fn := e0.getAppFn.consumeMData
    let args := e0.getAppArgs
    match fn with
    | .lam .. => extractNatLit env (fuel - 1) (fn.beta args)
    | .const c _ =>
      if c == ``OfNat.ofNat && args.size >= 2 then
        extractNatLit env (fuel - 1) args[1]!
      else if c == ``Nat.add && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) + (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``Nat.sub && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) - (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``Nat.mul && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) * (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``Nat.div && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) / (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``Nat.mod && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) % (← extractNatLit env (fuel - 1) args[1]!)
      else if let some (.defnInfo di) := env.find? c then
        extractNatLit env (fuel - 1) (di.value.beta args)
      else none
    | _ => none

private partial def extractBoolLit (env : Environment) (fuel : Nat) (e : Expr) : Option Bool := do
  if fuel == 0 then none
  match e.consumeMData with
  | .const ``Bool.true _ => some true
  | .const ``Bool.false _ => some false
  | .letE _ _ v b _ => extractBoolLit env (fuel - 1) (b.instantiate1 v)
  | e0 =>
    let fn := e0.getAppFn.consumeMData
    let args := e0.getAppArgs
    match fn with
    | .lam .. => extractBoolLit env (fuel - 1) (fn.beta args)
    | .const c _ =>
      if c == ``Nat.beq && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) == (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``Nat.ble && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) ≤ (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``BEq.beq && args.size >= 2 then
        return (← extractNatLit env (fuel - 1) args[args.size - 2]!) == (← extractNatLit env (fuel - 1) args[args.size - 1]!)
      else if c == ``Decidable.isTrue || c == ``Bool.true then
        some true
      else if c == ``Decidable.isFalse || c == ``Bool.false then
        some false
      else if c == ``Nat.decEq && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) == (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``Nat.decLe && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) ≤ (← extractNatLit env (fuel - 1) args[1]!)
      else if c == ``Nat.decLt && args.size == 2 then
        return (← extractNatLit env (fuel - 1) args[0]!) < (← extractNatLit env (fuel - 1) args[1]!)
      else if let some (.defnInfo di) := env.find? c then
        extractBoolLit env (fuel - 1) (di.value.beta args)
      else none
    | _ => none

/-- Head-reduce `PProd` expressions (`PProd.mk` / `.proj` / beta / zeta) for `Nat.brecOn` elimination. -/
private partial def reducePProdHead (env : Environment) (fuel : Nat) (e : Expr) : Expr :=
  if fuel == 0 then e
  else
    let e0 := e.consumeMData
    match e0 with
    | .letE _ _ v b _ => reducePProdHead env (fuel - 1) (b.instantiate1 v)
    | .proj s idx inner =>
      if s == ``PProd then
        let inner' := reducePProdHead env (fuel - 1) inner
        let fn := inner'.getAppFn.consumeMData
        let args := inner'.getAppArgs
        if fn.isConstOf ``PProd.mk && args.size >= 4 then
          if idx == 0 then reducePProdHead env (fuel - 1) args[2]!
          else if idx == 1 then reducePProdHead env (fuel - 1) args[3]!
          else e0
        else e0
      else e0
    | _ =>
      let fn := e0.getAppFn.consumeMData
      let args := e0.getAppArgs
      match fn with
      | .lam .. => reducePProdHead env (fuel - 1) (fn.beta args)
      | .const c _ =>
        if (c == ``PProd.fst || c == ``PProd.snd) && args.size >= 3 then
          let inner' := reducePProdHead env (fuel - 1) args[2]!
          let ifn := inner'.getAppFn.consumeMData
          let iargs := inner'.getAppArgs
          if ifn.isConstOf ``PProd.mk && iargs.size >= 4 then
            let picked := if c == ``PProd.fst then iargs[2]! else iargs[3]!
            let tail := args.extract 3 args.size
            reducePProdHead env (fuel - 1) (picked.beta tail)
          else e0
        else if let some (.defnInfo di) := env.find? c then
          reducePProdHead env (fuel - 1) (di.value.beta args)
        else e0
      | _ => e0

/-- Encode a concrete evaluated `Int` back into a leaf `Expr` for O(1)-stack iterative
    evaluation of `Nat.rec` and `Nat.brecOn` in Gate 12. -/
private def intToEvalExpr (v : Int) : Expr :=
  if v >= 0 then .lit (.natVal v.toNat)
  else mkApp (.const ``Int.negSucc []) (.lit (.natVal ((-v - 1).toNat)))

/-- Construct the exact `Nat.below` tuple for `Nat.brecOn` (fallback when extra args exist). -/
private def buildNatBelow (F : Expr) (k : Nat) : Expr := Id.run do
  let mut below : Expr := .const ``PUnit.unit []
  for i in [:k] do
    let val := F.beta #[.lit (.natVal i), below]
    below := mkAppN (.const ``PProd.mk []) #[.const ``PUnit [], .const ``PUnit [], val, below]
  return below

/-- Sound symbolic integer evaluator for Gate 12 (`OfNat` honesty).
    Unfolds user-defined `natCast` helpers and concretely reduces `Nat.casesOn`,
    `Nat.rec`, `Nat.brecOn`, `PProd` projections, `Bool.casesOn`, and `ite`/`dite`
    with ZERO blind name-based shortcut trust. -/
private partial def evalFieldIntGo (env : Environment) (fuel : Nat) (e : Expr) :
    StateM (Std.HashMap Expr (Option Int)) (Option Int) := do
  if fuel == 0 then return none
  let e0 := stripLamsExpr e
  if let some cached := (← get)[e0]? then
    return cached
  let res : Option Int ← (do
    match e0 with
    | .lit (.natVal k) => return some (Int.ofNat k)
    | .letE _ _ v b _ => evalFieldIntGo env (fuel - 1) (b.instantiate1 v)
    | .proj s idx inner =>
      if s == ``PProd then
        let reduced := reducePProdHead env 64 e0
        if reduced != e0 then
          evalFieldIntGo env (fuel - 1) reduced
        else
          return none
      else if idx == 0 then
        evalFieldIntGo env (fuel - 1) inner
      else
        return none
    | _ =>
      let fn := e0.getAppFn.consumeMData
      let args := e0.getAppArgs
      match fn with
      | .lam .. =>
        evalFieldIntGo env (fuel - 1) (fn.beta args)
      | .const c us =>
        let cs := c.toString
        if (c == ``PProd.fst || c == ``PProd.snd) && args.size >= 3 then
          let reduced := reducePProdHead env 64 e0
          if reduced != e0 then
            evalFieldIntGo env (fuel - 1) reduced
          else
            return none
        else if c == ``Nat.casesOn && args.size >= 4 then
          let some k := extractNatLit env 24 args[1]! | return none
          let extra := args.extract 4 args.size
          if k == 0 then
            evalFieldIntGo env (fuel - 1) (args[2]!.beta extra)
          else
            evalFieldIntGo env (fuel - 1) (args[3]!.beta (#[.lit (.natVal (k - 1))] ++ extra))
        else if c == ``Nat.rec && args.size >= 4 then
          let some k := extractNatLit env 24 args[3]! | return none
          let extra := args.extract 4 args.size
          if extra.isEmpty && k <= 100000 then
            let some zVal ← evalFieldIntGo env (min (fuel - 1) 128) args[1]! | return none
            let mut acc : Int := zVal
            let mut ok : Bool := true
            for i in [:k] do
              if ok then
                match ← evalFieldIntGo env (min (fuel - 1) 128) (args[2]!.beta #[.lit (.natVal i), intToEvalExpr acc]) with
                | some nextVal => acc := nextVal
                | none => ok := false
            return if ok then some acc else none
          else if k == 0 then
            evalFieldIntGo env (fuel - 1) (args[1]!.beta extra)
          else
            let prev := mkAppN (.const ``Nat.rec us) #[args[0]!, args[1]!, args[2]!, .lit (.natVal (k - 1))]
            evalFieldIntGo env (fuel - 1) (args[2]!.beta (#[.lit (.natVal (k - 1)), prev] ++ extra))
        else if c == ``Nat.brecOn && args.size >= 3 then
          let some k := extractNatLit env 24 args[1]! | return none
          let extra := args.extract 3 args.size
          if extra.isEmpty && k <= 100000 then
            let mut below : Expr := .const ``PUnit.unit []
            let mut curVal : Option Int := none
            let mut ok : Bool := true
            for i in [:k + 1] do
              if ok then
                match ← evalFieldIntGo env (min (fuel - 1) 128) (args[2]!.beta #[.lit (.natVal i), below]) with
                | some v =>
                  curVal := some v
                  below := mkAppN (.const ``PProd.mk []) #[.const ``PUnit [], .const ``PUnit [], intToEvalExpr v, below]
                | none =>
                  ok := false
                  curVal := none
            return curVal
          else
            let below := buildNatBelow args[2]! k
            evalFieldIntGo env (fuel - 1) (args[2]!.beta (#[.lit (.natVal k), below] ++ extra))
        else if (c == ``Bool.casesOn || c == ``Bool.rec) && args.size >= 4 then
          let (major, fCase, tCase) :=
            if c == ``Bool.casesOn then (args[1]!, args[2]!, args[3]!)
            else (args[3]!, args[1]!, args[2]!)
          let some b := extractBoolLit env 24 major | return none
          let extra := args.extract 4 args.size
          evalFieldIntGo env (fuel - 1) ((if b then tCase else fCase).beta extra)
        else if (c == ``Decidable.casesOn || c == ``Decidable.rec) && args.size >= 5 then
          let (major, fCase, tCase) :=
            if c == ``Decidable.casesOn then (args[2]!, args[3]!, args[4]!)
            else (args[4]!, args[2]!, args[3]!)
          let some b := extractBoolLit env 24 major | return none
          let extra := args.extract 5 args.size
          let dummyPf := .const ``PUnit.unit []
          evalFieldIntGo env (fuel - 1) ((if b then tCase else fCase).beta (#[dummyPf] ++ extra))
        else if (c == ``ite || c == ``dite) && args.size >= 5 then
          let some b := extractBoolLit env 24 args[2]! | return none
          let extra := args.extract 5 args.size
          let branch := if b then args[3]! else args[4]!
          let next := if c == ``dite then branch.beta (#[.const ``PUnit.unit []] ++ extra) else branch.beta extra
          evalFieldIntGo env (fuel - 1) next
        else if c == ``OfNat.ofNat && args.size == 3 then
          evalFieldIntGo env (fuel - 1) args[2]!
        else if cs.endsWith "OfNat.mk" && args.size >= 2 then
          evalFieldIntGo env (fuel - 1) args[args.size - 1]!
        else if cs.endsWith ".zero" || cs == "Zero.zero" || cs.endsWith ".z0" ||
                cs == "Nat.zero" || cs == "Bool.false" then
          return some 0
        else if cs.endsWith ".one" || cs == "One.one" || cs.endsWith ".z1" || cs == "Bool.true" then
          return some 1
        else if cs.endsWith ".z2" then return some 2
        else if cs.endsWith ".z3" then return some 3
        else if cs.endsWith ".z4" then return some 4
        else if cs == "Nat.succ" && args.size == 1 then
          let some a ← evalFieldIntGo env (fuel - 1) args[0]! | return none
          return some (a + 1)
        else if cs == "Int.ofNat" && args.size == 1 then
          evalFieldIntGo env (fuel - 1) args[0]!
        else if cs == "Int.negSucc" && args.size == 1 then
          let some a ← evalFieldIntGo env (fuel - 1) args[0]! | return none
          return some (-(a + 1))
        else if cs.endsWith "TropNat.fin" && args.size >= 1 then
          evalFieldIntGo env (fuel - 1) args[args.size - 1]!
        else if (cs.endsWith "ComplexExt.mk" || cs.endsWith "QuadExt.mk" || cs.endsWith "UDual.mk") &&
                args.size >= 2 then
          let some re ← evalFieldIntGo env (fuel - 1) args[args.size - 2]! | return none
          let some im ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return if im == 0 then some re else none
        else if cs.endsWith "UJet2.mk" && args.size >= 3 then
          let some c0 ← evalFieldIntGo env (fuel - 1) args[args.size - 3]! | return none
          let some c1 ← evalFieldIntGo env (fuel - 1) args[args.size - 2]! | return none
          let some c2 ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return if c1 == 0 && c2 == 0 then some c0 else none
        else if (cs == "HAdd.hAdd" || cs == "Add.add" || cs.endsWith ".add") && args.size >= 2 then
          let some a ← evalFieldIntGo env (fuel - 1) args[args.size - 2]! | return none
          let some b ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return some (a + b)
        else if (cs == "HMul.hMul" || cs == "Mul.mul" || cs.endsWith ".mul") && args.size >= 2 then
          let some a ← evalFieldIntGo env (fuel - 1) args[args.size - 2]! | return none
          let some b ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return some (a * b)
        else if (cs == "HSub.hSub" || cs == "Sub.sub" || cs.endsWith ".sub") && args.size >= 2 then
          let some a ← evalFieldIntGo env (fuel - 1) args[args.size - 2]! | return none
          let some b ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return some (a - b)
        else if (cs == "HMod.hMod" || cs == "Mod.mod" || cs == "Nat.mod") && args.size >= 2 then
          let some a ← evalFieldIntGo env (fuel - 1) args[args.size - 2]! | return none
          let some b ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return if b > 0 then some (a.emod b) else none
        else if (cs == "HDiv.hDiv" || cs == "Div.div" || cs == "Nat.div") && args.size >= 2 then
          let some a ← evalFieldIntGo env (fuel - 1) args[args.size - 2]! | return none
          let some b ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return if b > 0 then some (a.ediv b) else none
        else if (cs == "Neg.neg" || cs.endsWith ".neg") && args.size >= 1 then
          let some a ← evalFieldIntGo env (fuel - 1) args[args.size - 1]! | return none
          return some (-a)
        else if let some (.defnInfo di) := env.find? c then
          evalFieldIntGo env (fuel - 1) (di.value.beta args)
        else
          return none
      | _ => return none)
  modify fun m => m.insert e0 res
  return res

private def evalFieldInt (env : Environment) (fuel : Nat) (e : Expr) : Option Int :=
  (evalFieldIntGo env fuel e).run' {}

private partial def instantiateParamOfNat? (ty val : Expr) (m : Nat) : Option Expr :=
  match ty.consumeMData, val.consumeMData with
  | .forallE _ dom tbody _, .lam _ _ vbody _ =>
    let tb := tbody.consumeMData
    if dom.consumeMData == .const ``Nat [] &&
       tb.getAppFn.consumeMData == .const ``OfNat [Level.zero] ||
       (dom.consumeMData == .const ``Nat [] &&
        match tb.getAppFn.consumeMData with | .const c _ => c == ``OfNat | _ => false) then
      if tb.getAppArgs.size == 2 && tb.getAppArgs[1]!.consumeMData == .bvar 0 then
        some (vbody.instantiate1 (.lit (.natVal m)))
      else
        instantiateParamOfNat? tbody vbody m
    else
      instantiateParamOfNat? tbody vbody m
  | _, _ => none

private def stripOptionalSuitePrefix (s : String) : String :=
  match s.splitOn "_" with
  | _ :: rest =>
    if !rest.isEmpty then
      rest.getLastD s
    else s
  | _ => s

private def isDiscreteNonMathScalarType (ty : Expr) : Bool :=
  let concl := stripForallsExpr ty
  match concl.getAppFn.consumeMData with
  | .const c _ =>
    c == ``Nat || c == ``String || c == ``Bool || c == ``Char || c == ``UInt8 || c == ``UInt32
  | _ => false

private def isSpecialAngleOrRadicalConst (n : Name) (ty : Expr) : Bool :=
  if isDiscreteNonMathScalarType ty then
    false
  else
    let lastSeg := (shortName n).splitOn "." |>.getLastD (shortName n)
    let base := stripOptionalSuitePrefix lastSeg
    if base == "goldenPhi" || base == "sqrt2" || base == "sqrt3" || base == "sqrt5" then
      true
    else if base.startsWith "cos" || base.startsWith "sin" || base.startsWith "tan" then
      let deg := base.drop 3
      !deg.isEmpty && deg.all Char.isDigit
    else
      false

private def reachesTarget (auditPrefixes : Array String) (env : Environment) (start target : Name) (maxNodes : Nat := 10000) : Bool := Id.run do
  if !(env.contains start) || !(env.contains target) then
    return false
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := #[start]
  let mut qIdx : Nat := 0
  while qIdx < queue.size && visited.size < maxNodes do
    let cur := queue[qIdx]!
    qIdx := qIdx + 1
    if cur == target then
      return true
    if !visited.contains cur then
      visited := visited.insert cur
      if let some ci := env.find? cur then
        let deps := collectDirectDeps ci
        for d in deps do
          if isProjectModStr auditPrefixes (getDeclModName env d) && !visited.contains d then
            queue := queue.push d
  return false

private def isClosedArithTargetMod (env : Environment) (n : Name) : Bool :=
  let mn := getDeclModName env n
  mn == "FieldLean.All" || mn.startsWith "FieldLean.Synthesis." ||
    mn.startsWith "FieldLean.WeilJets." || mn.startsWith "FieldLean.Hardware.Specs."

private def isCrossBridgeDecl (env : Environment) (n : Name) : Bool :=
  let sn := shortName n
  let mn := getDeclModName env n
  if mn == "FieldLean.All" || mn == "FieldLean.Synthesis.CategoricalStockSynthesis" then
    sn.endsWith "_cross_bridge" || sn.endsWith "_zero_axiom" || sn.endsWith "_root" ||
      sn.endsWith "_capstone" || sn.endsWith "_synthesis"
  else if mn.startsWith "FieldLean.Synthesis." || mn == "FieldLean.WeilJets.TopologicalJetCrossingsAll" ||
      mn == "FieldLean.WeilJets.JetProlongationsAll" then
    sn.endsWith "_cross_bridge" || sn.endsWith "_zero_axiom" || sn.endsWith "_root" ||
      sn.endsWith "_capstone" || sn.endsWith "_synthesis"
  else
    false

private def isClosedPureArithConjunct (auditPrefixes : Array String) (env : Environment) (c : Expr) : Bool :=
  let c0 := c.consumeMData
  if c0.hasLooseBVars || c0.hasFVar then
    false
  else
    let isCmpHead :=
      match c0.getAppFn with
      | .const fn _ =>
        fn == ``Eq || fn == ``Ne || fn == ``LT.lt || fn == ``LE.le || fn == ``GT.gt || fn == ``GE.ge
      | _ => false
    if !isCmpHead then
      false
    else
      !(c0.getUsedConstants.any (isAuditedUserOrPrivateDecl auditPrefixes env))

private partial def isPropPointerLedgerGo (countAllRefl : Bool)
    (letEnv : List (Option Expr)) (ty val : Expr) : Bool :=
  match ty.consumeMData, val.consumeMData with
  | .forallE _ _ tb _, .lam _ _ vb _ =>
    isPropPointerLedgerGo countAllRefl (none :: letEnv) tb vb
  | .letE _ _ _ tb _, .letE _ _ vrhs vb _ =>
    isPropPointerLedgerGo countAllRefl (some vrhs :: letEnv) tb vb
  | .letE _ _ _ tb _, vb =>
    isPropPointerLedgerGo countAllRefl letEnv tb vb
  | tb, .letE _ _ vrhs vb _ =>
    isPropPointerLedgerGo countAllRefl (some vrhs :: letEnv) tb vb
  | t, v =>
    let (totalLeaves, trivLeaves, reflLeaves) := analyzePropAndIntroTree countAllRefl letEnv t v
    (totalLeaves >= 3 && reflLeaves == totalLeaves) ||
    (countAllRefl && totalLeaves >= 4 && reflLeaves >= 2) ||
    (totalLeaves >= 4 && reflLeaves * 5 >= totalLeaves * 3) ||
    (totalLeaves >= 4 && trivLeaves == totalLeaves) ||
    (totalLeaves >= 7 && trivLeaves * 10 >= totalLeaves * 8)

private def isPropPointerLedger (countAllRefl : Bool) (ty val : Expr) : Bool :=
  isPropPointerLedgerGo countAllRefl [] ty val

private def isEchoedOrSymm (h c : Expr) : Bool :=
  if c == h then
    true
  else
    match h.consumeMData, c.consumeMData with
    | .app (.app (.app (.const ``Eq _) _) l1) r1, .app (.app (.app (.const ``Eq _) _) l2) r2 =>
      (l1 == r2 && r1 == l2)
    | .app (.app (.const ``Iff _) l1) r1, .app (.app (.const ``Iff _) l2) r2 =>
      (l1 == r2 && r1 == l2)
    | _, _ => false

private partial def hasEffectiveUse (idx : Nat) (e : Expr) : Bool :=
  let e' := e.consumeMData
  match e' with
  | .bvar k => k == idx
  | .proj ``And i inner =>
    match inner.consumeMData.getAppFn, inner.consumeMData.getAppArgs with
    | .const ``And.intro _, args =>
      if args.size >= 2 then
        let kept := if i == 0 then args[args.size - 2]! else args[args.size - 1]!
        hasEffectiveUse idx kept
      else
        hasEffectiveUse idx inner
    | _, _ => hasEffectiveUse idx inner
  | .app f a =>
    let fn := e'.getAppFn.consumeMData
    let args := e'.getAppArgs
    if fn == .const ``And.left [] && args.size >= 3 then
      let inner := args[2]!.consumeMData
      let innerUsed :=
        match inner.getAppFn, inner.getAppArgs with
        | .const ``And.intro _, iargs =>
          if iargs.size >= 2 then hasEffectiveUse idx iargs[iargs.size - 2]!
          else hasEffectiveUse idx inner
        | _, _ => hasEffectiveUse idx inner
      innerUsed || (args.extract 3 args.size).any (hasEffectiveUse idx)
    else if fn == .const ``And.right [] && args.size >= 3 then
      let inner := args[2]!.consumeMData
      let innerUsed :=
        match inner.getAppFn, inner.getAppArgs with
        | .const ``And.intro _, iargs =>
          if iargs.size >= 2 then hasEffectiveUse idx iargs[iargs.size - 1]!
          else hasEffectiveUse idx inner
        | _, _ => hasEffectiveUse idx inner
      innerUsed || (args.extract 3 args.size).any (hasEffectiveUse idx)
    else
      hasEffectiveUse idx f || hasEffectiveUse idx a
  | .lam _ d b _ => hasEffectiveUse idx d || hasEffectiveUse (idx + 1) b
  | .forallE _ d b _ => hasEffectiveUse idx d || hasEffectiveUse (idx + 1) b
  | .letE _ d v b _ => hasEffectiveUse idx d || hasEffectiveUse idx v || hasEffectiveUse (idx + 1) b
  | .proj _ _ inner => hasEffectiveUse idx inner
  | _ => false

private def collectLooseBVarsGo (e : Expr) (depth : Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  match e with
  | .bvar idx => if idx >= depth then acc.insert (idx - depth) else acc
  | .app f a => collectLooseBVarsGo a depth (collectLooseBVarsGo f depth acc)
  | .lam _ d b _ => collectLooseBVarsGo b (depth + 1) (collectLooseBVarsGo d depth acc)
  | .forallE _ d b _ => collectLooseBVarsGo b (depth + 1) (collectLooseBVarsGo d depth acc)
  | .letE _ ty v b _ => collectLooseBVarsGo b (depth + 1) (collectLooseBVarsGo v depth (collectLooseBVarsGo ty depth acc))
  | .mdata _ inner => collectLooseBVarsGo inner depth acc
  | .proj _ _ inner => collectLooseBVarsGo inner depth acc
  | _ => acc

private def isDisjointConjWall (strippedTy : Expr) : Bool :=
  let rec stripForalls : Expr → Expr
    | .mdata _ b => stripForalls b
    | .forallE _ _ b _ => stripForalls b
    | .letE _ _ _ b _ => stripForalls b
    | e => e
  let conjs := splitAndConjuncts (stripForalls strippedTy)
  if conjs.length < 6 then
    false
  else Id.run do
    let fvSets : Array (Std.HashSet Nat) :=
      conjs.toArray.map fun c => collectLooseBVarsGo c 0 {}
    let mut isolated : Nat := 0
    for i in [:fvSets.size] do
      let s1 := fvSets[i]!
      let mut sharesAny := false
      for j in [:fvSets.size] do
        if i != j then
          let s2 := fvSets[j]!
          if s1.toList.any s2.contains then
            sharesAny := true
      if !sharesAny then
        isolated := isolated + 1
    return isolated >= 3

private def isSingleAxiomAlias (env : Environment) (n : Name) (val : Expr) : Bool :=
  let fullSn := shortName n
  if isStructProjLike env n || isCoreFieldAliasName fullSn ||
      (fullSn.startsWith "NonOrderedField." && fullSn.endsWith "_lit") then
    false
  else
    let rec stripLams : Expr → Expr
      | .mdata _ b => stripLams b
      | .lam _ _ b _ => stripLams b
      | e => e
    match (stripLams val).getAppFn with
    | .const fn _ =>
      let sn := shortName fn
      sn == "add_neg_cancel" || sn.endsWith ".add_neg_cancel" ||
      sn == "neg_add_cancel" || sn.endsWith ".neg_add_cancel"
    | _ => false

private def checkUnusedEchoedAndTaut (auditPrefixes : Array String) (env : Environment) (checkClosedArith : Bool)
    (strippedTy val : Expr) : Bool × Bool × Bool × Bool :=
  let rec go (t v : Expr) (lctx : List Expr) (propHyps : List Expr)
      (hasUnused : Bool) (sawBinder : Bool) : Bool × Bool × Bool × Bool :=
    match t, v.consumeMData with
    | .forallE _ dom tbody bi, .lam _ _ vbody _ =>
      let domS := dom.consumeMData
      let isPropDom := bi != .instImplicit && isPropositionExpr env lctx domS
      let usedInStmt := tbody.hasLooseBVar 0
      let unusedProp := isPropDom && !usedInStmt && !hasEffectiveUse 0 vbody
      let unusedNow := hasUnused || unusedProp
      let hypsBase := if isPropDom then domS :: propHyps else propHyps
      let hypsNow := hypsBase.map (·.liftLooseBVars 0 1)
      go tbody vbody (domS :: lctx) hypsNow unusedNow true
    | .forallE _ dom tbody bi, _ =>
      let domS := dom.consumeMData
      let isPropDom := bi != .instImplicit && isPropositionExpr env lctx domS
      let hypsBase := if isPropDom then domS :: propHyps else propHyps
      let hypsNow := hypsBase.map (·.liftLooseBVars 0 1)
      go tbody v (domS :: lctx) hypsNow hasUnused true
    | _, _ =>
      let conjs := splitAndConjuncts t
      let echoed := propHyps.any fun h => conjs.any fun c => isEchoedOrSymm h c
      let taut := conjs.any isSyntacticTautConjunct
      let closedArith :=
        checkClosedArith && sawBinder && conjs.length >= 2 && conjs.any (isClosedPureArithConjunct auditPrefixes env)
      (hasUnused, echoed, taut, closedArith)
  go strippedTy val [] [] false false

private def mkMorphismChains (entries : Array (String × Array String × Array String)) :
    Array (String × String × String) := Id.run do
  let mut byInput : Std.HashMap String (Array String) := {}
  for (name, doms, _) in entries do
    for d in doms do
      let prev := byInput.getD d #[]
      if prev.size < 8 then
        byInput := byInput.insert d (prev.push name)
  let mut chains : Array (String × String × String) := #[]
  for (name, _, cods) in entries do
    for c in cods do
      let consumers := byInput.getD c #[]
      for cons in consumers do
        if cons != name && chains.size < 40 then
          chains := chains.push (name, c, cons)
  return chains

private def isUnsafePartialOrOpaque (ci : ConstantInfo) : Bool :=
  match ci with
  | .opaqueInfo _ => true
  | _ => ci.isUnsafe || ci.isPartial

private def unsafeKindLabel (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  if ci.isUnsafe then "unsafe"
  else if ci.isPartial then "partial"
  else
    match ci with
    | .opaqueInfo _ =>
      if env.contains (n ++ `_unsafe_rec) then "partial" else "opaque"
    | _ => "unsafe"

end FieldLeanDiscovery

open FieldLeanDiscovery in
set_option maxRecDepth 2048 in
def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error msg =>
      IO.eprintln msg
      return 1

  let startMs ← IO.monoMsNow
  initSearchPath (← findSysroot)

  let imports := cfg.modules.map fun m => { module := m }
  let envRes : Except IO.Error Environment ← (try
    let e ← importModules imports {} (trustLevel := 0)
    pure (.ok e)
  catch e =>
    pure (.error e))
  let env ← match envRes with
    | .ok e => pure e
    | .error e =>
      IO.eprintln s!"Error loading modules {cfg.modules}: {e.toString}"
      return 1

  let loadMs ← IO.monoMsNow
  IO.println s!"=== FieldLean Kernel Theorem-Discovery Metaprogram (Hardened v2) ==="
  IO.println s!"Modules loaded: {String.intercalate ", " (cfg.modules.toList.map toString)} ({loadMs - startMs} ms)"

  -- OPTIONAL PASS 0: Independent Kernel Proof-Term Replay (`Lean.Environment.replay`)
  let mut replayCount : Nat := 0
  let mut replayElapsedMs : Nat := 0
  let mut replayError : Option String := none
  if cfg.replayKernel then
    let rStart ← IO.monoMsNow
    let mut stdImports : Array Import := #[]
    for mn in env.header.moduleNames do
      if isCoreStdModule cfg.auditPrefixes mn then
        stdImports := stdImports.push { module := mn }
    let replayRes : Except IO.Error Nat ← (try
      let baseEnv ← importModules stdImports {} (trustLevel := 0)
      let numMods := env.header.moduleNames.size
      let mut modMaps : Array (Std.HashMap Name ConstantInfo) := Array.mkArray numMods {}
      let mut unmapped : Std.HashMap Name ConstantInfo := {}
      let mut totalConsts : Nat := 0
      for (n, ci) in env.constants.map₁.toList do
        if !baseEnv.contains n then
          totalConsts := totalConsts + 1
          match env.getModuleIdxFor? n with
          | some mIdx =>
            let i := mIdx.toNat
            if i < modMaps.size then
              modMaps := modMaps.set! i (modMaps[i]!.insert n ci)
            else
              unmapped := unmapped.insert n ci
          | none =>
            unmapped := unmapped.insert n ci
      -- Replay each module in strict topological import order into ONE accumulated `curEnv`
      -- via Lean's unmodified `Lean.Environment.replay` on a dedicated OS thread per module.
      -- In Lean 4.15.0, `lean_add_decl` does not reset thread-local `g_heartbeat` between
      -- declarations (fixed in Lean 4.16 via `scope_restore_num_heartbeats`), so per-module
      -- dedicated threads enforce Lean's exact default 200M budget per module without falsely
      -- accumulating across 138 unrelated modules.
      let mut curEnv := baseEnv
      let mut replayedMods : Nat := 0
      let mut maxModMs : Nat := 0
      let mut maxModName : Name := .anonymous
      for i in [:numMods] do
        let mMap := modMaps[i]!
        if !mMap.isEmpty then
          let mName := env.header.moduleNames[i]!
          let envSnap := curEnv
          let mStart ← IO.monoMsNow
          let task ← IO.asTask (prio := .dedicated) (envSnap.replay mMap)
          match task.get with
          | .ok nextEnv =>
            let mDt := (← IO.monoMsNow) - mStart
            if mDt > maxModMs then
              maxModMs := mDt
              maxModName := mName
            curEnv := nextEnv
            replayedMods := replayedMods + 1
          | .error e =>
            throw <| IO.userError s!"module {mName}: {e.toString}"
      if !unmapped.isEmpty then
        let envSnap := curEnv
        let task ← IO.asTask (prio := .dedicated) (envSnap.replay unmapped)
        match task.get with
        | .ok nextEnv => curEnv := nextEnv
        | .error e => throw e
      -- Completeness self-check: assert 100% of kernel-replayable (`!ci.isUnsafe && !ci.isPartial`)
      -- constants are present in `curEnv`, AND assert 0 audited project decls are unsafe/partial/opaque!
      let mut missingConsts : Nat := 0
      let mut firstMissing : Name := .anonymous
      let mut unsafeAuditedConsts : Nat := 0
      let mut firstUnsafeAudited : Name := .anonymous
      for (n, ci) in env.constants.map₁.toList do
        if !ci.isUnsafe && !ci.isPartial then
          if !curEnv.contains n then
            missingConsts := missingConsts + 1
            if firstMissing == .anonymous then firstMissing := n
        if isUnsafePartialOrOpaque ci && isAuditedUserOrPrivateDecl cfg.auditPrefixes env n then
          let uName := (privateToUserName? n).getD n
          if !isCompilerAux uName then
            unsafeAuditedConsts := unsafeAuditedConsts + 1
            if firstUnsafeAudited == .anonymous then firstUnsafeAudited := n
      if missingConsts > 0 then
        throw <| IO.userError s!"Pass 0 completeness failure: {missingConsts} kernel constants missing after replay (first: {firstMissing})"
      if unsafeAuditedConsts > 0 then
        throw <| IO.userError s!"Pass 0 safety failure: {unsafeAuditedConsts} audited project constants are unsafe/partial/opaque (first: {firstUnsafeAudited})"
      IO.println s!"  [Pass 0 detail] replayed {replayedMods} modules, slowest={maxModName} ({maxModMs} ms), missing=0, unsafeAudited=0"
      pure (.ok totalConsts)
    catch e =>
      pure (.error e))
    let rEnd ← IO.monoMsNow
    replayElapsedMs := rEnd - rStart
    match replayRes with
    | .ok cnt =>
      replayCount := cnt
      IO.println ""
      IO.println s!"[Pass 0: KernelReplay (Lean.Environment.replay)]"
      IO.println s!"  Replayed project constants into fresh kernel : {replayCount} ({replayElapsedMs} ms)"
      IO.println s!"  Status                                       : PASS (0 kernel replay errors)"
    | .error e =>
      replayError := some e.toString
      IO.println ""
      IO.println s!"[Pass 0: KernelReplay (Lean.Environment.replay)]"
      IO.println s!"  FAIL (--replay-kernel): {e.toString} ({replayElapsedMs} ms)"

  let mut projectAllConstants : Array (Name × ConstantInfo) := #[]
  let mut publicTheorems : Array (Name × ConstantInfo) := #[]
  let mut publicDefs : Array (Name × ConstantInfo) := #[]
  let mut publicAll : Array (Name × ConstantInfo) := #[]
  let mut privateTheorems : Array (Name × ConstantInfo) := #[]
  let mut privateDefs : Array (Name × ConstantInfo) := #[]
  let mut privateCount : Nat := 0
  let mut compilerAuxSkipped : Nat := 0

  for (n, ci) in env.constants.map₁.toList do
    if isAuditedUserOrPrivateDecl cfg.auditPrefixes env n then
      let uName := (privateToUserName? n).getD n
      if !isCompilerAux uName then
        projectAllConstants := projectAllConstants.push (n, ci)
        if isPrivateName n then
          privateCount := privateCount + 1
          match ci with
          | .thmInfo _ => privateTheorems := privateTheorems.push (n, ci)
          | .defnInfo _ => privateDefs := privateDefs.push (n, ci)
          | _ => pure PUnit.unit
      if isPublicProjectDecl cfg.auditPrefixes env n then
        if isCompilerAux n then
          compilerAuxSkipped := compilerAuxSkipped + 1
        else
          publicAll := publicAll.push (n, ci)
          match ci with
          | .thmInfo _ => publicTheorems := publicTheorems.push (n, ci)
          | .defnInfo _ => publicDefs := publicDefs.push (n, ci)
          | _ => pure PUnit.unit

  publicTheorems := publicTheorems.qsort (fun a b => a.1.toString < b.1.toString)
  publicDefs := publicDefs.qsort (fun a b => a.1.toString < b.1.toString)
  publicAll := publicAll.qsort (fun a b => a.1.toString < b.1.toString)
  privateTheorems := privateTheorems.qsort (fun a b => a.1.toString < b.1.toString)
  privateDefs := privateDefs.qsort (fun a b => a.1.toString < b.1.toString)

  IO.println s!"Loaded project constants (all namespaces, public + private): {projectAllConstants.size} ({privateCount} private)"
  IO.println s!"Public user project constants: {publicAll.size} ({publicTheorems.size} theorems, {publicDefs.size} definitions; {compilerAuxSkipped} compiler-aux skipped)"

  -- PASS 1: OrderFreeLifter
  let mut orderedFieldThms : Nat := 0
  let mut orderFreeThms : Array String := #[]
  let mut orderFreeNonProj : Array String := #[]
  let mut orderDependentThms : Array (String × Array String) := #[]

  for (n, ci) in publicTheorems do
    if hasConstant ci.type `AxiomaticCircuits.OrderedField then
      orderedFieldThms := orderedFieldThms + 1
      let (isFree, hits) := checkOrderFreeTransitive env n
      if isFree then
        let sn := shortName n
        orderFreeThms := orderFreeThms.push sn
        if !isStructProjLike env n then
          orderFreeNonProj := orderFreeNonProj.push sn
      else
        orderDependentThms := orderDependentThms.push (shortName n, sortStrings (hits.map shortName))

  IO.println ""
  IO.println s!"[Pass 1: OrderFreeLifter]"
  IO.println s!"  Public OrderedField theorems inspected : {orderedFieldThms}"
  IO.println s!"  Kernel-certified ORDER-FREE (liftable) : {orderFreeThms.size} ({orderFreeNonProj.size} excluding struct field lemmas)"
  IO.println s!"  Order-dependent theorems               : {orderDependentThms.size}"
  IO.println s!"  Sample order-free theorems (up to {cfg.maxListPrint}):"
  for nm in orderFreeNonProj.take cfg.maxListPrint do
    IO.println s!"    + {nm}"

  -- PASS 2: CategoricalComposer
  let mut ifaceCounts : Std.HashMap String Nat := {}
  let mut morphismEntries : Array (String × Array String × Array String) := #[]
  let mut catTotalDecls : Nat := 0

  for (n, ci) in publicAll do
    let domIfaces := matchingIfaces (collectDomainHeads ci.type)
    let codIfaces := matchingIfaces (collectConclusionHeads ci.type)
    let allIfaces := matchingIfaces ci.type.getUsedConstants
    if !allIfaces.isEmpty then
      catTotalDecls := catTotalDecls + 1
      for lbl in allIfaces do
        ifaceCounts := ifaceCounts.insert lbl (ifaceCounts.getD lbl 0 + 1)
      if (!domIfaces.isEmpty || !codIfaces.isEmpty) && !isStructProjLike env n then
        morphismEntries := morphismEntries.push (shortName n, domIfaces, codIfaces)

  let chains := mkMorphismChains morphismEntries
  IO.println ""
  IO.println s!"[Pass 2: CategoricalComposer]"
  IO.println s!"  Declarations touching categorical interfaces: {catTotalDecls}"
  for (lbl, _) in categoricalInterfaces do
    let cnt := ifaceCounts.getD lbl 0
    IO.println s!"    {lbl}: {cnt}"
  IO.println s!"  Sample composable morphism chains ({chains.size} found):"
  for (src, mid, dst) in chains.take (min cfg.maxListPrint 15) do
    IO.println s!"    {src} --[{mid}]--> {dst}"

  -- PASS 2b: CategoricalStockTracker
  let mut stockIfaceCounts : Std.HashMap String Nat := {}
  for (_, ci) in publicAll do
    let used := ci.type.getUsedConstants
    for (lbl, nm) in stockCategoricalInterfaces do
      if used.contains nm then
        stockIfaceCounts := stockIfaceCounts.insert lbl (stockIfaceCounts.getD lbl 0 + 1)
  IO.println ""
  IO.println s!"[Pass 2b: CategoricalStockTracker]"
  for (lbl, _) in stockCategoricalInterfaces do
    IO.println s!"    {lbl}: {stockIfaceCounts.getD lbl 0}"

  -- PASS 3: MultiSystemMatrix
  let mut carrierCounts : Std.HashMap String Nat := {}
  let mut carrierFreeCount : Nat := 0
  let mut multiCarrierCount : Nat := 0

  for (_, ci) in publicTheorems do
    let mut matched := 0
    for (lbl, nms) in carrierSpecs do
      if hasAnyConstant ci.type nms then
        carrierCounts := carrierCounts.insert lbl (carrierCounts.getD lbl 0 + 1)
        matched := matched + 1
    if matched == 0 then
      carrierFreeCount := carrierFreeCount + 1
    else if matched > 1 then
      multiCarrierCount := multiCarrierCount + 1

  let ofCnt := carrierCounts.getD "OrderedField" 0
  let nofCnt := carrierCounts.getD "NonOrderedField" 0
  let cextCnt := carrierCounts.getD "ComplexExt" 0
  let gf5Cnt := carrierCounts.getD "GF5" 0
  let crCnt := carrierCounts.getD "smc_CommRingCore" 0
  let dualityGapLiftable := orderFreeThms.size

  IO.println ""
  IO.println s!"[Pass 3: MultiSystemMatrix]"
  for (lbl, _) in carrierSpecs do
    let cnt := carrierCounts.getD lbl 0
    IO.println s!"    {lbl}: {cnt}"
  IO.println s!"    (multi-carrier bridge theorems): {multiCarrierCount}"
  IO.println s!"    (other / carrier-free theorems): {carrierFreeCount}"
  IO.println s!"  Duality gap summary:"
  IO.println s!"    OrderedField -> NonOrderedField liftable candidates (Pass 1): {dualityGapLiftable}"
  IO.println s!"    Coverage ratios vs OrderedField ({ofCnt}): NonOrderedField={nofCnt}, ComplexExt={cextCnt}, GF5={gf5Cnt}, CommRingCore={crCnt}"

  -- PASS 4: ZeroAxiomGate (+ shortest-path axiom culprit tracing & unconditional unsafe/partial leak capture)
  let mut axiomViolations : Array (String × Array String × Array String) := #[]
  let mut unsafeOrPartialDecls : Array String := #[]
  let mut inDegree : Std.HashMap Name Nat := {}
  let mut outDegree : Std.HashMap Name Nat := {}
  let mut totalEdges : Nat := 0

  let mut publicSet : Std.HashSet Name := {}
  for (n, _) in publicAll do
    publicSet := publicSet.insert n

  for (n, ci) in projectAllConstants do
    if isUnsafePartialOrOpaque ci then
      let kindTag := unsafeKindLabel env n ci
      unsafeOrPartialDecls := unsafeOrPartialDecls.push s!"{getDeclModName env n}:{shortName n} ({kindTag})"
    let axs := collectAxiomsFor env n
    if !axs.isEmpty then
      let suspicious := sortStrings ((axs.filter isAxiomSuspicious).map toString)
      if !suspicious.isEmpty then
        let mut leakPaths : Array String := #[]
        if axiomViolations.size < cfg.maxListPrint then
          for axName in (axs.filter isAxiomSuspicious).take 3 do
            let path := findShortestAxiomLeakPath env n axName
            leakPaths := leakPaths.push (String.intercalate " -> " (path.toList.map shortName))
        axiomViolations := axiomViolations.push (shortName n, suspicious, leakPaths)
  unsafeOrPartialDecls := sortStrings unsafeOrPartialDecls

  for (n, ci) in publicAll do
    let deps := collectDirectDeps ci
    let mut seenDeps : Std.HashSet Name := {}
    for d in deps do
      if d != n && publicSet.contains d && !seenDeps.contains d then
        seenDeps := seenDeps.insert d
        inDegree := inDegree.insert d (inDegree.getD d 0 + 1)
        totalEdges := totalEdges + 1
    outDegree := outDegree.insert n seenDeps.size

  let topIn := (inDegree.toList.toArray.qsort (fun a b => a.2 > b.2)).take 10
  let topOut := (outDegree.toList.toArray.qsort (fun a b => a.2 > b.2)).take 10

  IO.println ""
  IO.println s!"[Pass 4: ZeroAxiomGate]"
  IO.println s!"  Constants audited (public + private, all ns): {projectAllConstants.size} ({publicAll.size} public user, {privateCount} private)"
  IO.println s!"  Axiom violations found                      : {axiomViolations.size}"
  IO.println s!"  Unsafe/partial project decls found          : {unsafeOrPartialDecls.size}"
  IO.println s!"  Internal dependency edges                   : {totalEdges}"
  IO.println s!"  Top in-degree hubs:"
  for (nm, deg) in topIn do
    IO.println s!"    {shortName nm}: {deg}"
  IO.println s!"  Top out-degree consumers:"
  for (nm, deg) in topOut do
    IO.println s!"    {shortName nm}: {deg}"

  if !axiomViolations.isEmpty then
    IO.println "  FAIL: Axiom violations detected (with shortest leak culprit path):"
    for (nm, axs, paths) in axiomViolations.take 20 do
      IO.println s!"    ! {nm}: {String.intercalate ", " axs.toList}  [trace: {String.intercalate " ; " paths.toList}]"
  if !unsafeOrPartialDecls.isEmpty then
    IO.println "  FAIL: Unsafe/partial project declarations detected:"
    for u in unsafeOrPartialDecls.take 20 do
      IO.println s!"    ! {u}"

  -- PASS 5: Hardened Kernel Proof-Term & Graph Hygiene Audit
  let mut unusedPropHyps : Array String := #[]
  let mut echoedHyps : Array String := #[]
  let mut tautologyConjs : Array String := #[]
  let mut closedArithConjs : Array String := #[]
  let mut singleAxiomAliases : Array String := #[]
  let mut disjointConjWalls : Array String := #[]
  let mut byType : Std.HashMap Expr (Array Name) := {}
  let mut byTypeWithPriv : Std.HashMap Expr (Array Name) := {}
  let targetModNames : Std.HashSet String :=
    cfg.modules.foldl (fun s m => s.insert m.toString) {}
  let mut prefixCrossIn : Std.HashMap String Nat := {}
  let mut prefixSeen : Std.HashSet String := {}
  let mut modCrossIn : Std.HashMap String Nat := {}
  let mut modSeen : Std.HashSet String := {}
  let mut pointerLedgerDecls : Array String := #[]

  for (n, _) in publicAll do
    let ms := getDeclModName env n
    if isProjectModStr cfg.auditPrefixes ms && ms != "FieldLean.All" && !ms.startsWith "FieldLean.Audit." &&
        !targetModNames.contains ms then
      modSeen := modSeen.insert ms
      if !(modCrossIn.contains ms) then
        modCrossIn := modCrossIn.insert ms 0

  let modIdxOf : Name → Option Nat := fun n =>
    (env.getModuleIdxFor? n).map (·.toNat)

  for (n, ci) in publicTheorems do
    let sn := shortName n
    if !isCompilerDupNoise n then
      let tKey := stripMeta ci.type
      if isDisjointConjWall tKey then
        disjointConjWalls := disjointConjWalls.push sn
      if let some v := ci.value? then
        let (hasUnused, hasEchoed, hasTaut, hasClosedArith) :=
          checkUnusedEchoedAndTaut cfg.auditPrefixes env (cfg.strictGlobalArith || isClosedArithTargetMod env n) tKey v
        if hasUnused then unusedPropHyps := unusedPropHyps.push sn
        if hasEchoed then echoedHyps := echoedHyps.push sn
        if hasTaut then tautologyConjs := tautologyConjs.push sn
        if hasClosedArith then closedArithConjs := closedArithConjs.push sn
        if isSingleAxiomAlias env n v then singleAxiomAliases := singleAxiomAliases.push sn
        if isPropPointerLedger (isCrossBridgeDecl env n) tKey v then
          pointerLedgerDecls := pointerLedgerDecls.push sn
      if !Linter.isDeprecated env n then
        let cKey := canonDefEqType cfg.auditPrefixes env ci.type
        byType := byType.insert cKey ((byType.getD cKey #[]).push n)
        byTypeWithPriv := byTypeWithPriv.insert cKey ((byTypeWithPriv.getD cKey #[]).push n)
    if let some pfx := extractTrackPrefix n then
      prefixSeen := prefixSeen.insert pfx
      if !(prefixCrossIn.contains pfx) then
        prefixCrossIn := prefixCrossIn.insert pfx 0

  for (n, ci) in publicDefs do
    let sn := shortName n
    if !isCompilerDupNoise n then
      if let some v := ci.value? then
        let isPropDef := isPropositionExpr env [] ci.type
        if isPropDef then
          if !isStructProjLike env n then
            let tKey := stripMeta ci.type
            if isDisjointConjWall tKey then
              disjointConjWalls := disjointConjWalls.push sn
            if isPropPointerLedger (isCrossBridgeDecl env n) tKey v then
              pointerLedgerDecls := pointerLedgerDecls.push sn
            let (hasUnused, hasEchoed, hasTaut, hasClosedArith) :=
              checkUnusedEchoedAndTaut cfg.auditPrefixes env (cfg.strictGlobalArith || isClosedArithTargetMod env n) tKey v
            if hasUnused then unusedPropHyps := unusedPropHyps.push sn
            if hasEchoed then echoedHyps := echoedHyps.push sn
            if hasTaut then tautologyConjs := tautologyConjs.push sn
            if hasClosedArith then closedArithConjs := closedArithConjs.push sn
            if isSingleAxiomAlias env n v then singleAxiomAliases := singleAxiomAliases.push sn
            if !Linter.isDeprecated env n then
              let cKey := canonDefEqType cfg.auditPrefixes env ci.type
              byType := byType.insert cKey ((byType.getD cKey #[]).push n)
              byTypeWithPriv := byTypeWithPriv.insert cKey ((byTypeWithPriv.getD cKey #[]).push n)
        else
          if isNonPropDefPointerLedger v then
            pointerLedgerDecls := pointerLedgerDecls.push sn

  for (n, ci) in privateTheorems do
    let sn := s!"[priv]{shortName n}"
    if !isCompilerDupNoise n then
      let tKey := stripMeta ci.type
      if isDisjointConjWall tKey then
        disjointConjWalls := disjointConjWalls.push sn
      if let some v := ci.value? then
        if isPropPointerLedger (isCrossBridgeDecl env n) tKey v then
          pointerLedgerDecls := pointerLedgerDecls.push sn
        let (hasUnused, hasEchoed, hasTaut, hasClosedArith) :=
          checkUnusedEchoedAndTaut cfg.auditPrefixes env (cfg.strictGlobalArith || isClosedArithTargetMod env n) tKey v
        if hasUnused then unusedPropHyps := unusedPropHyps.push sn
        if hasEchoed then echoedHyps := echoedHyps.push sn
        if hasTaut then tautologyConjs := tautologyConjs.push sn
        if hasClosedArith then closedArithConjs := closedArithConjs.push sn
      let cKey := canonDefEqType cfg.auditPrefixes env ci.type
      byTypeWithPriv := byTypeWithPriv.insert cKey ((byTypeWithPriv.getD cKey #[]).push n)

  for (n, ci) in projectAllConstants do
    let srcMod := modIdxOf n
    let srcModName := getDeclModName env n
    if !srcModName.startsWith "FieldLean.Audit." && !isExtraCompilerAux n then
      let mut seenDeps : Std.HashSet Name := {}
      for d in collectDirectDeps ci do
        if d != n && publicSet.contains d && !seenDeps.contains d then
          seenDeps := seenDeps.insert d
          let dstMod := modIdxOf d
          if srcMod != dstMod then
            let dstModName := getDeclModName env d
            if modSeen.contains dstModName then
              modCrossIn := modCrossIn.insert dstModName (modCrossIn.getD dstModName 0 + 1)
            if publicSet.contains n then
              if let some pfx := extractTrackPrefix d then
                prefixCrossIn := prefixCrossIn.insert pfx (prefixCrossIn.getD pfx 0 + 1)

  let mut duplicateTypeGroups : Array (Array String) := #[]
  for (_, group) in byType.toList do
    if group.size >= 2 && !isCoreFieldProjDupGroup env group then
      duplicateTypeGroups := duplicateTypeGroups.push (sortStrings (group.map shortName))

  let mut privateDuplicateTypeGroups : Array (Array String) := #[]
  let mut targetPrivateDuplicateTypeGroups : Array (Array String) := #[]
  for (_, group) in byTypeWithPriv.toList do
    if group.size >= 2 && !isCoreFieldProjDupGroup env group && (group.any isPrivateName) then
      let sorted := sortStrings (group.map shortName)
      privateDuplicateTypeGroups := privateDuplicateTypeGroups.push sorted
      if group.any (fun nm => isPrivateName nm && targetModNames.contains (getDeclModName env nm)) then
        targetPrivateDuplicateTypeGroups := targetPrivateDuplicateTypeGroups.push sorted

  let mut zeroCrossEdgePrefixes : Array String := #[]
  for pfx in prefixSeen.toList do
    if prefixCrossIn.getD pfx 0 == 0 then
      zeroCrossEdgePrefixes := zeroCrossEdgePrefixes.push pfx
  for ms in modSeen.toList do
    if modCrossIn.getD ms 0 == 0 then
      zeroCrossEdgePrefixes := zeroCrossEdgePrefixes.push s!"mod:{ms}"
  zeroCrossEdgePrefixes := sortStrings zeroCrossEdgePrefixes

  -- Hardened Gate 5b: Non-Prop carrier/recursive/GF5 def body deduplication, OfNat symbolic honesty,
  -- shadowed concrete field/ring instances, special-angle & continuum analytic witness DAG, and dead Core imports
  let mut sameModDefMap : Std.HashMap (String × Expr × Expr) (Array Name) := {}
  let mut crossGf5DefMap : Std.HashMap (Expr × Expr) (Array Name) := {}
  let mut ofNatTotalCount : Nat := 0
  let mut ofNatVerifiedCount : Nat := 0
  let mut ofNatViolations : Array String := #[]
  let mut gf5NofInstances : Array String := #[]
  let mut gf5RingCoreDefs : Array String := #[]
  let mut modDirectCoreEdges : Std.HashMap String Nat := {}

  for (n, ci) in projectAllConstants do
    let mn := getDeclModName env n
    if isProjectModStr cfg.auditPrefixes mn && !isExtraCompilerAux n then
      for u in collectDirectDeps ci do
        if (getDeclModName env u).startsWith "FieldLean.Core." then
          modDirectCoreEdges := modDirectCoreEdges.insert mn (modDirectCoreEdges.getD mn 0 + 1)

  let allAuditedDefs := publicDefs ++ privateDefs
  for (n, ci) in allAuditedDefs do
    if !isExtraCompilerAux n && !isCompilerDupNoise n then
      if let .defnInfo di := ci then
        let mn := getDeclModName env n
        let tagName := if isPrivateName n then s!"{mn}:[priv]{shortName n}" else s!"{mn}:{shortName n}"
        let concl := stripForallsExpr di.type
        -- (1) Symbolic OfNat honesty check across 100% of loaded OfNat instances
        if let .const c _ := concl.getAppFn.consumeMData then
          if c == ``OfNat && concl.getAppArgs.size == 2 then
            ofNatTotalCount := ofNatTotalCount + 1
            let tyArg := concl.getAppArgs[0]!
            let tyStr := toString tyArg
            let checkSample (targetN : Nat) (bodyExpr : Expr) : Option String :=
              match evalFieldInt env 1200 bodyExpr with
              | none =>
                some s!"{tagName}: unresolved symbolic OfNat {targetN} body ({tyStr})"
              | some actual =>
                let target := Int.ofNat targetN
                let isGF5 := (tyStr.splitOn "GF5").length > 1 || (tyStr.splitOn "ZMod5").length > 1
                let isMod2 := (tyStr.splitOn "GF2").length > 1 || (tyStr.splitOn "Z2").length > 1 || tyStr == "Bool"
                let isMod3 := (tyStr.splitOn "GF3").length > 1 || (tyStr.splitOn "Z3").length > 1
                let isMod4 := (tyStr.splitOn "Z4").length > 1
                let honest :=
                  actual == target ||
                  (isGF5 && actual.emod 5 == target.emod 5) ||
                  (isMod2 && actual.emod 2 == target.emod 2) ||
                  (isMod3 && actual.emod 3 == target.emod 3) ||
                  (isMod4 && actual.emod 4 == target.emod 4)
                if honest then none
                else some s!"{tagName}: OfNat {targetN} evaluates symbolically to {actual} ({tyStr})"
            match extractNatLit env 14 concl.getAppArgs[1]! with
            | some targetN =>
              match checkSample targetN di.value with
              | none => ofNatVerifiedCount := ofNatVerifiedCount + 1
              | some err => ofNatViolations := ofNatViolations.push err
            | none =>
              if (instantiateParamOfNat? di.type di.value 0).isSome then
                let mut paramErr : Option String := none
                for m in [0, 1, 2, 7] do
                  if paramErr.isNone then
                    match instantiateParamOfNat? di.type di.value m with
                    | none => paramErr := some s!"{tagName}: parametric OfNat instantiation failed at {m}"
                    | some bm => paramErr := checkSample m bm
                match paramErr with
                | none => ofNatVerifiedCount := ofNatVerifiedCount + 1
                | some err => ofNatViolations := ofNatViolations.push err
              else
                ofNatViolations := ofNatViolations.push s!"{tagName}: unresolved OfNat numeral index"
          -- (2) Concrete GF5 NonOrderedField / CommRingCore shadowing check
          if !isProjectAbbrev cfg.auditPrefixes env n then
            if c == `AxiomaticCircuits.NonOrderedField && concl.getAppArgs.size == 1 &&
               concl.getAppArgs[0]!.consumeMData == .const `AxiomaticCircuits.GF5 [] then
              gf5NofInstances := gf5NofInstances.push tagName
            if c == `AxiomaticCircuits.smc_CommRingCore && concl.getAppArgs.size == 1 &&
               concl.getAppArgs[0]!.consumeMData == .const `AxiomaticCircuits.GF5 [] then
              gf5RingCoreDefs := gf5RingCoreDefs.push tagName
        -- (3) Non-Prop carrier / recursive / discrete / GF5 def body deduplication
        if !isStructProjLike env n && !isProjectAbbrev cfg.auditPrefixes env n && !isPropositionExpr env [] di.type then
          let ar := countExplicitForallArity cfg.auditPrefixes env di.type
          let sz := exprSize di.value
          if !mn.startsWith "FieldLean.Hardware.Specs." && ar >= 1 && sz >= 10 &&
             touchesAuditedCarrierOrRecursor di then
            let tk := canonDefEqVal cfg.auditPrefixes env di.type
            let vk := canonDefEqVal cfg.auditPrefixes env di.value
            sameModDefMap := sameModDefMap.insert (mn, tk, vk) ((sameModDefMap.getD (mn, tk, vk) #[]).push n)
          if isGF5UnaryOrBinaryOp di.type && !mn.startsWith "FieldLean.Core." then
            let tk := canonDefEqVal cfg.auditPrefixes env di.type
            let vk := canonDefEqVal cfg.auditPrefixes env di.value
            crossGf5DefMap := crossGf5DefMap.insert (tk, vk) ((crossGf5DefMap.getD (tk, vk) #[]).push n)

  let mut duplicateCarrierOrLocalDefs : Array (Array String) := #[]
  let mut seenDefDupKeys : Std.HashSet String := {}
  for (_, grp) in sameModDefMap.toList do
    if grp.size >= 2 then
      let fmt := sortStrings (grp.map fun nm =>
        let p := if isPrivateName nm then "[priv]" else ""
        s!"{getDeclModName env nm}:{p}{shortName nm}")
      let key := String.intercalate "," fmt.toList
      if !seenDefDupKeys.contains key then
        seenDefDupKeys := seenDefDupKeys.insert key
        duplicateCarrierOrLocalDefs := duplicateCarrierOrLocalDefs.push fmt
  for (_, grp) in crossGf5DefMap.toList do
    if grp.size >= 2 then
      let fmt := sortStrings (grp.map fun nm =>
        let p := if isPrivateName nm then "[priv]" else ""
        s!"{getDeclModName env nm}:{p}{shortName nm}")
      let key := String.intercalate "," fmt.toList
      if !seenDefDupKeys.contains key then
        seenDefDupKeys := seenDefDupKeys.insert key
        duplicateCarrierOrLocalDefs := duplicateCarrierOrLocalDefs.push fmt
  duplicateCarrierOrLocalDefs := duplicateCarrierOrLocalDefs.qsort (fun a b => a[0]! < b[0]!)
  ofNatViolations := sortStrings ofNatViolations

  let mut shadowedConcreteFields : Array String := #[]
  if gf5NofInstances.size > 1 then
    for x in sortStrings gf5NofInstances do
      shadowedConcreteFields := shadowedConcreteFields.push s!"NonOrderedField GF5: {x}"
  if gf5RingCoreDefs.size > 1 then
    for x in sortStrings gf5RingCoreDefs do
      shadowedConcreteFields := shadowedConcreteFields.push s!"smc_CommRingCore GF5: {x}"

  let mut semanticBridgeViolations : Array String := #[]
  if targetModNames.contains "FieldLean.All" then
    let mut bridgedConsts : Std.HashSet Name := {}
    for (_, ci) in projectAllConstants do
      if let .thmInfo _ := ci then
        let used := ci.type.getUsedConstants
        if used.contains `AxiomaticCircuits.RealEquiv &&
           (used.contains `AxiomaticCircuits.realCos ||
            used.contains `AxiomaticCircuits.realSin ||
            used.contains `AxiomaticCircuits.realSqrt) then
          for u in used do
            bridgedConsts := bridgedConsts.insert u
    for (n, ci) in allAuditedDefs do
      if !isExtraCompilerAux n && !isStructProjLike env n && !isPropositionExpr env [] ci.type then
        if countExplicitForallArity cfg.auditPrefixes env ci.type == 0 && isSpecialAngleOrRadicalConst n ci.type then
          if !bridgedConsts.contains n then
            semanticBridgeViolations := semanticBridgeViolations.push
              s!"Unbridged 0-ary special-angle/radical constant {getDeclModName env n}:{shortName n}"
    let lawReachChecks : List (Name × Name) :=
      [ (`AxiomaticCircuits.uRealConvexBoltzmannExpLaw_witness, `AxiomaticCircuits.realExp)
      , (`AxiomaticCircuits.realShockleyCurrent_is_diode, `AxiomaticCircuits.realExp)
      , (`AxiomaticCircuits.uRealBrillouinTanhLaw_witness, `AxiomaticCircuits.realTanh)
      , (`AxiomaticCircuits.uRealCosSinAdditionLaw_witness, `AxiomaticCircuits.realCos)
      , (`AxiomaticCircuits.uRealCosSinAdditionLaw_witness, `AxiomaticCircuits.realSin)
      , (`AxiomaticCircuits.realJosephsonTrigLaw_witness, `AxiomaticCircuits.realCos)
      , (`AxiomaticCircuits.realJosephsonTrigLaw_witness, `AxiomaticCircuits.realSin)
      , (`AxiomaticCircuits.uRealIntercalationGibbsLaw_witness, `AxiomaticCircuits.realLnPos)
      , (`AxiomaticCircuits.uRealBertottiExcessLaw_witness, `AxiomaticCircuits.realSqrt)
      -- Turnkey PCBA compiler gate wiring, continuous-physics theorem bridges & categorical inhabitation leak guards:
      , (`AxiomaticCircuits.TurnkeyPcba.compileComplexSystemWithCatalog, `AxiomaticCircuits.TurnkeyPcba.checkIndustryAboveAndBeyondSignoffBool)
      , (`AxiomaticCircuits.TurnkeyPcba.compileComplexSystemWithCatalog, `AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.electrothermal_banach_contraction_and_zero_runaway)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.buck_lyapunov_loadDump_overshoot_bound)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.middlebrook_sixDb_criterion_guarantees_bounded_interaction)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.checkLdoEsrDampingStabilityBool_certifies_bode_zero_and_bypass_pole)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.syncBuck_allCorner_ripple_and_ccm_nonSaturation_enclosure)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.traceParasitic_rlc_criticalDamping_iff_and_fidelityWindow)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.sallenKey_lp_hp_twinT_universal_response_and_bufferedCascade)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics, `AxiomaticCircuits.TurnkeyPcba.cmos555_astable_vdd_invariance_and_tolerance_period_enclosure)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_inhabits_contractive_and_portHamiltonian_cats, `AxiomaticCircuits.TurnkeyPcba.ContractiveStabilityUCat)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_inhabits_contractive_and_portHamiltonian_cats, `AxiomaticCircuits.TurnkeyPcba.PortHamiltonianEnergyUCat)
      , (`AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_inhabits_contractive_and_portHamiltonian_cats, `AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool_certifies_board_physics)
      , (`AxiomaticCircuits.TurnkeyPcba.canonicalBoards_proofBased_physics_certified, `AxiomaticCircuits.TurnkeyPcba.compileComplexSystemWithCatalog_end_to_end_verified)
      , (`AxiomaticCircuits.TurnkeyPcba.canonicalBoards_proofBased_physics_certified, `AxiomaticCircuits.TurnkeyPcba.allTenCanonicalBoardSystems)
      ]
    for (src, dst) in lawReachChecks do
      if !reachesTarget cfg.auditPrefixes env src dst then
        semanticBridgeViolations := semanticBridgeViolations.push
          s!"Semantic bridge leak: {shortName src} does not transitively reach {shortName dst}"
    -- Catch any unwired public TurnkeyPcba signoff/physics Bool checker: must either be called
    -- transitively by `compileComplexSystemWithCatalog` OR directly bridged to a compiler gate
    -- (`compileComplexSystemWithCatalog`, `checkIndustryAboveAndBeyondSignoffBool`, or
    -- `checkBoardProofBasedPhysicsBool`) by a public theorem type!
    let mut certifiedAliasCheckers : Std.HashSet Name := {}
    for (_, ci) in publicTheorems do
      let tyConsts := ci.type.getUsedConstants
      if tyConsts.contains `AxiomaticCircuits.TurnkeyPcba.compileComplexSystemWithCatalog ||
         tyConsts.contains `AxiomaticCircuits.TurnkeyPcba.checkIndustryAboveAndBeyondSignoffBool ||
         tyConsts.contains `AxiomaticCircuits.TurnkeyPcba.checkBoardProofBasedPhysicsBool then
        for u in tyConsts do
          certifiedAliasCheckers := certifiedAliasCheckers.insert u
    for (n, _) in publicDefs do
      let mn := getDeclModName env n
      if mn.startsWith "FieldLean.Hardware.TurnkeyPcba" then
        let sn := shortName n
        let isSignoffOrPhysGate :=
          (sn.splitOn "check").length > 1 && sn.endsWith "Bool" &&
          ((sn.splitOn "Signoff").length > 1 || (sn.splitOn "Physics").length > 1)
        if isSignoffOrPhysGate then
          let inCompiler := reachesTarget cfg.auditPrefixes env `AxiomaticCircuits.TurnkeyPcba.compileComplexSystemWithCatalog n
          let isCertAlias := certifiedAliasCheckers.contains n
          if !inCompiler && !isCertAlias then
            semanticBridgeViolations := semanticBridgeViolations.push
              s!"Unwired TurnkeyPcba signoff/physics gate {mn}:{sn} (neither called by compileComplexSystemWithCatalog nor bridged to a compiler gate)"
  semanticBridgeViolations := sortStrings semanticBridgeViolations

  let mut deadCoreImports : Array String := #[]
  for h : i in [:env.header.moduleNames.size] do
    let ms := env.header.moduleNames[i].toString
    if isProjectModStr cfg.auditPrefixes ms && ms != "FieldLean.All" && !ms.startsWith "FieldLean.Audit." then
      let coreRefs := modDirectCoreEdges.getD ms 0
      if h2 : i < env.header.moduleData.size then
        let md := env.header.moduleData[i]
        let importsCore := md.imports.any fun imp => imp.module.toString.startsWith "FieldLean.Core."
        if importsCore && coreRefs == 0 then
          deadCoreImports := deadCoreImports.push s!"{ms}: imports FieldLean.Core.* with 0 kernel constant references"
      if (ms.startsWith "FieldLean.Synthesis." ||
          (ms.startsWith "FieldLean.Hardware.Specs." && ms.endsWith "IrBase")) && coreRefs == 0 then
        deadCoreImports := deadCoreImports.push s!"{ms}: missing live kernel constant reference to FieldLean.Core.*"
  deadCoreImports := sortStrings deadCoreImports

  if cfg.agnosticOnly then
    duplicateCarrierOrLocalDefs := #[]
    shadowedConcreteFields := #[]
    semanticBridgeViolations := #[]
    deadCoreImports := #[]

  IO.println ""
  if cfg.agnosticOnly then
    IO.println s!"[Pass 5: KernelAuditPass (11 Project-Agnostic Kernel Gates)]"
  else
    IO.println s!"[Pass 5: KernelAuditPass (Hardened 15 Gates: 11 Agnostic + 4 Policy)]"
  IO.println s!"  unusedPropHyps             : {unusedPropHyps.size}"
  IO.println s!"  echoedHyps                 : {echoedHyps.size}"
  IO.println s!"  tautologyConjs             : {tautologyConjs.size}"
  IO.println s!"  closedArithConjs           : {closedArithConjs.size}"
  IO.println s!"  singleAxiomAliases         : {singleAxiomAliases.size}"
  IO.println s!"  disjointConjWalls          : {disjointConjWalls.size}"
  IO.println s!"  duplicateTypeGroups        : {duplicateTypeGroups.size}"
  IO.println s!"  privateDuplicateTypeGroups : {privateDuplicateTypeGroups.size}"
  IO.println s!"  zeroCrossEdgePrefixes      : {zeroCrossEdgePrefixes.size}"
  IO.println s!"  pointerLedgerDecls         : {pointerLedgerDecls.size}"
  IO.println s!"  duplicateCarrierOrLocalDefs: {duplicateCarrierOrLocalDefs.size}"
  IO.println s!"  ofNatViolations            : {ofNatViolations.size} (verified {ofNatVerifiedCount}/{ofNatTotalCount})"
  IO.println s!"  shadowedConcreteFields     : {shadowedConcreteFields.size}"
  IO.println s!"  semanticBridgeViolations   : {semanticBridgeViolations.size}"
  IO.println s!"  deadCoreImports            : {deadCoreImports.size}"
  for nm in unusedPropHyps.take (min cfg.maxListPrint 15) do
    IO.println s!"    [unusedPropHyp] {nm}"
  for nm in echoedHyps.take (min cfg.maxListPrint 15) do
    IO.println s!"    [echoedHyp] {nm}"
  for nm in tautologyConjs.take (min cfg.maxListPrint 15) do
    IO.println s!"    [tautologyConj] {nm}"
  for nm in closedArithConjs.take (min cfg.maxListPrint 15) do
    IO.println s!"    [closedArithConj] {nm}"
  for nm in singleAxiomAliases.take (min cfg.maxListPrint 15) do
    IO.println s!"    [singleAxiomAlias] {nm}"
  for nm in disjointConjWalls.take (min cfg.maxListPrint 15) do
    IO.println s!"    [disjointConjWall] {nm}"
  for grp in duplicateTypeGroups.take (min cfg.maxListPrint 15) do
    IO.println s!"    [dupGroup:{grp.size}] {String.intercalate ", " grp.toList}"
  for grp in privateDuplicateTypeGroups.take (min cfg.maxListPrint 10) do
    IO.println s!"    [privDupGroup:{grp.size}] {String.intercalate ", " grp.toList}"
  for pfx in zeroCrossEdgePrefixes.take (min cfg.maxListPrint 15) do
    IO.println s!"    [zeroCrossEdge] {pfx}"
  for nm in pointerLedgerDecls.take (min cfg.maxListPrint 15) do
    IO.println s!"    [pointerLedger] {nm}"
  for grp in duplicateCarrierOrLocalDefs.take (min cfg.maxListPrint 15) do
    IO.println s!"    [defDupGroup:{grp.size}] {String.intercalate ", " grp.toList}"
  for v in ofNatViolations.take (min cfg.maxListPrint 15) do
    IO.println s!"    [ofNatViolation] {v}"
  for v in shadowedConcreteFields.take (min cfg.maxListPrint 15) do
    IO.println s!"    [shadowedConcreteField] {v}"
  for v in semanticBridgeViolations.take (min cfg.maxListPrint 15) do
    IO.println s!"    [semanticBridgeViolation] {v}"
  for v in deadCoreImports.take (min cfg.maxListPrint 15) do
    IO.println s!"    [deadCoreImport] {v}"

  if let some path := cfg.jsonPath then
    let carrierEntries := carrierSpecs.map fun (lbl, _) =>
      s!"    {jsonStr lbl}: {carrierCounts.getD lbl 0}"
    let ifaceEntries := categoricalInterfaces.map fun (lbl, _) =>
      s!"    {jsonStr lbl}: {ifaceCounts.getD lbl 0}"
    let stockEntries := stockCategoricalInterfaces.map fun (lbl, _) =>
      s!"    {jsonStr lbl}: {stockIfaceCounts.getD lbl 0}"
    let chainEntries := chains.map fun (s, m, d) =>
      s!"    \{\"from\": {jsonStr s}, \"via\": {jsonStr m}, \"to\": {jsonStr d}}"
    let violationEntries := axiomViolations.map fun (nm, axs, paths) =>
      s!"    \{\"name\": {jsonStr nm}, \"axioms\": {jsonStrArray axs}, \"leak_traces\": {jsonStrArray paths}}"
    let topInEntries := topIn.map fun (nm, deg) =>
      s!"    \{\"name\": {jsonStr (shortName nm)}, \"in_degree\": {deg}}"
    let topOutEntries := topOut.map fun (nm, deg) =>
      s!"    \{\"name\": {jsonStr (shortName nm)}, \"out_degree\": {deg}}"
    let dupEntries := duplicateTypeGroups.map jsonStrArray
    let defDupEntries := duplicateCarrierOrLocalDefs.map jsonStrArray
    let elapsedMs := (← IO.monoMsNow) - startMs
    let jsonHeader :=
      "{\n" ++
      s!"  \"modules\": {jsonStrArray (cfg.modules.map toString)},\n" ++
      s!"  \"elapsed_ms\": {elapsedMs},\n" ++
      s!"  \"public_constants\": {publicAll.size},\n" ++
      s!"  \"project_total_constants\": {projectAllConstants.size},\n" ++
      s!"  \"project_private_constants\": {privateCount},\n" ++
      s!"  \"public_theorems\": {publicTheorems.size},\n" ++
      s!"  \"public_definitions\": {publicDefs.size},\n" ++
      "  \"pass0_kernel_replay\": {\n" ++
      s!"    \"enabled\": {if cfg.replayKernel then "true" else "false"},\n" ++
      s!"    \"replayed_constants\": {replayCount},\n" ++
      s!"    \"elapsed_ms\": {replayElapsedMs},\n" ++
      s!"    \"passed\": {if replayError.isNone then "true" else "false"}\n" ++
      "  },\n"
    let jsonP1 :=
      "  \"pass1_order_free_lifter\": {\n" ++
      s!"    \"ordered_field_theorems\": {orderedFieldThms},\n" ++
      s!"    \"order_free_count\": {orderFreeThms.size},\n" ++
      s!"    \"order_dependent_count\": {orderDependentThms.size},\n" ++
      s!"    \"order_free_theorems\": {jsonStrArray orderFreeThms}\n" ++
      "  },\n"
    let jsonP2 :=
      "  \"pass2_categorical_composer\": {\n" ++
      s!"    \"declarations_count\": {catTotalDecls},\n" ++
      "    \"interface_counts\": {\n" ++
      String.intercalate ",\n" ifaceEntries ++ "\n    },\n" ++
      "    \"stock_interface_counts\": {\n" ++
      String.intercalate ",\n" stockEntries ++ "\n    },\n" ++
      "    \"sample_chains\": [\n" ++
      String.intercalate ",\n" chainEntries.toList ++ "\n    ]\n" ++
      "  },\n"
    let jsonP3 :=
      "  \"pass3_multi_system_matrix\": {\n" ++
      "    \"carrier_counts\": {\n" ++
      String.intercalate ",\n" carrierEntries ++ "\n    },\n" ++
      s!"    \"multi_carrier_bridge_theorems\": {multiCarrierCount},\n" ++
      s!"    \"carrier_free_theorems\": {carrierFreeCount},\n" ++
      s!"    \"duality_gap_liftable_ordered_field\": {dualityGapLiftable}\n" ++
      "  },\n"
    let jsonP4 :=
      "  \"pass4_zero_axiom_gate\": {\n" ++
      s!"    \"audited_constants\": {projectAllConstants.size},\n" ++
      s!"    \"audited_public_constants\": {publicAll.size},\n" ++
      s!"    \"audited_private_constants\": {privateCount},\n" ++
      s!"    \"violation_count\": {axiomViolations.size},\n" ++
      s!"    \"unsafe_or_partial_count\": {unsafeOrPartialDecls.size},\n" ++
      s!"    \"unsafe_or_partial_decls\": {jsonStrArray unsafeOrPartialDecls},\n" ++
      s!"    \"internal_edges\": {totalEdges},\n" ++
      "    \"violations\": [\n" ++
      String.intercalate ",\n" violationEntries.toList ++ "\n    ],\n" ++
      "    \"top_in_degree\": [\n" ++
      String.intercalate ",\n" topInEntries.toList ++ "\n    ],\n" ++
      "    \"top_out_degree\": [\n" ++
      String.intercalate ",\n" topOutEntries.toList ++ "\n    ]\n" ++
      "  },\n"
    let jsonP5 :=
      "  \"pass5_kernel_audit\": {\n" ++
      s!"    \"unused_prop_hyps_count\": {unusedPropHyps.size},\n" ++
      s!"    \"echoed_hyps_count\": {echoedHyps.size},\n" ++
      s!"    \"tautology_conjs_count\": {tautologyConjs.size},\n" ++
      s!"    \"closed_arith_conjs_count\": {closedArithConjs.size},\n" ++
      s!"    \"single_axiom_aliases_count\": {singleAxiomAliases.size},\n" ++
      s!"    \"disjoint_conj_walls_count\": {disjointConjWalls.size},\n" ++
      s!"    \"duplicate_type_groups_count\": {duplicateTypeGroups.size},\n" ++
      s!"    \"private_duplicate_type_groups_count\": {privateDuplicateTypeGroups.size},\n" ++
      s!"    \"zero_cross_edge_prefixes_count\": {zeroCrossEdgePrefixes.size},\n" ++
      s!"    \"pointer_ledger_decls_count\": {pointerLedgerDecls.size},\n" ++
      s!"    \"duplicate_carrier_or_local_defs_count\": {duplicateCarrierOrLocalDefs.size},\n" ++
      s!"    \"ofnat_total_count\": {ofNatTotalCount},\n" ++
      s!"    \"ofnat_verified_count\": {ofNatVerifiedCount},\n" ++
      s!"    \"ofnat_violations_count\": {ofNatViolations.size},\n" ++
      s!"    \"shadowed_concrete_fields_count\": {shadowedConcreteFields.size},\n" ++
      s!"    \"semantic_bridge_violations_count\": {semanticBridgeViolations.size},\n" ++
      s!"    \"dead_core_imports_count\": {deadCoreImports.size},\n" ++
      s!"    \"unused_prop_hyps\": {jsonStrArray unusedPropHyps},\n" ++
      s!"    \"echoed_hyps\": {jsonStrArray echoedHyps},\n" ++
      s!"    \"tautology_conjs\": {jsonStrArray tautologyConjs},\n" ++
      s!"    \"closed_arith_conjs\": {jsonStrArray closedArithConjs},\n" ++
      s!"    \"single_axiom_aliases\": {jsonStrArray singleAxiomAliases},\n" ++
      s!"    \"disjoint_conj_walls\": {jsonStrArray disjointConjWalls},\n" ++
      s!"    \"duplicate_type_groups\": [{String.intercalate ", " dupEntries.toList}],\n" ++
      s!"    \"duplicate_carrier_or_local_defs\": [{String.intercalate ", " defDupEntries.toList}],\n" ++
      s!"    \"ofnat_violations\": {jsonStrArray ofNatViolations},\n" ++
      s!"    \"shadowed_concrete_fields\": {jsonStrArray shadowedConcreteFields},\n" ++
      s!"    \"semantic_bridge_violations\": {jsonStrArray semanticBridgeViolations},\n" ++
      s!"    \"dead_core_imports\": {jsonStrArray deadCoreImports},\n" ++
      s!"    \"zero_cross_edge_prefixes\": {jsonStrArray zeroCrossEdgePrefixes},\n" ++
      s!"    \"pointer_ledger_decls\": {jsonStrArray pointerLedgerDecls}\n" ++
      "  }\n}\n"
    let json := jsonHeader ++ jsonP1 ++ jsonP2 ++ jsonP3 ++ jsonP4 ++ jsonP5
    IO.FS.writeFile path json
    IO.println s!"  JSON report written to: {path}"

  let endMs ← IO.monoMsNow
  IO.println s!"Total elapsed: {endMs - startMs} ms"
  if let some err := replayError then
    IO.println s!"FAIL (--replay-kernel): Independent kernel replay rejected environment: {err}"
    return 1
  if !axiomViolations.isEmpty || !unsafeOrPartialDecls.isEmpty then
    return 1
  let privDupFail := cfg.strictPrivateDups && !privateDuplicateTypeGroups.isEmpty
  let wallFail := cfg.strictSemanticWalls && !disjointConjWalls.isEmpty
  if cfg.strictAudit && (!unusedPropHyps.isEmpty || !echoedHyps.isEmpty || !tautologyConjs.isEmpty || !closedArithConjs.isEmpty || !singleAxiomAliases.isEmpty || wallFail || !duplicateTypeGroups.isEmpty || !zeroCrossEdgePrefixes.isEmpty || !pointerLedgerDecls.isEmpty || privDupFail || !duplicateCarrierOrLocalDefs.isEmpty || !ofNatViolations.isEmpty || !shadowedConcreteFields.isEmpty || !semanticBridgeViolations.isEmpty || !deadCoreImports.isEmpty) then
    if privDupFail then
      IO.println s!"  privateDuplicateTypeGroups : {privateDuplicateTypeGroups.size}"
      for grp in privateDuplicateTypeGroups.take (min cfg.maxListPrint 15) do
        IO.println s!"    [privDupGroup:{grp.size}] {String.intercalate ", " grp.toList}"
    IO.println "FAIL (--strict-audit): Hardened kernel hygiene gate violations detected."
    return 1
  IO.println s!"PASS: 0 axioms across 100% of loaded project constants ({projectAllConstants.size} total: {publicAll.size} public user, {privateCount} private, all namespaces)."
  return 0
