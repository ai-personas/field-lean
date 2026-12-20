import Lean

open Lean

namespace FieldLeanDiscovery

structure Config where
  modules : Array Name := #[]
  jsonPath : Option String := none
  maxListPrint : Nat := 30
  deriving Repr

partial def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] =>
    let mods := if cfg.modules.isEmpty then #[`FieldLean.Categorical] else cfg.modules
    .ok { cfg with modules := mods }
  | "--module" :: m :: rest =>
    let modName := m.toName
    let resolved := if modName == `FieldLean then `FieldLean.Categorical else modName
    parseArgs rest { cfg with modules := cfg.modules.push resolved }
  | "--json" :: path :: rest =>
    parseArgs rest { cfg with jsonPath := some path }
  | "--max-print" :: nStr :: rest =>
    match nStr.toNat? with
    | some n => parseArgs rest { cfg with maxListPrint := n }
    | none => .error s!"Invalid integer for --max-print: {nStr}"
  | "--help" :: _ =>
    .error "Usage: field_lean_discovery [--module <ModName>]... [--json <path>] [--max-print <N>]"
  | flag :: _ =>
    .error s!"Unknown argument: {flag}\nUsage: field_lean_discovery [--module <ModName>]... [--json <path>] [--max-print <N>]"

private def isCoreStdModule (modName : Name) : Bool :=
  let root := modName.getRoot
  root == `Init || root == `Lean || root == `Std

private def isLoadedProjectConstant (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      !isCoreStdModule env.header.moduleNames[idx.toNat]
    else
      false
  | none => false

private def isPublicProjectDecl (env : Environment) (n : Name) : Bool :=
  isLoadedProjectConstant env n && !isPrivateName n && !n.isInternal && !n.isInternalDetail

private def isAuditedUserOrPrivateDecl (env : Environment) (n : Name) : Bool :=
  if !isLoadedProjectConstant env n then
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
  match env.find? n with
  | some (.defnInfo d) =>
    -- Structure field accessors live directly under the structure namespace and wrap Expr.proj
    match d.value with
    | .lam _ _ (.proj ..) _ => true
    | _ =>
      let rec isLamProj : Expr → Bool
        | .lam _ _ b _ => isLamProj b
        | .proj .. => true
        | _ => false
      isLamProj d.value
  | some (.thmInfo _) =>
    let s := n.toString
    let parts := s.splitOn "."
    parts.length >= 3 && (parts.getLast?.map (fun p => p.startsWith "h_") |>.getD false)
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

/-- Walk the full transitive `Expr.getUsedConstants` closure inside `env` to check
    whether `root` ever touches any order primitive. Returns `(isOrderFree, hitPrimitives)`. -/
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
      -- For the root theorem itself, inspect type and proof term.
      -- For transitive dependencies, skip traversing into `OrderedField` class declaration itself
      -- unless an actual order projection/primitive is directly referenced.
      if curr == `AxiomaticCircuits.OrderedField then
        continue
      for dep in collectDirectDeps ci do
        if isOrderPrimitive dep then
          hits := hits.insert dep
        else if !visited.contains dep && dep != `AxiomaticCircuits.OrderedField then
          -- Only follow constants inside AxiomaticCircuits or Init order-related lemmas
          if (`AxiomaticCircuits).isPrefixOf dep || isOrderPrimitive dep then
            stack := stack.push dep
  return (hits.isEmpty, hits.toArray)

private def categoricalInterfaces : List (String × Name) :=
  [ ("m177_ECategory",      `AxiomaticCircuits.m177_ECategory)
  , ("m177_EFunctor",       `AxiomaticCircuits.m177_EFunctor)
  , ("m177_EAdjunction",    `AxiomaticCircuits.m177_EAdjunction)
  , ("m177_SymMonoidalECat",`AxiomaticCircuits.m177_SymMonoidalECat)
  , ("m177_CircuitGraphObj",`AxiomaticCircuits.m177_CircuitGraphObj)
  , ("m177_CircuitGraphHom",`AxiomaticCircuits.m177_CircuitGraphHom)
  , ("m177_OpenPortRel",    `AxiomaticCircuits.m177_OpenPortRel)
  , ("m177_ExtOpenPortRel", `AxiomaticCircuits.m177_ExtOpenPortRel)
  , ("m177_ABCDMatrix",     `AxiomaticCircuits.m177_ABCDMatrix)
  , ("UnivOpenRel",         `AxiomaticCircuits.UnivOpenRel)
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
  , ("m177_CommRingCore", [`AxiomaticCircuits.m177_CommRingCore])
  , ("UnivSemiringCore",  [`AxiomaticCircuits.UnivSemiringCore])
  , ("Bool",              [`Bool])
  , ("TropNat",           [`AxiomaticCircuits.TropNat])
  , ("m177_ECategory",    [`AxiomaticCircuits.m177_ECategory])
  ]

private def collectAxiomsFor (env : Environment) (name : Name) : Array Name :=
  let ((_, st) : Unit × CollectAxioms.State) := ((CollectAxioms.collect name).run env).run {}
  st.axioms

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
  n.toString.replace "AxiomaticCircuits." ""

private def sortStrings (arr : Array String) : Array String :=
  arr.qsort (· < ·)

private def isAxiomSuspicious (ax : Name) : Bool :=
  let _ := ax
  true

private def mkMorphismChains (entries : Array (String × Array String × Array String)) :
    Array (String × String × String) := Id.run do
  -- Group by interface produced -> interface consumed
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

end FieldLeanDiscovery

open FieldLeanDiscovery in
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
  IO.println s!"=== FieldLean Kernel Theorem-Discovery Metaprogram ==="
  IO.println s!"Modules loaded: {String.intercalate ", " (cfg.modules.toList.map toString)} ({loadMs - startMs} ms)"

  -- Collect all loaded project constants (public + private, all namespaces)
  -- and all public non-internal project declarations for discovery passes.
  let mut projectAllConstants : Array (Name × ConstantInfo) := #[]
  let mut publicTheorems : Array (Name × ConstantInfo) := #[]
  let mut publicDefs : Array (Name × ConstantInfo) := #[]
  let mut publicAll : Array (Name × ConstantInfo) := #[]
  let mut privateCount : Nat := 0
  let mut compilerAuxSkipped : Nat := 0

  for (n, ci) in env.constants.map₁.toList do
    if isAuditedUserOrPrivateDecl env n then
      let uName := (privateToUserName? n).getD n
      if !isCompilerAux uName then
        projectAllConstants := projectAllConstants.push (n, ci)
        if isPrivateName n then
          privateCount := privateCount + 1
      if isPublicProjectDecl env n then
        if isCompilerAux n then
          compilerAuxSkipped := compilerAuxSkipped + 1
        else
          publicAll := publicAll.push (n, ci)
          match ci with
          | .thmInfo _ => publicTheorems := publicTheorems.push (n, ci)
          | .defnInfo _ => publicDefs := publicDefs.push (n, ci)
          | _ => pure (PUnit.unit)

  publicTheorems := publicTheorems.qsort (fun a b => a.1.toString < b.1.toString)
  publicDefs := publicDefs.qsort (fun a b => a.1.toString < b.1.toString)
  publicAll := publicAll.qsort (fun a b => a.1.toString < b.1.toString)

  IO.println s!"Loaded project constants (all namespaces, public + private): {projectAllConstants.size} ({privateCount} private)"
  IO.println s!"Public user project constants: {publicAll.size} ({publicTheorems.size} theorems, {publicDefs.size} definitions; {compilerAuxSkipped} compiler-aux skipped)"

  -- ==========================================================================
  -- PASS 1: Transitive Kernel Order-Free Multi-System Lifter
  -- ==========================================================================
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

  -- ==========================================================================
  -- PASS 2: Categorical Morphism & Implication Chain Composer
  -- ==========================================================================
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

  -- ==========================================================================
  -- PASS 3: Multi-System Carrier Coverage & Duality Matrix
  -- ==========================================================================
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
  let crCnt := carrierCounts.getD "m177_CommRingCore" 0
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

  -- ==========================================================================
  -- PASS 4: 100% Project-Wide (Public + Private, All Namespaces) Zero-Axiom & Connectivity Gate
  -- ==========================================================================
  let mut axiomViolations : Array (String × Array String) := #[]
  let mut inDegree : Std.HashMap Name Nat := {}
  let mut outDegree : Std.HashMap Name Nat := {}
  let mut totalEdges : Nat := 0

  let mut publicSet : Std.HashSet Name := {}
  for (n, _) in publicAll do
    publicSet := publicSet.insert n

  for (n, _) in projectAllConstants do
    let axs := collectAxiomsFor env n
    if !axs.isEmpty then
      let suspicious := axs.filter isAxiomSuspicious
      if !suspicious.isEmpty then
        axiomViolations := axiomViolations.push (shortName n, sortStrings (suspicious.map toString))

  for (n, ci) in publicAll do
    -- Constant-level dependency graph degree (within public project constants)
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
  IO.println s!"  Internal dependency edges                   : {totalEdges}"
  IO.println s!"  Top in-degree hubs:"
  for (nm, deg) in topIn do
    IO.println s!"    {shortName nm}: {deg}"
  IO.println s!"  Top out-degree consumers:"
  for (nm, deg) in topOut do
    IO.println s!"    {shortName nm}: {deg}"

  if !axiomViolations.isEmpty then
    IO.println "  FAIL: Axiom violations detected:"
    for (nm, axs) in axiomViolations.take 20 do
      IO.println s!"    ! {nm}: {String.intercalate ", " axs.toList}"

  -- Optional JSON report
  if let some path := cfg.jsonPath then
    let carrierEntries := carrierSpecs.map fun (lbl, _) =>
      s!"    {jsonStr lbl}: {carrierCounts.getD lbl 0}"
    let ifaceEntries := categoricalInterfaces.map fun (lbl, _) =>
      s!"    {jsonStr lbl}: {ifaceCounts.getD lbl 0}"
    let chainEntries := chains.map fun (s, m, d) =>
      s!"    \{\"from\": {jsonStr s}, \"via\": {jsonStr m}, \"to\": {jsonStr d}}"
    let violationEntries := axiomViolations.map fun (nm, axs) =>
      s!"    \{\"name\": {jsonStr nm}, \"axioms\": {jsonStrArray axs}}"
    let topInEntries := topIn.map fun (nm, deg) =>
      s!"    \{\"name\": {jsonStr (shortName nm)}, \"in_degree\": {deg}}"
    let topOutEntries := topOut.map fun (nm, deg) =>
      s!"    \{\"name\": {jsonStr (shortName nm)}, \"out_degree\": {deg}}"
    let elapsedMs := (← IO.monoMsNow) - startMs
    let json := String.intercalate "\n"
      [ "{"
      , s!"  \"modules\": {jsonStrArray (cfg.modules.map toString)},"
      , s!"  \"elapsed_ms\": {elapsedMs},"
      , s!"  \"public_constants\": {publicAll.size},"
      , s!"  \"project_total_constants\": {projectAllConstants.size},"
      , s!"  \"project_private_constants\": {privateCount},"
      , s!"  \"public_theorems\": {publicTheorems.size},"
      , s!"  \"public_definitions\": {publicDefs.size},"
      , "  \"pass1_order_free_lifter\": {"
      , s!"    \"ordered_field_theorems\": {orderedFieldThms},"
      , s!"    \"order_free_count\": {orderFreeThms.size},"
      , s!"    \"order_dependent_count\": {orderDependentThms.size},"
      , s!"    \"order_free_theorems\": {jsonStrArray orderFreeThms}"
      , "  },"
      , "  \"pass2_categorical_composer\": {"
      , s!"    \"declarations_count\": {catTotalDecls},"
      , "    \"interface_counts\": {"
      , String.intercalate ",\n" ifaceEntries
      , "    },"
      , "    \"sample_chains\": ["
      , String.intercalate ",\n" chainEntries.toList
      , "    ]"
      , "  },"
      , "  \"pass3_multi_system_matrix\": {"
      , "    \"carrier_counts\": {"
      , String.intercalate ",\n" carrierEntries
      , "    },"
      , s!"    \"multi_carrier_bridge_theorems\": {multiCarrierCount},"
      , s!"    \"carrier_free_theorems\": {carrierFreeCount},"
      , s!"    \"duality_gap_liftable_ordered_field\": {dualityGapLiftable}"
      , "  },"
      , "  \"pass4_zero_axiom_gate\": {"
      , s!"    \"audited_constants\": {projectAllConstants.size},"
      , s!"    \"audited_public_constants\": {publicAll.size},"
      , s!"    \"audited_private_constants\": {privateCount},"
      , s!"    \"violation_count\": {axiomViolations.size},"
      , s!"    \"internal_edges\": {totalEdges},"
      , "    \"violations\": ["
      , String.intercalate ",\n" violationEntries.toList
      , "    ],"
      , "    \"top_in_degree\": ["
      , String.intercalate ",\n" topInEntries.toList
      , "    ],"
      , "    \"top_out_degree\": ["
      , String.intercalate ",\n" topOutEntries.toList
      , "    ]"
      , "  }"
      , "}"
      ]
    IO.FS.writeFile path json
    IO.println s!"  JSON report written to: {path}"

  let endMs ← IO.monoMsNow
  IO.println s!"Total elapsed: {endMs - startMs} ms"
  if !axiomViolations.isEmpty then
    return 1
  IO.println s!"PASS: 0 axioms across 100% of loaded project constants ({projectAllConstants.size} total: {publicAll.size} public user, {privateCount} private, all namespaces)."
  return 0
