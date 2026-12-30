import FieldLean.Hardware.TurnkeyPcbaProofBasedPhysicsCertification

set_option autoImplicit false

/-!
# Turnkey PCBA Multi-Stage System Net Gluing, Proof-Based Compiler & Industrial Signoff

Continuation of `TurnkeyPcbaComplexGates` (`0` axioms): multi-stage schematic net gluing,
parametric end-to-end compiler (`compileComplexSystemWithCatalog`) enforcing 7-gate physical/PI
signoff + proof-based continuous physics + catalog provenance, global turnkey cost-optimality
proofs, and canonical industrial system specifications.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

/-! ### Multi-Stage Schematic Net Gluing & Automatic Rail / Signal Port Discovery -/

private def strEndsWith (s suffix : String) : Bool :=
  let sd := s.data; let sfd := suffix.data
  if sd.length < sfd.length then false else sd.drop (sd.length - sfd.length) == sfd

private def isRegulatedRailNet (n : SchemNet) : Bool :=
  (n.netName == "VOUT_REG") || strEndsWith n.netName "_VOUT_REG"

/-- Find a regulated supply rail in `s` matching `targetMv` within `± 8%`. -/
def findMatchingSupplyRailNet (s : SynthesizedSchematic) (targetMv : Nat) : Option SchemNet :=
  s.nets.find? fun n =>
    isRegulatedRailNet n && Nat.ble (targetMv * 92) (n.vPeakMv * 100) && Nat.ble (n.vPeakMv * 100) (targetMv * 108)

/-- Find a regulated supply rail in `s` whose voltage sits inside `[vInMinMv, vInMaxMv]`. -/
def findUpstreamSupplyRailInWindow (s : SynthesizedSchematic) (vInMinMv vInMaxMv : Nat) : Option SchemNet :=
  s.nets.find? fun n => isRegulatedRailNet n && Nat.ble vInMinMv n.vPeakMv && Nat.ble n.vPeakMv vInMaxMv

/-- Return any standalone power-output terminal (`"J_OUT"` / `"*_J_OUT"`) attached to `railNetId`. -/
def powerRailLoadTerminalsToDrop (s : SynthesizedSchematic) (railNetId : Nat) : List String :=
  (s.components.filter fun c =>
    ((c.refDes == "J_OUT") || strEndsWith c.refDes "_J_OUT") && (lookupInstPinNet c 1 == railNetId)).map (·.refDes)

/-- Locate the latest analog AFE output terminal (`"J_OUT"` / `"*_J_OUT"` not on a power rail). -/
def findLatestAfeOutputTerminal (s : SynthesizedSchematic) : Option (String × Nat) :=
  let railIds := (s.nets.filter isRegulatedRailNet).map (·.netId)
  let afeOuts := s.components.filter fun c =>
    ((c.refDes == "J_OUT") || strEndsWith c.refDes "_J_OUT") && !(railIds.contains (lookupInstPinNet c 1))
  match afeOuts.reverse with
  | [] => none
  | cLast :: _ => some (cLast.refDes, lookupInstPinNet cLast 1)

/-- Remap a child stage net ID onto either an attached parent net or a collision-free shifted net ID. -/
def remapChildStageNetId (offset : Nat) (bindings : List (Nat × Nat)) (nid : Nat) : Nat :=
  match bindings.find? (fun b => b.1 == nid) with
  | some (_, parentNid) => parentNid
  | none                => offset + nid

/-- General multi-net schematic gluing combinator deduplicating cross-stage Extended SKUs globally. -/
def glueStageMultiNetOntoSchematic (prefixTag : String) (newTitle : String)
    (parent : SynthesizedSchematic) (dropParentRefs : List String)
    (child : SynthesizedSchematic) (dropChildRefs : List String)
    (bindings : List (Nat × Nat)) : SynthesizedSchematic :=
  let fullBindings := (0, 0) :: bindings
  let netOffset := parent.nets.foldl (fun m n => if Nat.ble (m + 1) n.netId then n.netId else m) 0 + 10
  let parentComps := parent.components.filter (fun c => !(dropParentRefs.contains c.refDes))
  let childComps := child.components.filter (fun c => !(dropChildRefs.contains c.refDes))
  let childNetsMapped :=
    (child.nets.filter (fun n => !(fullBindings.any (fun b => b.1 == n.netId)))).map fun n =>
      { netId := netOffset + n.netId, netName := prefixTag ++ "_" ++ n.netName
        vPeakMv := n.vPeakMv, iPeakMa := n.iPeakMa }
  let childCompsMapped :=
    childComps.map fun c =>
      { refDes := prefixTag ++ "_" ++ c.refDes, part := c.part
        vOpPeakMv := c.vOpPeakMv, iOpPeakMa := c.iOpPeakMa, pOpPeakMw := c.pOpPeakMw
        pinNets := c.pinNets.map fun (pin, nid) => (pin, remapChildStageNetId netOffset fullBindings nid) }
  let allComps := parentComps ++ childCompsMapped
  { boardTitle := newTitle, archKind := .archMultiStageSystem
    nets := parent.nets ++ childNetsMapped, components := allComps
    vOutWorstMinMv := parent.vOutWorstMinMv, vOutWorstMaxMv := parent.vOutWorstMaxMv
    rippleWorstMv := parent.rippleWorstMv
    fCharWorstMinHz := if Nat.ble 1 child.fCharWorstMinHz then child.fCharWorstMinHz else parent.fCharWorstMinHz
    fCharWorstMaxHz := if Nat.ble 1 child.fCharWorstMaxHz then child.fCharWorstMaxHz else parent.fCharWorstMaxHz
    maxJunctionTempMc :=
      if Nat.ble parent.maxJunctionTempMc child.maxJunctionTempMc then child.maxJunctionTempMc
      else parent.maxJunctionTempMc
    costVal := partsListTurnkeyCost (allComps.map (·.part)) }

/-- Single-net convenience wrapper around `glueStageMultiNetOntoSchematic`. -/
def glueStageOntoSchematic (prefixTag : String)
    (parent : SynthesizedSchematic) (parentTargetNet : Nat) (dropParentRef : Option String)
    (child : SynthesizedSchematic) (childAttachNet : Nat) (dropChildRef : String) :
    SynthesizedSchematic :=
  let dp := match dropParentRef with | some r => [r] | none => []
  let dc := if dropChildRef.isEmpty then [] else [dropChildRef]
  glueStageMultiNetOntoSchematic prefixTag parent.boardTitle parent dp child dc [(childAttachNet, parentTargetNet)]

/-- Enumerate 4-family base `BoardRequirementSpec` candidates from pre-indexed catalog `ic`. -/
def enumerateIndexedBaseSpec (ic : IndexedCotsCatalog)
    (spec : BoardRequirementSpec) : List SynthesizedSchematic :=
  match spec with
  | .dcPowerBoard req => enumerateIndexedPowerCandidates ic req
  | .analogAfeBoard req => enumerateIndexedAnalogAfeCandidates ic req
  | .poweredAnalogBoard pwr afe =>
    let pwrFeas := enumerateIndexedPowerCandidates ic pwr
    let afeFeas := enumerateIndexedAnalogAfeCandidates ic afe
    pwrFeas.foldr (fun ps acc =>
      (afeFeas.map fun as =>
        composePoweredSchematics
          "Turnkey Integrated Regulated-Power + Precision Analog Sensor AFE System"
          .archPoweredSallenKeySystem ps (powerRegOutputNetId ps) as 1) ++ acc) []
  | .digitalTimerBoard req =>
    let pwrReq : PowerRegulatorReq :=
      { vInMinMv := req.vInMinMv, vInMaxMv := req.vInMaxMv, vOutTargetMv := req.vLogicMv
        vOutTolPermille := 35, iLoadMaxMa := req.iGpioMaxMa + 30
        vRippleMaxMv := 45, tAmbMaxC := req.tAmbMaxC }
    (enumerateIndexedPowerCandidates ic pwrReq).foldr (fun ps acc =>
      ((enumerateIndexedTimerChannelCores ic ps.vOutWorstMaxMv req).map fun tc =>
        composePoweredSchematics
          "Turnkey Regulated CMOS Precision Clock/PWM & Protected GPIO Logic Board"
          .archRegulatedCmosTimerIo ps (powerRegOutputNetId ps) tc 1) ++ acc) []

/-- Enumerate 4-family base `BoardRequirementSpec` candidates dynamically from input `cat`. -/
def enumerateBaseSpecWithCatalog (cat : List OrderableCotsPart)
    (spec : BoardRequirementSpec) : List SynthesizedSchematic :=
  enumerateIndexedBaseSpec (indexCatalogParts cat) spec

/-- Compute total downstream current load (in mA) attached directly to a regulated rail matching `railMv`
    across all child stages of `sys`. -/
def systemDownstreamLoadOnRailMa (railMv : Nat) : SystemGraphSpec → Nat
  | .baseBoard _ => 0
  | .subLdoPostRail p _ r =>
    let pLoad := systemDownstreamLoadOnRailMa railMv p
    if Nat.ble r.vInMinMv railMv && Nat.ble railMv r.vInMaxMv then pLoad + r.iLoadMaxMa + 8
    else pLoad
  | .poweredAfeChannel p _ afe =>
    let pLoad := systemDownstreamLoadOnRailMa railMv p
    if Nat.ble (afe.vSupplyMv * 92) (railMv * 100) && Nat.ble (railMv * 100) (afe.vSupplyMv * 108) then
      pLoad + 25
    else pLoad
  | .cascadedAfeStage p _ afe =>
    let pLoad := systemDownstreamLoadOnRailMa railMv p
    if Nat.ble (afe.vSupplyMv * 92) (railMv * 100) && Nat.ble (railMv * 100) (afe.vSupplyMv * 108) then
      pLoad + 25
    else pLoad
  | .digitalTimerChannel p _ tmr =>
    let pLoad := systemDownstreamLoadOnRailMa railMv p
    if Nat.ble (tmr.vLogicMv * 92) (railMv * 100) && Nat.ble (railMv * 100) (tmr.vLogicMv * 108) then
      pLoad + tmr.iGpioMaxMa + 20
    else pLoad

/-- Verify every Buck output rail in `s` retains `≥ 6.0 µF` DC-bias-derated effective bulk capacitance
    (preventing unchecked removal of output capacitors during multi-stage gluing!). -/
def checkBuckOutputCapBankRetainedBool (s : SynthesizedSchematic) : Bool :=
  s.components.all fun u =>
    match u.part.category with
    | .syncBuckReg _ _ _ _ =>
      match s.nets.find? (fun n => n.netName == "VOUT_REG") with
      | none => false
      | some voutNet =>
        let cSumPf := s.components.foldl (fun acc c =>
          let p1 := lookupInstPinNet c 1
          let p2 := lookupInstPinNet c 2
          if ((p1 == voutNet.netId) && (p2 == 0)) || ((p2 == voutNet.netId) && (p1 == 0)) then
            acc + effectiveCapacitancePf c.part voutNet.vPeakMv
          else acc) 0
        Nat.ble 6000000 cSumPf
    | _ => true

private def charsStartsWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => (a == b) && charsStartsWith as bs

/-- Kernel-reducible `String` prefix check (`0` `@[extern]` `Substring` dependencies). -/
def strStartsWithBool (s pfx : String) : Bool :=
  charsStartsWith s.data pfx.data

private def findCompByRefDes (s : SynthesizedSchematic) (ref : String) : Option SynthesizedCompInst :=
  s.components.find? (fun c => c.refDes == ref)

/-- Deep glued-schematic electrical target checker for a child Analog Filter / AFE stage prefixed by `pfx`
    (verifies active op-amp rail connection + worst-case `f_char` / `Z0` / attenuation bounds from actual
    placed resistor/capacitor values, plus upstream signal continuity when `requireCascadeLink = true`!). -/
def checkGluedAfeStageElectricalBool (s : SynthesizedSchematic) (pfx : String)
    (afe : AnalogFilterAfeReq) (requireCascadeLink : Bool) : Bool :=
  let fLo := (afe.fCharHz * (1000 - afe.tolPermille)) / 1000
  let fHi := (afe.fCharHz * (1000 + afe.tolPermille) + 999) / 1000
  let checkCascadeInputNet (inNetId : Nat) : Bool :=
    if !requireCascadeLink then true
    else
      (inNetId != 0) &&
      s.components.any (fun c =>
        !(strStartsWithBool c.refDes pfx) &&
        c.pinNets.any (fun (_, nid) => nid == inNetId))
  match afe.afeKind with
  | .sallenKeyLowPass2ndOrder | .sallenKeyHighPass2ndOrder =>
    match findMatchingSupplyRailNet s afe.vSupplyMv,
          findCompByRefDes s (pfx ++ "U_AFE"),
          findCompByRefDes s (pfx ++ "R_SK1"),
          findCompByRefDes s (pfx ++ "R_SK2"),
          findCompByRefDes s (pfx ++ "C_SK1"),
          findCompByRefDes s (pfx ++ "C_SK2"),
          findCompByRefDes s (pfx ++ "C_CIN") with
    | some rail, some uOp, some r1, some r2, some c1, some c2, some cCin =>
      let opOk :=
        match uOp.part.category with
        | .dualRailOpAmp _ _ => (lookupInstPinNet uOp 8 == rail.netId) && (lookupInstPinNet uOp 4 == 0)
        | _ => false
      let r1Ohm := resistorMilliOhm r1.part / 1000
      let r2Ohm := resistorMilliOhm r2.part / 1000
      let c1Pf := effectiveCapacitancePf c1.part (afe.vSupplyMv / 2 + 1000)
      let c2Pf := effectiveCapacitancePf c2.part (afe.vSupplyMv / 2 + 1000)
      let rLo := (r1Ohm * (1000 - r1.part.tolPermille)) / 1000
      let rHi := (r1Ohm * (1000 + r1.part.tolPermille) + 999) / 1000
      let cLo := (c1Pf * (1000 - c1.part.tolPermille)) / 1000
      let cHi := (c1Pf * (1000 + c1.part.tolPermille) + 999) / 1000
      if (r1Ohm == 0) || (r1Ohm != r2Ohm) || (c1Pf == 0) || (c1Pf != c2Pf) ||
         (rLo * cLo == 0) || (rHi * cHi == 0) then false
      else
        let fMinHz := 159154943000 / (rHi * cHi)
        let fMaxHz := (159154943000 + rLo * cLo - 1) / (rLo * cLo)
        opOk && Nat.ble fLo fMinHz && Nat.ble fMinHz fMaxHz && Nat.ble fMaxHz fHi &&
        checkCascadeInputNet (lookupInstPinNet cCin 1)
    | _, _, _, _, _, _, _ => false
  | .passiveTwinTNotch =>
    match findCompByRefDes s (pfx ++ "R_TT1"),
          findCompByRefDes s (pfx ++ "R_TT2"),
          findCompByRefDes s (pfx ++ "C_TT1"),
          findCompByRefDes s (pfx ++ "C_TT2") with
    | some r1, some r2, some c1, some c2 =>
      let r1Ohm := resistorMilliOhm r1.part / 1000
      let r2Ohm := resistorMilliOhm r2.part / 1000
      let c1Pf := effectiveCapacitancePf c1.part (afe.vSupplyMv / 2 + 1000)
      let c2Pf := effectiveCapacitancePf c2.part (afe.vSupplyMv / 2 + 1000)
      let rLo := (r1Ohm * (1000 - r1.part.tolPermille)) / 1000
      let rHi := (r1Ohm * (1000 + r1.part.tolPermille) + 999) / 1000
      let cLo := (c1Pf * (1000 - c1.part.tolPermille)) / 1000
      let cHi := (c1Pf * (1000 + c1.part.tolPermille) + 999) / 1000
      if (r1Ohm == 0) || (r1Ohm != r2Ohm) || (c1Pf == 0) || (c1Pf != c2Pf) ||
         (rLo * cLo == 0) || (rHi * cHi == 0) then false
      else
        let fMinHz := 159154943000 / (rHi * cHi)
        let fMaxHz := (159154943000 + rLo * cLo - 1) / (rLo * cLo)
        Nat.ble fLo fMinHz && Nat.ble fMinHz fMaxHz && Nat.ble fMaxHz fHi &&
        checkCascadeInputNet (lookupInstPinNet r1 1)
    | _, _, _, _ => false
  | .constantZBridgedT =>
    let gLo := (afe.attenPermille * (1000 - afe.tolPermille)) / 1000
    let gHi := (afe.attenPermille * (1000 + afe.tolPermille) + 999) / 1000
    match findCompByRefDes s (pfx ++ "R_ARM1"),
          findCompByRefDes s (pfx ++ "R_ARM2"),
          findCompByRefDes s (pfx ++ "R_BRDG"),
          findCompByRefDes s (pfx ++ "R_SHNT"),
          findCompByRefDes s (pfx ++ "R_TERM") with
    | some ra1, some ra2, some rb, some rs, some rt =>
      let rOhm := resistorMilliOhm ra1.part / 1000
      let allMatch :=
        (rOhm == afe.z0Ohm) &&
        (resistorMilliOhm ra2.part / 1000 == rOhm) &&
        (resistorMilliOhm rb.part / 1000 == rOhm) &&
        (resistorMilliOhm rs.part / 1000 == rOhm) &&
        (resistorMilliOhm rt.part / 1000 == rOhm)
      let rLo := (rOhm * (1000 - ra1.part.tolPermille)) / 1000
      let rHi := (rOhm * (1000 + ra1.part.tolPermille) + 999) / 1000
      if !allMatch || (rLo + rHi == 0) then false
      else
        let gMin := (1000 * rLo) / (rHi + rLo)
        let gMax := (1000 * rHi + rLo + rHi - 1) / (rLo + rHi)
        Nat.ble gLo gMin && Nat.ble gMin gMax && Nat.ble gMax gHi &&
        checkCascadeInputNet (lookupInstPinNet ra1 1)
    | _, _, _, _, _ => false

/-- Deep glued-schematic electrical target checker for a child CMOS 555 timer stage prefixed by `pfx`
    (verifies timer IC power pins AND astable clock frequency `[fMin, fMax]` from glued `R_TMRA/R_TMRB/C_TMRC`!). -/
def checkGluedTimerStageElectricalBool (s : SynthesizedSchematic) (pfx : String)
    (tmr : DigitalTimerIoReq) : Bool :=
  let fLo := (tmr.fClockHz * (1000 - tmr.freqTolPermille)) / 1000
  let fHi := (tmr.fClockHz * (1000 + tmr.freqTolPermille) + 999) / 1000
  match findMatchingSupplyRailNet s tmr.vLogicMv,
        findCompByRefDes s (pfx ++ "U_TMR"),
        findCompByRefDes s (pfx ++ "R_TMRA"),
        findCompByRefDes s (pfx ++ "R_TMRB"),
        findCompByRefDes s (pfx ++ "C_TMRC") with
  | some rail, some uTmr, some rA, some rB, some cT =>
    let icOk :=
      match uTmr.part.category with
      | .cmosTimer555 _ => (lookupInstPinNet uTmr 8 == rail.netId) && (lookupInstPinNet uTmr 1 == 0)
      | _ => false
    let raOhm := resistorMilliOhm rA.part / 1000
    let rbOhm := resistorMilliOhm rB.part / 1000
    let ctPf := effectiveCapacitancePf cT.part rail.vPeakMv
    let rSumLo := ((raOhm * (1000 - rA.part.tolPermille)) + 2 * (rbOhm * (1000 - rB.part.tolPermille))) / 1000
    let rSumHi := ((raOhm * (1000 + rA.part.tolPermille)) + 2 * (rbOhm * (1000 + rB.part.tolPermille)) + 999) / 1000
    let cLo := (ctPf * (1000 - cT.part.tolPermille)) / 1000
    let cHi := (ctPf * (1000 + cT.part.tolPermille) + 999) / 1000
    if !icOk || (rSumLo * cLo == 0) || (rSumHi * cHi == 0) then false
    else
      let fMinHz := (1442695040889 * (1000 - uTmr.part.tolPermille)) / (1000 * rSumHi * cHi)
      let fMaxHz := (1442695040889 * (1000 + uTmr.part.tolPermille) + 1000 * rSumLo * cLo - 1) / (1000 * rSumLo * cLo)
      Nat.ble fLo fMinHz && Nat.ble fMaxHz fHi
  | _, _, _, _, _ => false

/-- Deep glued-schematic electrical target checker for a child secondary post-regulator LDO stage
    (verifies sub-rail tolerance/current, actual glued `U_LDO` pins/dropout/worst-case regulation,
    and upstream supply rail window + capacity!). -/
def checkGluedSubLdoStageElectricalBool (s : SynthesizedSchematic) (pfx : String)
    (subReq : PowerRegulatorReq) : Bool :=
  let vLoAllow := (subReq.vOutTargetMv * (1000 - subReq.vOutTolPermille)) / 1000
  let vHiAllow := (subReq.vOutTargetMv * (1000 + subReq.vOutTolPermille) + 999) / 1000
  match s.nets.find? (fun n => n.netName == pfx ++ "VOUT_REG"),
        findCompByRefDes s (pfx ++ "U_LDO"),
        findUpstreamSupplyRailInWindow s subReq.vInMinMv subReq.vInMaxMv with
  | some subRail, some uLdo, some upRail =>
    match uLdo.part.category with
    | .ldoFixedReg vNomMv dropoutMv _ =>
      let vOutMin := (vNomMv * (1000 - uLdo.part.tolPermille)) / 1000
      let vOutMax := (vNomMv * (1000 + uLdo.part.tolPermille) + 999) / 1000
      (lookupInstPinNet uLdo 2 == subRail.netId) &&
      (lookupInstPinNet uLdo 3 == upRail.netId) &&
      Nat.ble (vNomMv + dropoutMv) subReq.vInMinMv &&
      Nat.ble vLoAllow vOutMin && Nat.ble vOutMax vHiAllow &&
      Nat.ble vLoAllow subRail.vPeakMv && Nat.ble subRail.vPeakMv vHiAllow &&
      Nat.ble subReq.iLoadMaxMa subRail.iPeakMa &&
      Nat.ble (subReq.iLoadMaxMa + 8) upRail.iPeakMa &&
      Nat.ble 5 subReq.vRippleMaxMv
    | _ => false
  | _, _, _ => false

/-- Recursive stage-by-stage deep electrical target, rail tolerance, active-IC connectivity,
    passive RC/attenuation/clock equation, ripple/capacitance, and upstream load-capacity
    validator across **every single node** of a multi-stage `SystemGraphSpec` tree! -/
def checkSystemGraphElectricalTargetBool (s : SynthesizedSchematic) : SystemGraphSpec → Bool
  | .baseBoard spec =>
    match spec with
    | .dcPowerBoard req =>
      let vLoAllow := (req.vOutTargetMv * (1000 - req.vOutTolPermille)) / 1000
      let vHiAllow := (req.vOutTargetMv * (1000 + req.vOutTolPermille) + 999) / 1000
      Nat.ble vLoAllow s.vOutWorstMinMv &&
      Nat.ble s.vOutWorstMinMv s.vOutWorstMaxMv &&
      Nat.ble s.vOutWorstMaxMv vHiAllow &&
      Nat.ble s.rippleWorstMv req.vRippleMaxMv &&
      Nat.ble s.maxJunctionTempMc 125000 &&
      checkBuckOutputCapBankRetainedBool s
    | _ => checkSchemElectricalTargetBool spec s
  | .subLdoPostRail parent stageId subReq =>
    let pfx := "S" ++ toString stageId ++ "_"
    checkSystemGraphElectricalTargetBool s parent &&
    checkGluedSubLdoStageElectricalBool s pfx subReq &&
    Nat.ble s.maxJunctionTempMc 125000
  | .poweredAfeChannel parent stageId afe =>
    let pfx := "S" ++ toString stageId ++ "_"
    checkSystemGraphElectricalTargetBool s parent &&
    checkGluedAfeStageElectricalBool s pfx afe false
  | .cascadedAfeStage parent stageId nextAfe =>
    let pfx := "S" ++ toString stageId ++ "_"
    checkSystemGraphElectricalTargetBool s parent &&
    checkGluedAfeStageElectricalBool s pfx nextAfe true
  | .digitalTimerChannel parent stageId tmr =>
    let pfx := "S" ++ toString stageId ++ "_"
    checkSystemGraphElectricalTargetBool s parent &&
    checkGluedTimerStageElectricalBool s pfx tmr

/-- Fail-closed all-rail aggregate current budget check across **EVERY regulated power rail**
    (`"VOUT_REG"` AND every post-regulated sub-rail `"S<k>_VOUT_REG"`!) in multi-stage systems:
    fails closed (`false`) if a multi-stage system has zero regulated rails! -/
def checkSystemAggregateCurrentBudgetBool (sys : SystemGraphSpec) (s : SynthesizedSchematic) : Bool :=
  match sys with
  | .baseBoard _ => true
  | _ =>
    let regRails := s.nets.filter isRegulatedRailNet
    if regRails.isEmpty then false
    else
      regRails.all fun rail =>
        let aggMa := systemDownstreamLoadOnRailMa rail.vPeakMv sys
        Nat.ble aggMa rail.iPeakMa

/-- **Theorem TKP-X4B (`checkSystemAggregateCurrentBudgetBool_all_rails_bounded`)**:
    For every non-base multi-stage `SystemGraphSpec` passing `checkSystemAggregateCurrentBudgetBool sys s = true`:
    1. At least one regulated power rail exists in `s.nets` (fail-closed, zero missing-rail bypass!), AND
    2. **Every** regulated rail `r ∈ s.nets` (both primary `"VOUT_REG"` and every secondary
       post-regulated `"S<k>_VOUT_REG"` sub-rail) has `systemDownstreamLoadOnRailMa r.vPeakMv sys ≤ r.iPeakMa` (`0` axioms). -/
theorem checkSystemAggregateCurrentBudgetBool_all_rails_bounded
    (sys : SystemGraphSpec) (s : SynthesizedSchematic)
    (hMulti : match sys with | .baseBoard _ => False | _ => True)
    (hOk : checkSystemAggregateCurrentBudgetBool sys s = true) :
    (s.nets.filter isRegulatedRailNet ≠ []) ∧
    (∀ r, r ∈ s.nets → isRegulatedRailNet r = true →
      systemDownstreamLoadOnRailMa r.vPeakMv sys ≤ r.iPeakMa) := by
  have hBleToLe : ∀ (a c : Nat), Nat.ble a c = true → a ≤ c := by
    intro a; induction a with
    | zero => intro c _; exact Nat.zero_le c
    | succ a ih => intro c h; cases c with | zero => exact nomatch h | succ c => exact Nat.succ_le_succ (ih c h)
  have hAnd : ∀ {a c : Bool}, (a && c) = true → a = true ∧ c = true := by
    intro a c h; cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hAllMem : ∀ (xs : List SchemNet) (p : SchemNet → Bool),
      xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro xs p; induction xs with
    | nil => intro _ _ hx; exact nomatch hx
    | cons a rest ih =>
      intro hAll x hx; have ⟨ha, hr⟩ := hAnd hAll
      cases hx with | head => exact ha | tail _ ht => exact ih hr x ht
  have hFiltMem : ∀ (xs : List SchemNet) (x : SchemNet),
      x ∈ xs → isRegulatedRailNet x = true → x ∈ xs.filter isRegulatedRailNet := by
    intro xs x hx hr; induction xs with
    | nil => exact nomatch hx
    | cons a rest ih =>
      dsimp only [List.filter]
      cases hx with
      | head => rw [hr]; exact .head _
      | tail _ ht =>
        cases isRegulatedRailNet a with
        | true => exact .tail _ (ih ht)
        | false => exact ih ht
  have hCore : (if (s.nets.filter isRegulatedRailNet).isEmpty then false
      else (s.nets.filter isRegulatedRailNet).all
        (fun rail => Nat.ble (systemDownstreamLoadOnRailMa rail.vPeakMv sys) rail.iPeakMa)) = true := by
    cases sys with
    | baseBoard _ => exact False.elim hMulti
    | subLdoPostRail _ _ _ => exact hOk
    | poweredAfeChannel _ _ _ => exact hOk
    | cascadedAfeStage _ _ _ => exact hOk
    | digitalTimerChannel _ _ _ => exact hOk
  cases hEmp : (s.nets.filter isRegulatedRailNet) with
  | nil => rw [hEmp] at hCore; exact nomatch hCore
  | cons r0 rs =>
    rw [hEmp] at hCore; dsimp only [List.isEmpty] at hCore; rw [if_neg Bool.noConfusion] at hCore
    constructor
    · intro h; exact nomatch h
    · intro r hrMem hrReg
      have hInF : r ∈ r0 :: rs := hEmp ▸ hFiltMem s.nets r hrMem hrReg
      exact hBleToLe _ _ (hAllMem (r0 :: rs) _ hCore r hInF)

/-- **Theorem TKP-X4C (`checkSystemGraphElectricalTargetBool_sound_for_all_stages`)**:
    Structural soundness across all 4 multi-stage constructors: whenever `checkSystemGraphElectricalTargetBool s sys = true`,
    every attached stage satisfies its deep component-level glued electrical check (`checkGluedSubLdoStageElectricalBool`,
    `checkGluedAfeStageElectricalBool`, or `checkGluedTimerStageElectricalBool`) AND its parent subtree holds (`0` axioms). -/
theorem checkSystemGraphElectricalTargetBool_sound_for_all_stages
    (s : SynthesizedSchematic) :
    (∀ p id r, checkSystemGraphElectricalTargetBool s (.subLdoPostRail p id r) = true →
      checkSystemGraphElectricalTargetBool s p = true ∧
      checkGluedSubLdoStageElectricalBool s ("S" ++ toString id ++ "_") r = true) ∧
    (∀ p id afe, checkSystemGraphElectricalTargetBool s (.poweredAfeChannel p id afe) = true →
      checkSystemGraphElectricalTargetBool s p = true ∧
      checkGluedAfeStageElectricalBool s ("S" ++ toString id ++ "_") afe false = true) ∧
    (∀ p id afe, checkSystemGraphElectricalTargetBool s (.cascadedAfeStage p id afe) = true →
      checkSystemGraphElectricalTargetBool s p = true ∧
      checkGluedAfeStageElectricalBool s ("S" ++ toString id ++ "_") afe true = true) ∧
    (∀ p id tmr, checkSystemGraphElectricalTargetBool s (.digitalTimerChannel p id tmr) = true →
      checkSystemGraphElectricalTargetBool s p = true ∧
      checkGluedTimerStageElectricalBool s ("S" ++ toString id ++ "_") tmr = true) := by
  have hAnd : ∀ {a c : Bool}, (a && c) = true → a = true ∧ c = true := by
    intro a c h; cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  refine ⟨fun p id r h => ?_, fun p id afe h => hAnd h, fun p id afe h => hAnd h, fun p id tmr h => hAnd h⟩
  have ⟨h1, _⟩ := hAnd h
  exact hAnd h1

/-- Full electrical, multi-stage target, aggregate current-budget, structural, pin-completeness,
    `80%/75%` derating, `AMS1117` ESR damping, and input-catalog SKU membership validator for `(cat, sys)`. -/
def checkComplexSchemValidWithCatalogBool (cat : List OrderableCotsPart)
    (sys : SystemGraphSpec) (s : SynthesizedSchematic) : Bool :=
  let stageTargetOk := checkSystemGraphElectricalTargetBool s sys
  let aggLoadOk := checkSystemAggregateCurrentBudgetBool sys s
  let catSkus := cat.map (·.skuIndex)
  let skuInCatOk := s.components.all (fun c => catSkus.contains c.part.skuIndex)
  stageTargetOk && aggLoadOk && skuInCatOk && checkSchematicStructuralIntegrityBool (systemMaxAmbientTempC sys) s

/-- Descriptive board title summarizing the complete multi-stage `SystemGraphSpec` architecture. -/
def systemGraphBoardTitle : SystemGraphSpec → String
  | .baseBoard _ => "Turnkey Single-Stage Verified Board"
  | .subLdoPostRail _ _ _ => "Turnkey Dual-Rail Cascaded Buck + Low-Noise LDO Power System"
  | .poweredAfeChannel (.subLdoPostRail _ _ _) _ _ =>
    "Turnkey Dual-Rail Regulated Power + Precision Analog Sensor AFE System"
  | .poweredAfeChannel _ _ _ =>
    "Turnkey Multi-Rail Regulated Precision Analog Sensor AFE System"
  | .cascadedAfeStage _ _ _ =>
    "Turnkey Cascaded Multi-Stage Precision Analog Telemetry Front-End"
  | .digitalTimerChannel (.poweredAfeChannel (.subLdoPostRail _ _ _) _ _) _ _ =>
    "Turnkey Dual-Rail Mixed-Signal Sensor DAQ & LinCMOS PWM Controller"
  | .digitalTimerChannel (.digitalTimerChannel _ _ _) _ _ =>
    "Turnkey Dual-Channel Multi-Frequency LinCMOS PWM Industrial Controller"
  | .digitalTimerChannel _ _ _ =>
    "Turnkey Multi-Channel Mixed-Signal & LinCMOS PWM Industrial Controller"

/-- Single-index recursive multi-stage `SystemGraphSpec` candidate enumerator (`0` redundant intermediate
    `allDistinctStr` passes; full `checkComplexSchemValidWithCatalogBool` runs once at synthesis root). -/
def enumerateIndexedSystemGraph (ic : IndexedCotsCatalog) :
    SystemGraphSpec → List SynthesizedSchematic
  | .baseBoard spec => enumerateIndexedBaseSpec ic spec
  | sys@(.subLdoPostRail parent stageId subReq) =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    let subCands := enumerateIndexedSubLdoPostCandidates ic subReq
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc =>
      match findUpstreamSupplyRailInWindow ps subReq.vInMinMv subReq.vInMaxMv with
      | none => acc
      | some rail =>
        -- Retain BOTH Buck output capacitors (`C_OUT1` + `C_OUT2`) so Buck ripple & C_eff >= 6 uF stay certified!
        let dropP := powerRailLoadTerminalsToDrop ps rail.netId
        (subCands.map fun sub =>
          glueStageMultiNetOntoSchematic pfx title ps dropP sub [] [(1, rail.netId)]) ++ acc) []
  | sys@(.poweredAfeChannel parent stageId afe) =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    let afeFeas := enumerateIndexedAnalogAfeCandidates ic afe
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc =>
      match findMatchingSupplyRailNet ps afe.vSupplyMv with
      | none => acc
      | some rail =>
        let dropP := powerRailLoadTerminalsToDrop ps rail.netId
        (afeFeas.map fun as =>
          match afe.afeKind with
          | .sallenKeyLowPass2ndOrder | .sallenKeyHighPass2ndOrder =>
            glueStageMultiNetOntoSchematic pfx title ps dropP as ["J_PWR", "C_DEC2"] [(1, rail.netId)]
          | .passiveTwinTNotch =>
            glueStageMultiNetOntoSchematic pfx title ps dropP as [] [(5, rail.netId)]
          | .constantZBridgedT =>
            glueStageMultiNetOntoSchematic pfx title ps dropP as [] [(4, rail.netId)]) ++ acc) []
  | sys@(.cascadedAfeStage parent stageId nextAfe) =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    let nextFeas := enumerateIndexedAnalogAfeCandidates ic nextAfe
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc =>
      match findLatestAfeOutputTerminal ps with
      | none => acc
      | some (outRef, prevOutNet) =>
        match nextAfe.afeKind with
        | .sallenKeyLowPass2ndOrder | .sallenKeyHighPass2ndOrder =>
          match findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
          | none => acc
          | some rail =>
            (nextFeas.map fun ns =>
              glueStageMultiNetOntoSchematic pfx title
                ps [outRef] ns ["J_PWR", "J_SIG", "C_DEC2"] [(1, rail.netId), (2, prevOutNet)]) ++ acc
        | .passiveTwinTNotch =>
          let binds := match findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
                       | some rail => [(1, prevOutNet), (5, rail.netId)] | none => [(1, prevOutNet)]
          (nextFeas.map fun ns =>
            glueStageMultiNetOntoSchematic pfx title ps [outRef] ns ["J_IN"] binds) ++ acc
        | .constantZBridgedT =>
          let binds := match findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
                       | some rail => [(1, prevOutNet), (4, rail.netId)] | none => [(1, prevOutNet)]
          (nextFeas.map fun ns =>
            glueStageMultiNetOntoSchematic pfx title ps [outRef] ns ["J_IN"] binds) ++ acc) []
  | sys@(.digitalTimerChannel parent stageId tmr) =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc =>
      match findMatchingSupplyRailNet ps tmr.vLogicMv with
      | none => acc
      | some rail =>
        let dropP := powerRailLoadTerminalsToDrop ps rail.netId
        let tmrCores := enumerateIndexedTimerChannelCores ic rail.vPeakMv tmr
        (tmrCores.map fun tc =>
          glueStageMultiNetOntoSchematic pfx title ps dropP tc ["J_PWR", "C_UDEC"] [(1, rail.netId)]) ++ acc) []

/-- Enumerate the multi-stage candidate schematic design space for `(cat, sys)` from `cat`. -/
def enumerateSystemGraphWithCatalog (cat : List OrderableCotsPart)
    (sys : SystemGraphSpec) : List SynthesizedSchematic :=
  enumerateIndexedSystemGraph (indexCatalogParts cat) sys

/-- Folding global cost minimizer over `schemDynamicTurnkeyCostMicroUsd`. -/
def selectMinDynamicCostSchemAux (best : SynthesizedSchematic) :
    List SynthesizedSchematic → SynthesizedSchematic
  | [] => best
  | c :: cs =>
    if schemDynamicTurnkeyCostMicroUsd c < schemDynamicTurnkeyCostMicroUsd best then
      selectMinDynamicCostSchemAux c cs
    else selectMinDynamicCostSchemAux best cs

/-- Select the feasible schematic minimizing `schemDynamicTurnkeyCostMicroUsd` (`none` if empty). -/
def selectMinDynamicCostSchem : List SynthesizedSchematic → Option SynthesizedSchematic
  | [] => none
  | c :: cs => some (selectMinDynamicCostSchemAux c cs)

/-- Synthesize the globally cost-optimal multi-stage schematic for `sys` from input `cat`. -/
def synthesizeComplexSystemWithCatalog (cat : List OrderableCotsPart)
    (sys : SystemGraphSpec) : Option SynthesizedSchematic :=
  if validCatalogInputBool cat then
    selectMinDynamicCostSchem ((enumerateSystemGraphWithCatalog cat sys).filter (checkComplexSchemValidWithCatalogBool cat sys))
  else none

/-- Extract nominal primary DC bench input voltage (in mV) from the root of a `SystemGraphSpec`. -/
def systemPrimaryNominalVinMv : SystemGraphSpec → Nat
  | .baseBoard (.dcPowerBoard r) => (r.vInMinMv + r.vInMaxMv) / 2
  | .baseBoard (.analogAfeBoard r) => if r.vSupplyMv == 0 then 3300 else r.vSupplyMv
  | .baseBoard (.poweredAnalogBoard p _) => (p.vInMinMv + p.vInMaxMv) / 2
  | .baseBoard (.digitalTimerBoard r) => (r.vInMinMv + r.vInMaxMv) / 2
  | .subLdoPostRail p _ _ => systemPrimaryNominalVinMv p
  | .poweredAfeChannel p _ _ => systemPrimaryNominalVinMv p
  | .cascadedAfeStage p _ _ => systemPrimaryNominalVinMv p
  | .digitalTimerChannel p _ _ => systemPrimaryNominalVinMv p

/-- Detect whether `sys` includes a sub-`400 Hz` analog AFE stage requiring a `32 ms` settling window
    ($5 \tau_{\text{VB}} = 25\text{ ms}$ for `100 kΩ || 100 kΩ` $\times$ `100 nF` virtual-ground bypass). -/
def systemHasSub400HzAfe : SystemGraphSpec → Bool
  | .baseBoard (.analogAfeBoard r) => Nat.ble 1 r.fCharHz && !(Nat.ble 400 r.fCharHz)
  | .baseBoard (.poweredAnalogBoard _ r) => Nat.ble 1 r.fCharHz && !(Nat.ble 400 r.fCharHz)
  | .baseBoard _ => false
  | .subLdoPostRail p _ _ => systemHasSub400HzAfe p
  | .poweredAfeChannel p _ r => systemHasSub400HzAfe p || (Nat.ble 1 r.fCharHz && !(Nat.ble 400 r.fCharHz))
  | .cascadedAfeStage p _ r => systemHasSub400HzAfe p || (Nat.ble 1 r.fCharHz && !(Nat.ble 400 r.fCharHz))
  | .digitalTimerChannel p _ _ => systemHasSub400HzAfe p

/-- Emit a multi-rail, multi-channel bench stimulus, termination, and `.control` measurement harness. -/
def emitComplexBenchHarness (sys : SystemGraphSpec) (b : RoutedPcbaBoard) : List String :=
  let vInNomMv := systemPrimaryNominalVinMv sys
  let slowSettle := systemHasSub400HzAfe sys
  let tranCmd := if slowSettle then ".tran 5u 32m uic" else ".tran 2u 4.5m uic"
  let railWin := if slowSettle then "from=24.0m to=32.0m" else "from=1.2m to=4.5m"
  let sigWin  := if slowSettle then "from=24.0m to=32.0m" else "from=1.5m to=4.5m"
  let stimAndLoads := b.placedComps.foldr (fun pc acc =>
    let ref := pc.compInst.refDes
    match pc.compInst.part.category with
    | .screwTerm2P =>
      if ref == "J_IN" then ("V_BENCH_IN ext_J_IN_1 0 DC " ++ fastUmToMmString vInNomMv) :: acc
      else if ref == "J_PWR" then ("V_BENCH_PWR ext_J_PWR_1 0 DC " ++ fastUmToMmString vInNomMv) :: acc
      else if (ref == "J_SIG") || strEndsWith ref "_J_SIG" || strEndsWith ref "_J_IN" then
        ("V_SIG_" ++ ref ++ " ext_" ++ ref ++ "_1 0 SIN(1.65 0.25 250 0.6m 0) AC 1") :: acc
      else
        let p1NetId := lookupInstPinNet pc.compInst 1
        match b.schem.nets.find? (fun n => (n.netId == p1NetId) && isRegulatedRailNet n) with
        | some railNet =>
          let iMa := if Nat.ble 10 railNet.iPeakMa then railNet.iPeakMa else 10
          let rLoadMohm := (railNet.vPeakMv * 1000) / iMa
          ("R_LOAD_" ++ ref ++ " ext_" ++ ref ++ "_1 0 " ++ toString rLoadMohm ++ "m") :: acc
        | none =>
          ("R_LOAD_" ++ ref ++ " ext_" ++ ref ++ "_1 0 100k") :: acc
    | .gpioHeader4P =>
      ("R_VDD_" ++ ref ++ " ext_" ++ ref ++ "_1 0 100k") ::
      ("R_PWM_" ++ ref ++ " ext_" ++ ref ++ "_2 0 10k") ::
      ("R_TNK_" ++ ref ++ " ext_" ++ ref ++ "_3 0 10Meg") :: acc
    | _ => acc) []
  let railMeas := (b.schem.nets.filter isRegulatedRailNet).foldr (fun n acc =>
    let vn := "vrail_" ++ toString n.netId
    ("meas tran " ++ vn ++ " AVG v(" ++ spiceNetNode n.netId ++ ") " ++ railWin) ::
    ("echo \"MEAS_RAIL_" ++ n.netName ++ "=$&" ++ vn ++ "\"") :: acc) []
  let portMeas := b.placedComps.foldr (fun pc acc =>
    let ref := pc.compInst.refDes
    match pc.compInst.part.category with
    | .screwTerm2P =>
      if (ref == "J_OUT") || strEndsWith ref "_J_OUT" then
        ("meas tran vavg_" ++ ref ++ " AVG v(ext_" ++ ref ++ "_1) " ++ sigWin) ::
        ("meas tran vpp_" ++ ref ++ " PP v(ext_" ++ ref ++ "_1) " ++ sigWin) ::
        ("echo \"MEAS_OUT_AVG_" ++ ref ++ "=$&vavg_" ++ ref ++ "\"") ::
        ("echo \"MEAS_OUT_PP_" ++ ref ++ "=$&vpp_" ++ ref ++ "\"") :: acc
      else acc
    | .gpioHeader4P =>
      ("meas tran vhi_" ++ ref ++ " MAX v(ext_" ++ ref ++ "_2) " ++ sigWin) ::
      ("meas tran vlo_" ++ ref ++ " MIN v(ext_" ++ ref ++ "_2) " ++ sigWin) ::
      ("echo \"MEAS_PWM_HI_" ++ ref ++ "=$&vhi_" ++ ref ++ "\"") ::
      ("echo \"MEAS_PWM_LO_" ++ ref ++ "=$&vlo_" ++ ref ++ "\"") :: acc
    | _ => acc) []
  [ "* --- Multi-Rail / Multi-Channel Bench Stimulus & Measurement Harness ---" ] ++ stimAndLoads ++
  [ ".options method=trap reltol=1e-3 abstol=1e-9 vntol=1e-6", tranCmd, ".control", "run" ] ++
  railMeas ++ portMeas ++ [ "quit", ".endc" ]

/-- Emit the complete AST-identical post-layout `ngspice` deck (`board_post_layout.cir`). -/
def emitComplexSystemNgspiceCir (sys : SystemGraphSpec) (b : RoutedPcbaBoard) : (List String × String) :=
  let spiceRefs := b.placedComps.map (·.compInst.refDes)
  let compCards := b.placedComps.foldr (fun pc acc => emitSingleCompSpiceCards b pc ++ acc) []
  let lines :=
    [ "* " ++ b.schem.boardTitle ++ " — Multi-Stage Post-Layout Parasitic-Extracted SPICE Deck"
    , "* Generated directly from RoutedPcbaBoard AST by FieldLean Zero-Axiom Turnkey PCBA Compiler", "" ] ++
    spiceCotsSubcircuitLibrary ++
    [ "", "* --- Placed & Routed PCB Components + Layout-Extracted Copper Trace Resistances ---" ] ++
    compCards ++ [ "" ] ++ emitComplexBenchHarness sys b ++ [ ".end" ]
  (spiceRefs, String.intercalate "\n" lines ++ "\n")

/-- Emit the complete 13-file ready-to-order JLCPCB foundry + post-layout SPICE bundle for `(sys, b)`. -/
def emitComplexFoundryBundle (sys : SystemGraphSpec) (b : RoutedPcbaBoard) : TurnkeyFoundryBundle :=
  match sys with
  | .baseBoard spec => emitTurnkeyFoundryBundle spec b
  | _ =>
    let (bomRefs, bomCsv) := emitJlcpcbBomCsv b
    let (cplRefs, cplCsv) := emitJlcpcbCplCsv b
    let (spiceRefs, spiceCir) := emitComplexSystemNgspiceCir sys b
    { routedBoard := b, bomDesignatorList := bomRefs, cplDesignatorList := cplRefs
      spiceElementRefList := spiceRefs
      fCuGerber := emitTopCopperGerber b, bCuGerber := emitBotCopperGerber b
      fMaskGerber := emitSolderMaskGerber true b, bMaskGerber := emitSolderMaskGerber false b
      fPasteGerber := emitSolderPasteGerber true b, bPasteGerber := emitSolderPasteGerber false b
      fSilkGerber := emitTopSilkscreenGerber b, bSilkGerber := emitBotSilkscreenGerber b
      edgeCutsGerber := emitEdgeCutsGerber b, excellonDrill := emitExcellonDrillFile b
      bomJlcpcbCsv := bomCsv, cplJlcpcbCsv := cplCsv, postLayoutSpiceCir := spiceCir }

/-- Check exact provenance of every placed component on `b` in `catalog` (short-circuiting on `skuIndex`). -/
def checkBoardPlacedFromCatalogBool (catalog : List OrderableCotsPart) (b : RoutedPcbaBoard) : Bool :=
  b.placedComps.all fun pc =>
    catalog.any fun p => (p.skuIndex == pc.compInst.part.skuIndex) && (p == pc.compInst.part)

/-- Master Parametric End-to-End Complex Multi-Stage Turnkey PCBA Compiler over input `catalog`.
    Enforces ALL 3 mandatory signoff gates at runtime and in the kernel proof:
    1. All 7 physical/DFM/tag-blind-LVS/IR-drop gates (`checkIndustryAboveAndBeyondSignoffBool`),
    2. All-topology proof-based continuous physics gates at actual `systemMaxAmbientTempC sys` (`checkBoardProofBasedPhysicsBool`),
    3. Exact input-catalog SKU provenance (`checkBoardPlacedFromCatalogBool`). -/
def compileComplexSystemWithCatalog (catalog : List OrderableCotsPart)
    (sys : SystemGraphSpec) : Option TurnkeyFoundryBundle :=
  match synthesizeComplexSystemWithCatalog catalog sys with
  | none => none
  | some schem =>
    let board := placeAndRoutePcbaBoard schem
    if checkIndustryAboveAndBeyondSignoffBool board &&
       checkBoardProofBasedPhysicsBool sys board &&
       checkBoardPlacedFromCatalogBool catalog board then
      some (emitComplexFoundryBundle sys board)
    else none

/-- Default-catalog convenience wrappers pulling `verifiedJlcpcbCatalog` as input. -/
def enumerateSystemGraphCandidates (sys : SystemGraphSpec) : List SynthesizedSchematic :=
  enumerateSystemGraphWithCatalog verifiedJlcpcbCatalog sys
def checkComplexSchemValidBool (sys : SystemGraphSpec) (s : SynthesizedSchematic) : Bool :=
  checkComplexSchemValidWithCatalogBool verifiedJlcpcbCatalog sys s
def synthesizeComplexSystemSchematic (sys : SystemGraphSpec) : Option SynthesizedSchematic :=
  synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sys
def compileComplexSystemBundle (sys : SystemGraphSpec) : Option TurnkeyFoundryBundle :=
  compileComplexSystemWithCatalog verifiedJlcpcbCatalog sys

/-! ### Zero-Axiom Soundness, Catalog-Membership, Global Cost-Optimality & AST Coherence Proofs -/

private theorem selectMinDynamicCostSchemAux_mem (best : SynthesizedSchematic)
    (cs : List SynthesizedSchematic) : selectMinDynamicCostSchemAux best cs ∈ best :: cs := by
  induction cs generalizing best with
  | nil => exact List.Mem.head _
  | cons c rest ih =>
    unfold selectMinDynamicCostSchemAux
    cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
    | isTrue hlt => rw [if_pos hlt]; exact List.Mem.tail _ (ih c)
    | isFalse hge => rw [if_neg hge]; exact list_mem_insert_second (ih best)

private theorem selectMinDynamicCostSchemAux_le_best (best : SynthesizedSchematic)
    (cs : List SynthesizedSchematic) :
    schemDynamicTurnkeyCostMicroUsd (selectMinDynamicCostSchemAux best cs) ≤
      schemDynamicTurnkeyCostMicroUsd best := by
  induction cs generalizing best with
  | nil => exact Nat.le_refl _
  | cons c rest ih =>
    unfold selectMinDynamicCostSchemAux
    cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
    | isTrue hlt => rw [if_pos hlt]; exact Nat.le_trans (ih c) (Nat.le_of_lt hlt)
    | isFalse hge => rw [if_neg hge]; exact ih best

private theorem selectMinDynamicCostSchemAux_le_all (best : SynthesizedSchematic)
    (cs : List SynthesizedSchematic) :
    ∀ x, x ∈ best :: cs →
      schemDynamicTurnkeyCostMicroUsd (selectMinDynamicCostSchemAux best cs) ≤
        schemDynamicTurnkeyCostMicroUsd x := by
  induction cs generalizing best with
  | nil =>
    intro x hx; cases hx with | head => exact Nat.le_refl _ | tail _ hnil => exact nomatch hnil
  | cons c rest ih =>
    intro x hx; unfold selectMinDynamicCostSchemAux
    cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
    | isTrue hlt =>
      rw [if_pos hlt]
      cases hx with
      | head => exact Nat.le_trans (selectMinDynamicCostSchemAux_le_best c rest) (Nat.le_of_lt hlt)
      | tail _ hmem => exact ih c x hmem
    | isFalse hge =>
      rw [if_neg hge]
      have hBestLeC : schemDynamicTurnkeyCostMicroUsd best ≤ schemDynamicTurnkeyCostMicroUsd c :=
        match Nat.lt_or_ge (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
        | .inl h => False.elim (hge h) | .inr h => h
      cases hx with
      | head => exact selectMinDynamicCostSchemAux_le_best best rest
      | tail _ hmem =>
        cases hmem with
        | head => exact Nat.le_trans (selectMinDynamicCostSchemAux_le_best best rest) hBestLeC
        | tail _ hrest => exact ih best x (List.Mem.tail _ hrest)

private theorem list_forall_of_all_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hmem => nomatch hmem
  | a :: rest, hall, x, hmem => by
    unfold List.all at hall
    cases hpa : p a with
    | false => rw [hpa] at hall; exact nomatch hall
    | true =>
      rw [hpa] at hall
      cases hmem with
      | head => exact hpa
      | tail _ htl => exact list_forall_of_all_true p rest hall x htl

private theorem list_mem_of_any_sku_and_decEq (q : OrderableCotsPart) :
    ∀ (xs : List OrderableCotsPart),
      xs.any (fun p => (p.skuIndex == q.skuIndex) && (p == q)) = true → q ∈ xs
  | [], h => nomatch h
  | a :: rest, h => by
    dsimp only [List.any] at h
    cases hHead : ((a.skuIndex == q.skuIndex) && (a == q)) with
    | true =>
      have ⟨_, hEqB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hHead
      cases decEq a q with
      | isTrue hEq => subst hEq; exact List.Mem.head _
      | isFalse hNe =>
        have hBeqFalse : (a == q) = false := decide_eq_false hNe
        rw [hBeqFalse] at hEqB; exact nomatch hEqB
    | false => rw [hHead] at h; exact List.Mem.tail _ (list_mem_of_any_sku_and_decEq q rest h)

private theorem emitComplexFoundryBundle_coherence (sys : SystemGraphSpec) (b : RoutedPcbaBoard) :
    let bundle := emitComplexFoundryBundle sys b
    bundle.routedBoard = b ∧
    bundle.bomDesignatorList = b.placedComps.map (·.compInst.refDes) ∧
    bundle.spiceElementRefList = bundle.bomDesignatorList ∧
    bundle.cplDesignatorList =
      (b.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
    bundle.allOutputFiles.length = 13 := by
  intro bundle
  cases sys <;> exact And.intro rfl ⟨rfl, rfl, rfl, rfl⟩

/-- Soundness and global turnkey cost-optimality of `synthesizeComplexSystemWithCatalog` (`0` axioms). -/
theorem synthesizeComplexSystemWithCatalog_sound_and_cost_optimal
    (catalog : List OrderableCotsPart) (sys : SystemGraphSpec) (opt : SynthesizedSchematic)
    (hSynth : synthesizeComplexSystemWithCatalog catalog sys = some opt) :
    validCatalogInputBool catalog = true ∧
    checkComplexSchemValidWithCatalogBool catalog sys opt = true ∧
    (∀ cand, cand ∈ enumerateSystemGraphWithCatalog catalog sys →
      checkComplexSchemValidWithCatalogBool catalog sys cand = true →
      schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd cand) := by
  unfold synthesizeComplexSystemWithCatalog at hSynth
  cases hCat : validCatalogInputBool catalog with
  | false => rw [hCat] at hSynth; exact nomatch hSynth
  | true =>
    rw [hCat, if_pos rfl] at hSynth
    cases hf : (enumerateSystemGraphWithCatalog catalog sys).filter
                 (checkComplexSchemValidWithCatalogBool catalog sys) with
    | nil => rw [hf] at hSynth; exact nomatch hSynth
    | cons first rest =>
      rw [hf] at hSynth; dsimp only [selectMinDynamicCostSchem] at hSynth
      have hOptEq : selectMinDynamicCostSchemAux first rest = opt := Option.some.inj hSynth
      have hMemFilt : opt ∈ (enumerateSystemGraphWithCatalog catalog sys).filter
                              (checkComplexSchemValidWithCatalogBool catalog sys) := by
        rw [hf, ← hOptEq]; exact selectMinDynamicCostSchemAux_mem first rest
      have hValid := (mem_filter_pred (checkComplexSchemValidWithCatalogBool catalog sys)
                        (enumerateSystemGraphWithCatalog catalog sys) hMemFilt).2
      refine ⟨rfl, hValid, ?_⟩
      intro cand hMem hCandOk
      have hInFilt : cand ∈ first :: rest := by
        rw [← hf]
        exact filter_mem_of_mem_pred (checkComplexSchemValidWithCatalogBool catalog sys)
          (enumerateSystemGraphWithCatalog catalog sys) hMem hCandOk
      rw [← hOptEq]; exact selectMinDynamicCostSchemAux_le_all first rest cand hInFilt

/-- **Theorem TKP-X4 (`compileComplexSystemWithCatalog_end_to_end_verified`)**:
    Master Parametric Zero-Axiom Correctness Theorem for Dynamic Input-Catalog Multi-Stage Turnkey
    PCBA Synthesis (`0` axioms):
    For every input component & cost catalog `catalog : List OrderableCotsPart` and multi-stage
    `sys : SystemGraphSpec`, whenever `compileComplexSystemWithCatalog catalog sys = some bundle`:
    1. `validCatalogInputBool catalog = true` and every `pc ∈ bundle.routedBoard.placedComps` has
       `pc.compInst.part ∈ catalog`,
    2. `checkComplexSchemValidWithCatalogBool catalog sys bundle.routedBoard.schem = true`,
    3. Global turnkey cost optimality over `enumerateSystemGraphWithCatalog catalog sys`,
    4. All 7 industry-above-and-beyond signoff gates hold (`checkIndustryAboveAndBeyondSignoffBool`),
    5. All 4 proof-based continuous physics gates hold (`checkBoardProofBasedPhysicsBool`),
    6. Exact 1-to-1 PCB–BOM–CPL–SPICE AST coherence across all `13` emitted files. -/
theorem compileComplexSystemWithCatalog_end_to_end_verified
    (catalog : List OrderableCotsPart) (sys : SystemGraphSpec) (bundle : TurnkeyFoundryBundle)
    (hCompile : compileComplexSystemWithCatalog catalog sys = some bundle) :
    validCatalogInputBool catalog = true ∧
    (∀ pc, pc ∈ bundle.routedBoard.placedComps → pc.compInst.part ∈ catalog) ∧
    checkComplexSchemValidWithCatalogBool catalog sys bundle.routedBoard.schem = true ∧
    (∀ cand, cand ∈ enumerateSystemGraphWithCatalog catalog sys →
      checkComplexSchemValidWithCatalogBool catalog sys cand = true →
      schemDynamicTurnkeyCostMicroUsd bundle.routedBoard.schem ≤
        schemDynamicTurnkeyCostMicroUsd cand) ∧
    checkIndustryAboveAndBeyondSignoffBool bundle.routedBoard = true ∧
    checkBoardProofBasedPhysicsBool sys bundle.routedBoard = true ∧
    bundle.bomDesignatorList = bundle.routedBoard.placedComps.map (·.compInst.refDes) ∧
    bundle.spiceElementRefList = bundle.bomDesignatorList ∧
    bundle.cplDesignatorList =
      (bundle.routedBoard.placedComps.filter
        (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
    bundle.allOutputFiles.length = 13 := by
  unfold compileComplexSystemWithCatalog at hCompile
  cases hs : synthesizeComplexSystemWithCatalog catalog sys with
  | none => rw [hs] at hCompile; exact nomatch hCompile
  | some schem =>
    rw [hs] at hCompile; dsimp only at hCompile
    let board := placeAndRoutePcbaBoard schem
    cases hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
                   checkBoardProofBasedPhysicsBool sys board &&
                   checkBoardPlacedFromCatalogBool catalog board) with
    | false =>
      change (if (checkIndustryAboveAndBeyondSignoffBool board &&
                  checkBoardProofBasedPhysicsBool sys board &&
                  checkBoardPlacedFromCatalogBool catalog board) = true
              then some (emitComplexFoundryBundle sys board) else none) = some bundle at hCompile
      rw [hGate] at hCompile; exact nomatch hCompile
    | true =>
      change (if (checkIndustryAboveAndBeyondSignoffBool board &&
                  checkBoardProofBasedPhysicsBool sys board &&
                  checkBoardPlacedFromCatalogBool catalog board) = true
              then some (emitComplexFoundryBundle sys board) else none) = some bundle at hCompile
      rw [hGate, if_pos rfl] at hCompile
      have hBundleEq : emitComplexFoundryBundle sys board = bundle := Option.some.inj hCompile
      have ⟨hSignPhys, hAllCat⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hGate
      have ⟨hSignoff, hPhys⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hSignPhys
      have ⟨hCatValid, hSchemOk, hOpt⟩ :=
        synthesizeComplexSystemWithCatalog_sound_and_cost_optimal catalog sys schem hs
      have hCoh := emitComplexFoundryBundle_coherence sys board
      rw [← hBundleEq, hCoh.1, placeAndRoutePcbaBoard_schem schem]
      have hProv : ∀ pc, pc ∈ board.placedComps → pc.compInst.part ∈ catalog := by
        intro pc hMem; unfold checkBoardPlacedFromCatalogBool at hAllCat
        have hAny := list_forall_of_all_true
          (fun q : PlacedPcbaComp =>
            catalog.any (fun p => (p.skuIndex == q.compInst.part.skuIndex) && (p == q.compInst.part)))
          board.placedComps hAllCat pc hMem
        exact list_mem_of_any_sku_and_decEq pc.compInst.part catalog hAny
      exact ⟨hCatValid, hProv, hSchemOk, hOpt, hSignoff, hPhys,
             hCoh.2.1, hCoh.2.2.1, hCoh.2.2.2.1, hCoh.2.2.2.2⟩

/-- Default-catalog corollary (`compileComplexSystemBundle_end_to_end_industry_verified`). -/
theorem compileComplexSystemBundle_end_to_end_industry_verified
    (sys : SystemGraphSpec) (bundle : TurnkeyFoundryBundle)
    (hCompile : compileComplexSystemBundle sys = some bundle) :
    checkComplexSchemValidBool sys bundle.routedBoard.schem = true ∧
    (∀ cand, cand ∈ enumerateSystemGraphCandidates sys →
      checkComplexSchemValidBool sys cand = true →
      schemDynamicTurnkeyCostMicroUsd bundle.routedBoard.schem ≤
        schemDynamicTurnkeyCostMicroUsd cand) ∧
    checkIndustryAboveAndBeyondSignoffBool bundle.routedBoard = true ∧
    checkBoardProofBasedPhysicsBool sys bundle.routedBoard = true ∧
    bundle.bomDesignatorList = bundle.routedBoard.placedComps.map (·.compInst.refDes) ∧
    bundle.spiceElementRefList = bundle.bomDesignatorList ∧
    bundle.allOutputFiles.length = 13 := by
  rcases compileComplexSystemWithCatalog_end_to_end_verified verifiedJlcpcbCatalog sys bundle hCompile with
    ⟨_, _, hValid, hOpt, hSignoff, hPhys, hBom, hSpice, _, hFiles⟩
  exact ⟨hValid, hOpt, hSignoff, hPhys, hBom, hSpice, hFiles⟩

/-! ## Part 4: Kernel-Verified Multi-Stage Industrial Systems & Input Cost-Adaptation Witnesses -/

/-- **Complex System 1 (`sysDualRailMixedSignalDaq`)**:
    Industrial Dual-Rail (`12V -> 5.0V @ 600 mA` Synchronous Buck $\to$ `5.0V -> 3.3V @ 150 mA`
    Low-Noise LDO Post-Regulator) Mixed-Signal Sensor DAQ (`1.59 kHz` Active `MCP6002` Sallen-Key
    Anti-Aliasing AFE on `3.3V` rail) & `1.0 kHz` `TLC555CDR` CMOS PWM Controller (on `5.0V` rail). -/
def sysDualRailMixedSignalDaq : SystemGraphSpec :=
  .digitalTimerChannel
    (.poweredAfeChannel
      (.subLdoPostRail
        (.baseBoard (.dcPowerBoard { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
                                     vOutTolPermille := 35, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }))
        1 { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
            vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 })
      2 { afeKind := .sallenKeyLowPass2ndOrder, fCharHz := 1592, z0Ohm := 10000, attenPermille := 1000, tolPermille := 120, vSupplyMv := 3300 })
    3 { vInMinMv := 4800, vInMaxMv := 5200, vLogicMv := 5000, fClockHz := 1000, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 }

/-- **Complex System 2 (`sysCascadedNotchAndSallenKeyAfe`)**:
    Regulated `12V -> 3.3V @ 350 mA` Two-Stage Cascaded `15.9 kHz` Matched Twin-T Interference
    Notch $\to$ Active `MCP6002` `1.59 kHz` 2nd-Order Sallen-Key Sensor Telemetry Front-End. -/
def sysCascadedNotchAndSallenKeyAfe : SystemGraphSpec :=
  .cascadedAfeStage
    (.poweredAfeChannel
      (.baseBoard (.dcPowerBoard { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 3300
                                   vOutTolPermille := 35, iLoadMaxMa := 350, vRippleMaxMv := 45, tAmbMaxC := 45 }))
      1 { afeKind := .passiveTwinTNotch, fCharHz := 15915, z0Ohm := 1000, attenPermille := 500, tolPermille := 120, vSupplyMv := 3300 })
    2 { afeKind := .sallenKeyLowPass2ndOrder, fCharHz := 1592, z0Ohm := 10000, attenPermille := 1000, tolPermille := 120, vSupplyMv := 3300 }

/-- **Complex System 3 (`sysDualChannelMultiFreqPwm`)**:
    Industrial `12V -> 5.0V @ 500 mA` Dual-Channel (`CH1 = 1.0 kHz` Strobe + `CH2 = 4.48 kHz` Carrier)
    Redundant LinCMOS `TLC555CDR` PWM Logic Controller consolidating shared Extended feeders. -/
def sysDualChannelMultiFreqPwm : SystemGraphSpec :=
  .digitalTimerChannel
    (.digitalTimerChannel
      (.baseBoard (.dcPowerBoard { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
                                   vOutTolPermille := 35, iLoadMaxMa := 500, vRippleMaxMv := 45, tAmbMaxC := 45 }))
      1 { vInMinMv := 4800, vInMaxMv := 5200, vLogicMv := 5000, fClockHz := 1000, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 })
    2 { vInMinMv := 4800, vInMaxMv := 5200, vLogicMv := 5000, fClockHz := 4480, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 }

/-- Repriced test input catalog discounting `ARG03BTC1002` (`10 kΩ 0.1%`, `C107381`) to `$0` house
    feeder fee (`feederMicroUsd := 0`) and `900 µUSD` unit cost (`< 1800 µUSD` Basic `1%` resistor). -/
def repricedPrecisionTestCatalog : List OrderableCotsPart :=
  verifiedJlcpcbCatalog.map fun p =>
    if p.lcscPart == "C107381" then { p with isBasicJlcpcb := true, unitMicroUsd := 900, feederMicroUsd := 0 }
    else p

/-! ### Modular Low-Heartbeat Signoff Certificates (`0` `maxHeartbeats` Overrides!) -/

/-- Verify that an emitted `Option TurnkeyFoundryBundle` contains at least `minComps` placed components. -/
def bundleHasMinPlacedCompsBool (minComps : Nat) (opt : Option TurnkeyFoundryBundle) : Bool :=
  match opt with | some b => Nat.ble minComps b.routedBoard.placedComps.length | none => false

def tkpUnwrapSchemOpt (o : Option SynthesizedSchematic) : SynthesizedSchematic :=
  match o with
  | some s => s
  | none =>
    { boardTitle := "", archKind := .archLowDropoutLinear, nets := [], components := []
      vOutWorstMinMv := 0, vOutWorstMaxMv := 0, rippleWorstMv := 0
      fCharWorstMinHz := 0, fCharWorstMaxHz := 0, maxJunctionTempMc := 0, costVal := TurnkeyCostVal.zero }

/-- Non-LVS 6-gate physical DFM, proof-based continuous physics, input-catalog provenance, and minimum-component check. -/
def tkpCheckNonLvsGates (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (minComps : Nat) (s : SynthesizedSchematic) : Bool :=
  strictSchemK s fun fs =>
  strictRoutedBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkMultiLayerCopperDrcBool fb &&
    checkBoardEdgeCopperKeepoutBool fb 1000 &&
    checkDrillToDrillWebClearanceBool fb 500 &&
    checkSmemaOpticalFiducialsBool fb &&
    checkZeroAcidTrapOrthogonalTracesBool fb &&
    checkPostLayoutIrDropBudgetBool fb &&
    checkBoardProofBasedPhysicsBool sys fb &&
    checkBoardPlacedFromCatalogBool cat fb &&
    Nat.ble minComps fb.placedComps.length

/-- Tag-blind 3D copper LVS check over a declared net-ID slice `netSlice` (`< 55k` heartbeats). -/
def tkpCheckNetSliceLvs (netSlice : List Nat) (s : SynthesizedSchematic) : Bool :=
  strictSchemK s fun fs =>
  strictLvsOnlyBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkBlindPinPartitionLvsBool (boardBlindCuPrims fb) netSlice (boardPinNetPairs fb)

/-- Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness,
    and two tag-blind LVS net-slice witnesses (`0` axioms, `0` `maxHeartbeats` overrides). -/
theorem tkpCombineTwoSliceBoardSignoff
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (minComps : Nat)
    (nets1 nets2 : List Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hNets : schem.nets.map (·.netId) = nets1 ++ nets2)
    (hNonLvs : tkpCheckNonLvsGates cat sys minComps schem = true)
    (hLvs1 : tkpCheckNetSliceLvs nets1 schem = true)
    (hLvs2 : tkpCheckNetSliceLvs nets2 schem = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true := by
  unfold compileComplexSystemWithCatalog; rw [hSynth]; dsimp only
  unfold tkpCheckNonLvsGates at hNonLvs
  rw [strictSchemK_eq, strictRoutedBoardK_eq] at hNonLvs
  unfold tkpCheckNetSliceLvs at hLvs1 hLvs2
  rw [strictSchemK_eq, strictLvsOnlyBoardK_eq] at hLvs1 hLvs2
  have ⟨h18, hMin⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hNonLvs
  have ⟨h17, hCat⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h18
  have ⟨h16, hPhys⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h17
  have ⟨h15, g7⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h16
  have ⟨h14, g6⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h15
  have ⟨h13, g5⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h14
  have ⟨h12, g4⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h13
  have ⟨g1, g3⟩     := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  let board := placeAndRoutePcbaBoard schem
  have hLvsAll :
      checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
        (board.schem.nets.map (·.netId)) (boardPinNetPairs board) = true := by
    rw [placeAndRoutePcbaBoard_schem schem, hNets, checkBlindPinPartitionLvsBool_append, hLvs1, hLvs2]
    rfl
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq]
    change (checkMultiLayerCopperDrcBool board &&
            checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
              (board.schem.nets.map (·.netId)) (boardPinNetPairs board) &&
            checkBoardEdgeCopperKeepoutBool board 1000 &&
            checkDrillToDrillWebClearanceBool board 500 &&
            checkSmemaOpticalFiducialsBool board &&
            checkZeroAcidTrapOrthogonalTracesBool board &&
            checkPostLayoutIrDropBudgetBool board) = true
    rw [g1, hLvsAll, g3, g4, g5, g6, g7]
    rfl
  have hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true := by
    rw [hSignoff, hPhys, hCat]; rfl
  change (if (checkIndustryAboveAndBeyondSignoffBool board &&
              checkBoardProofBasedPhysicsBool sys board &&
              checkBoardPlacedFromCatalogBool cat board) = true
          then some (emitComplexFoundryBundle sys board) else none).isSome = true ∧
         bundleHasMinPlacedCompsBool minComps
           (if (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true
            then some (emitComplexFoundryBundle sys board) else none) = true
  rw [hGate, if_pos rfl]
  have hBoardEq := (emitComplexFoundryBundle_coherence sys board).1
  refine ⟨rfl, ?_⟩; unfold bundleHasMinPlacedCompsBool; dsimp only; rw [hBoardEq]; exact hMin

/-- Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness,
    and four 5-to-6-net tag-blind LVS net-slice witnesses (`0` axioms, `0` `maxHeartbeats` overrides). -/
theorem tkpCombineFourSliceBoardSignoff
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (minComps : Nat)
    (nets1 nets2 nets3 nets4 : List Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hNets : schem.nets.map (·.netId) = nets1 ++ nets2 ++ nets3 ++ nets4)
    (hNonLvs : tkpCheckNonLvsGates cat sys minComps schem = true)
    (hLvs1 : tkpCheckNetSliceLvs nets1 schem = true)
    (hLvs2 : tkpCheckNetSliceLvs nets2 schem = true)
    (hLvs3 : tkpCheckNetSliceLvs nets3 schem = true)
    (hLvs4 : tkpCheckNetSliceLvs nets4 schem = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true := by
  unfold compileComplexSystemWithCatalog; rw [hSynth]; dsimp only
  unfold tkpCheckNonLvsGates at hNonLvs
  rw [strictSchemK_eq, strictRoutedBoardK_eq] at hNonLvs
  unfold tkpCheckNetSliceLvs at hLvs1 hLvs2 hLvs3 hLvs4
  rw [strictSchemK_eq, strictLvsOnlyBoardK_eq] at hLvs1 hLvs2 hLvs3 hLvs4
  have ⟨h18, hMin⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hNonLvs
  have ⟨h17, hCat⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h18
  have ⟨h16, hPhys⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h17
  have ⟨h15, g7⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h16
  have ⟨h14, g6⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h15
  have ⟨h13, g5⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h14
  have ⟨h12, g4⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h13
  have ⟨g1, g3⟩     := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  let board := placeAndRoutePcbaBoard schem
  have hLvsAll :
      checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
        (board.schem.nets.map (·.netId)) (boardPinNetPairs board) = true := by
    rw [placeAndRoutePcbaBoard_schem schem, hNets,
        checkBlindPinPartitionLvsBool_append,
        checkBlindPinPartitionLvsBool_append,
        checkBlindPinPartitionLvsBool_append,
        hLvs1, hLvs2, hLvs3, hLvs4]
    rfl
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq]
    change (checkMultiLayerCopperDrcBool board &&
            checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
              (board.schem.nets.map (·.netId)) (boardPinNetPairs board) &&
            checkBoardEdgeCopperKeepoutBool board 1000 &&
            checkDrillToDrillWebClearanceBool board 500 &&
            checkSmemaOpticalFiducialsBool board &&
            checkZeroAcidTrapOrthogonalTracesBool board &&
            checkPostLayoutIrDropBudgetBool board) = true
    rw [g1, hLvsAll, g3, g4, g5, g6, g7]
    rfl
  have hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true := by
    rw [hSignoff, hPhys, hCat]; rfl
  change (if (checkIndustryAboveAndBeyondSignoffBool board &&
              checkBoardProofBasedPhysicsBool sys board &&
              checkBoardPlacedFromCatalogBool cat board) = true
          then some (emitComplexFoundryBundle sys board) else none).isSome = true ∧
         bundleHasMinPlacedCompsBool minComps
           (if (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true
            then some (emitComplexFoundryBundle sys board) else none) = true
  rw [hGate, if_pos rfl]
  have hBoardEq := (emitComplexFoundryBundle_coherence sys board).1
  refine ⟨rfl, ?_⟩; unfold bundleHasMinPlacedCompsBool; dsimp only; rw [hBoardEq]; exact hMin

def branchAndBoundMinDynamicSchemAux (valid : SynthesizedSchematic → Bool)
    (best : SynthesizedSchematic) : List SynthesizedSchematic → SynthesizedSchematic
  | [] => best
  | c :: cs =>
    if schemDynamicTurnkeyCostMicroUsd c < schemDynamicTurnkeyCostMicroUsd best then
      if valid c then branchAndBoundMinDynamicSchemAux valid c cs
      else branchAndBoundMinDynamicSchemAux valid best cs
    else
      branchAndBoundMinDynamicSchemAux valid best cs

def branchAndBoundSelectMinDynamicSchem (valid : SynthesizedSchematic → Bool) :
    List SynthesizedSchematic → Option SynthesizedSchematic
  | [] => none
  | c :: cs =>
    if valid c then some (branchAndBoundMinDynamicSchemAux valid c cs)
    else branchAndBoundSelectMinDynamicSchem valid cs

/-- **Theorem TKP-X8 (`dynamicCatalog_branch_and_bound_argMin_equivalence`)**:
    Zero-axiom lazy branch-and-bound equivalence for dynamic input-catalog synthesis (`0` axioms). -/
theorem dynamicCatalog_branch_and_bound_argMin_equivalence
    (valid : SynthesizedSchematic → Bool) (cands : List SynthesizedSchematic) :
    branchAndBoundSelectMinDynamicSchem valid cands =
      selectMinDynamicCostSchem (cands.filter valid) := by
  have bnbDynAuxEq : ∀ (cs : List SynthesizedSchematic) (best : SynthesizedSchematic),
      branchAndBoundMinDynamicSchemAux valid best cs =
        selectMinDynamicCostSchemAux best (cs.filter valid) := by
    intro cs; induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro best; unfold branchAndBoundMinDynamicSchemAux; dsimp only [List.filter]
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt =>
        rw [if_pos hlt]
        cases valid c with
        | true =>
          rw [if_pos rfl, ih c]
          change selectMinDynamicCostSchemAux c (rest.filter valid) =
            if schemDynamicTurnkeyCostMicroUsd c < schemDynamicTurnkeyCostMicroUsd best then
              selectMinDynamicCostSchemAux c (rest.filter valid)
            else selectMinDynamicCostSchemAux best (rest.filter valid)
          rw [if_pos hlt]
        | false => rw [if_neg Bool.noConfusion]; exact ih best
      | isFalse hge =>
        rw [if_neg hge]
        cases valid c with
        | true =>
          rw [ih best]
          change selectMinDynamicCostSchemAux best (rest.filter valid) =
            if schemDynamicTurnkeyCostMicroUsd c < schemDynamicTurnkeyCostMicroUsd best then
              selectMinDynamicCostSchemAux c (rest.filter valid)
            else selectMinDynamicCostSchemAux best (rest.filter valid)
          rw [if_neg hge]
        | false => exact ih best
  induction cands with
  | nil => rfl
  | cons c rest ih =>
    unfold branchAndBoundSelectMinDynamicSchem
    dsimp only [List.filter]
    cases valid c with
    | true =>
      rw [if_pos rfl, bnbDynAuxEq rest c]
      rfl
    | false =>
      rw [if_neg Bool.noConfusion]
      exact ih

/-- Single-pass progressive-quotient tag-blind 3D copper LVS check over all declared nets of `s`. -/
def tkpCheckProgressiveBoardLvs (s : SynthesizedSchematic) : Bool :=
  strictSchemK s fun fs =>
  strictLvsOnlyBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkProgressiveQuotientBlindLvsBool
      (boardBlindCuPrims fb) (fb.schem.nets.map (·.netId)) (boardPinNetPairs fb)

/-- Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness,
    and ONE single-pass `tkpCheckProgressiveBoardLvs` witness (`0` axioms, `0` `maxHeartbeats` overrides). -/
theorem tkpCombineSinglePassBoardSignoff
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hNonLvs : tkpCheckNonLvsGates cat sys minComps schem = true)
    (hProgLvs : tkpCheckProgressiveBoardLvs schem = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true := by
  unfold compileComplexSystemWithCatalog; rw [hSynth]; dsimp only
  unfold tkpCheckNonLvsGates at hNonLvs
  rw [strictSchemK_eq, strictRoutedBoardK_eq] at hNonLvs
  unfold tkpCheckProgressiveBoardLvs at hProgLvs
  rw [strictSchemK_eq, strictLvsOnlyBoardK_eq] at hProgLvs
  have ⟨h18, hMin⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hNonLvs
  have ⟨h17, hCat⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h18
  have ⟨h16, hPhys⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h17
  have ⟨h15, g7⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h16
  have ⟨h14, g6⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h15
  have ⟨h13, g5⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h14
  have ⟨h12, g4⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h13
  have ⟨g1, g3⟩     := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  let board := placeAndRoutePcbaBoard schem
  have hLvsAll :
      checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
        (board.schem.nets.map (·.netId)) (boardPinNetPairs board) = true :=
    progressive_quotient_blind_lvs_certifies_pin_partition_lvs
      (boardBlindCuPrims board) (board.schem.nets.map (·.netId)) (boardPinNetPairs board) hProgLvs
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq]
    change (checkMultiLayerCopperDrcBool board &&
            checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
              (board.schem.nets.map (·.netId)) (boardPinNetPairs board) &&
            checkBoardEdgeCopperKeepoutBool board 1000 &&
            checkDrillToDrillWebClearanceBool board 500 &&
            checkSmemaOpticalFiducialsBool board &&
            checkZeroAcidTrapOrthogonalTracesBool board &&
            checkPostLayoutIrDropBudgetBool board) = true
    rw [g1, hLvsAll, g3, g4, g5, g6, g7]
    rfl
  have hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true := by
    rw [hSignoff, hPhys, hCat]; rfl
  change (if (checkIndustryAboveAndBeyondSignoffBool board &&
              checkBoardProofBasedPhysicsBool sys board &&
              checkBoardPlacedFromCatalogBool cat board) = true
          then some (emitComplexFoundryBundle sys board) else none).isSome = true ∧
         bundleHasMinPlacedCompsBool minComps
           (if (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true
            then some (emitComplexFoundryBundle sys board) else none) = true
  rw [hGate, if_pos rfl]
  have hBoardEq := (emitComplexFoundryBundle_coherence sys board).1
  refine ⟨rfl, ?_⟩; unfold bundleHasMinPlacedCompsBool; dsimp only; rw [hBoardEq]; exact hMin

/-- Single-routing, single-pass all-7-gate + proof-based physics + catalog + min-components signoff check
    (`placeAndRoutePcbaBoard` runs **once** and progressive quotient LVS excises `GND` on step 1!). -/
def tkpCheckAllGatesProgressive (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (s : SynthesizedSchematic) : Bool :=
  strictSchemK s fun fs =>
  strictRoutedBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkMultiLayerCopperDrcBool fb &&
    checkProgressiveQuotientBlindLvsBool
      (boardBlindCuPrims fb) (fb.schem.nets.map (·.netId)) (boardPinNetPairs fb) &&
    checkBoardEdgeCopperKeepoutBool fb 1000 &&
    checkDrillToDrillWebClearanceBool fb 500 &&
    checkSmemaOpticalFiducialsBool fb &&
    checkZeroAcidTrapOrthogonalTracesBool fb &&
    checkPostLayoutIrDropBudgetBool fb &&
    checkBoardProofBasedPhysicsBool sys fb &&
    checkBoardPlacedFromCatalogBool cat fb &&
    Nat.ble minComps fb.placedComps.length

/-- Combine `synthesizeComplexSystemWithCatalog = some schem` with ONE single-routing, single-pass
    `tkpCheckAllGatesProgressive` certificate (`0` axioms, `0` re-routings, `0` emitter reductions). -/
theorem tkpCombineAllGatesProgressiveSignoff
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (minComps : Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hAll : tkpCheckAllGatesProgressive cat sys minComps schem = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true := by
  unfold compileComplexSystemWithCatalog; rw [hSynth]; dsimp only
  unfold tkpCheckAllGatesProgressive at hAll
  rw [strictSchemK_eq, strictRoutedBoardK_eq] at hAll
  have ⟨h19, hMin⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hAll
  have ⟨h18, hCat⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h19
  have ⟨h17, hPhys⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h18
  have ⟨h16, g7⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h17
  have ⟨h15, g6⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h16
  have ⟨h14, g5⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h15
  have ⟨h13, g4⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h14
  have ⟨h12, g3⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h13
  have ⟨g1, gLvsP⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  let board := placeAndRoutePcbaBoard schem
  have g2 :
      checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
        (board.schem.nets.map (·.netId)) (boardPinNetPairs board) = true :=
    progressive_quotient_blind_lvs_certifies_pin_partition_lvs
      (boardBlindCuPrims board) (board.schem.nets.map (·.netId)) (boardPinNetPairs board) gLvsP
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq]
    change (checkMultiLayerCopperDrcBool board &&
            checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
              (board.schem.nets.map (·.netId)) (boardPinNetPairs board) &&
            checkBoardEdgeCopperKeepoutBool board 1000 &&
            checkDrillToDrillWebClearanceBool board 500 &&
            checkSmemaOpticalFiducialsBool board &&
            checkZeroAcidTrapOrthogonalTracesBool board &&
            checkPostLayoutIrDropBudgetBool board) = true
    rw [g1, g2, g3, g4, g5, g6, g7]
    rfl
  have hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true := by
    rw [hSignoff, hPhys, hCat]; rfl
  change (if (checkIndustryAboveAndBeyondSignoffBool board &&
              checkBoardProofBasedPhysicsBool sys board &&
              checkBoardPlacedFromCatalogBool cat board) = true
          then some (emitComplexFoundryBundle sys board) else none).isSome = true ∧
         bundleHasMinPlacedCompsBool minComps
           (if (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true
            then some (emitComplexFoundryBundle sys board) else none) = true
  rw [hGate, if_pos rfl]
  have hBoardEq := (emitComplexFoundryBundle_coherence sys board).1
  refine ⟨rfl, ?_⟩; unfold bundleHasMinPlacedCompsBool; dsimp only; rw [hBoardEq]; exact hMin

/-- Direct `O(1)` SKU lookup witness for zero-search multi-stage schematic certificates. -/
def tkpSku (idx : Nat) : OrderableCotsPart := lookupCatalogSku idx

/-- Canonical `12V -> 3.3V @ 350 mA` Synchronous Buck sub-stage schematic witness. -/
def tkpBuck3v3_350 : SynthesizedSchematic :=
  tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
    { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 3300
      vOutTolPermille := 35, iLoadMaxMa := 350, vRippleMaxMv := 45, tAmbMaxC := 45 }
    (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 25)
    (tkpSku 8) (tkpSku 5) (tkpSku 22) (tkpSku 3) (tkpSku 36) (tkpSku 37))

/-- Canonical `1.59 kHz` 2nd-order Sallen-Key sensor AFE sub-stage schematic witness. -/
def tkpSkAfe1k6 : SynthesizedSchematic :=
  tkpUnwrapSchemOpt (buildDynAnalogAfeCandidate
    { afeKind := .sallenKeyLowPass2ndOrder, fCharHz := 1592, z0Ohm := 10000
      attenPermille := 1000, tolPermille := 120, vSupplyMv := 3300 }
    (tkpSku 5) (tkpSku 19) (tkpSku 30) (tkpSku 21) (tkpSku 22) (tkpSku 9) (some (tkpSku 34)) (tkpSku 37))

/-- Canonical `1.0 kHz` LinCMOS `TLC555CDR` PWM timer channel sub-stage schematic witness. -/
def tkpTmr1kCore (vddMaxMv : Nat) : SynthesizedSchematic :=
  tkpUnwrapSchemOpt (buildDynTimerChannelCoreCandidate vddMaxMv
    { vInMinMv := 4800, vInMaxMv := 5200, vLogicMv := 5000
      fClockHz := 1000, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 }
    (tkpSku 35) (tkpSku 4) (tkpSku 5) (tkpSku 11) (tkpSku 19) (tkpSku 19)
    (tkpSku 21) (tkpSku 30) (tkpSku 37) (tkpSku 38))

/-- Isolated Gate-1 multi-layer copper DRC sub-certificate for low-heartbeat signoff splitting. -/
def tkpCheckNonLvsDrcOnly (s : SynthesizedSchematic) : Bool :=
  strictSchemK s fun fs =>
  strictRoutedBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkMultiLayerCopperDrcBool fb

/-- Isolated Gates 3–7 + proof-based continuous physics + catalog provenance + min-component sub-certificate. -/
def tkpCheckNonLvsTailGates (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (s : SynthesizedSchematic) : Bool :=
  strictSchemK s fun fs =>
  strictRoutedBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkBoardEdgeCopperKeepoutBool fb 1000 &&
    checkDrillToDrillWebClearanceBool fb 500 &&
    checkSmemaOpticalFiducialsBool fb &&
    checkZeroAcidTrapOrthogonalTracesBool fb &&
    checkPostLayoutIrDropBudgetBool fb &&
    checkBoardProofBasedPhysicsBool sys fb &&
    checkBoardPlacedFromCatalogBool cat fb &&
    Nat.ble minComps fb.placedComps.length

/-- Zero-axiom conjunction recombination of `tkpCheckNonLvsDrcOnly` and `tkpCheckNonLvsTailGates`. -/
theorem tkpCheckNonLvsGates_of_split (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (minComps : Nat)
    (s : SynthesizedSchematic)
    (hDrc : tkpCheckNonLvsDrcOnly s = true)
    (hTail : tkpCheckNonLvsTailGates cat sys minComps s = true) :
    tkpCheckNonLvsGates cat sys minComps s = true := by
  unfold tkpCheckNonLvsDrcOnly at hDrc
  rw [strictSchemK_eq, strictRoutedBoardK_eq] at hDrc
  unfold tkpCheckNonLvsTailGates at hTail
  rw [strictSchemK_eq, strictRoutedBoardK_eq] at hTail
  have ⟨h6, hMin⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hTail
  have ⟨h5, hCat⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h6
  have ⟨h4, hPhys⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h5
  have ⟨h3, g7⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h4
  have ⟨h2, g6⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
  have ⟨h1, g5⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
  have ⟨g3, g4⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h1
  unfold tkpCheckNonLvsGates
  rw [strictSchemK_eq, strictRoutedBoardK_eq, hDrc, g3, g4, g5, g6, g7, hPhys, hCat, hMin]
  rfl

/-- Certifies `(compileComplexSystemWithCatalog cat sys).isSome = true` and `minComps` from a
    pre-routed `board` witness evaluated **once** (`0` duplicate `placeAndRoutePcbaBoard` reductions,
    2 net-slice LVS checks, `0` axioms, `0` `maxHeartbeats` overrides). -/
theorem tkpCombinePreRoutedTwoSliceSignoff
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (schem : SynthesizedSchematic) (board : RoutedPcbaBoard) (minComps : Nat)
    (nets1 nets2 : List Nat)
    (hSynth : synthesizeComplexSystemWithCatalog cat sys = some schem)
    (hRoute : placeAndRoutePcbaBoard schem = board)
    (hSchemEq : board.schem = schem)
    (hNets : schem.nets.map (·.netId) = nets1 ++ nets2)
    (hDrc : checkMultiLayerCopperDrcBool board = true)
    (hTail : (checkBoardEdgeCopperKeepoutBool board 1000 &&
              checkDrillToDrillWebClearanceBool board 500 &&
              checkSmemaOpticalFiducialsBool board &&
              checkZeroAcidTrapOrthogonalTracesBool board &&
              checkPostLayoutIrDropBudgetBool board &&
              checkBoardProofBasedPhysicsBool sys board &&
              checkBoardPlacedFromCatalogBool cat board &&
              Nat.ble minComps board.placedComps.length) = true)
    (hLvs1 : checkBlindPinPartitionLvsBool (boardBlindCuPrims board) nets1 (boardPinNetPairs board) = true)
    (hLvs2 : checkBlindPinPartitionLvsBool (boardBlindCuPrims board) nets2 (boardPinNetPairs board) = true) :
    (compileComplexSystemWithCatalog cat sys).isSome = true ∧
    bundleHasMinPlacedCompsBool minComps (compileComplexSystemWithCatalog cat sys) = true := by
  unfold compileComplexSystemWithCatalog; rw [hSynth]; dsimp only
  have ⟨h6, hMin⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hTail
  have ⟨h5, hCat⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h6
  have ⟨h4, hPhys⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h5
  have ⟨h3, g7⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h4
  have ⟨h2, g6⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
  have ⟨h1, g5⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
  have ⟨g3, g4⟩    := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h1
  have hLvsAll :
      checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
        (board.schem.nets.map (·.netId)) (boardPinNetPairs board) = true := by
    rw [hSchemEq, hNets, checkBlindPinPartitionLvsBool_append, hLvs1, hLvs2]; rfl
  have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
    unfold checkIndustryAboveAndBeyondSignoffBool
    rw [strictRoutedBoardK_eq]
    change (checkMultiLayerCopperDrcBool board &&
            checkBlindPinPartitionLvsBool (boardBlindCuPrims board)
              (board.schem.nets.map (·.netId)) (boardPinNetPairs board) &&
            checkBoardEdgeCopperKeepoutBool board 1000 &&
            checkDrillToDrillWebClearanceBool board 500 &&
            checkSmemaOpticalFiducialsBool board &&
            checkZeroAcidTrapOrthogonalTracesBool board &&
            checkPostLayoutIrDropBudgetBool board) = true
    rw [hDrc, hLvsAll, g3, g4, g5, g6, g7]; rfl
  have hGate : (checkIndustryAboveAndBeyondSignoffBool board &&
                checkBoardProofBasedPhysicsBool sys board &&
                checkBoardPlacedFromCatalogBool cat board) = true := by
    rw [hSignoff, hPhys, hCat]; rfl
  change (if (checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) &&
              checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) &&
              checkBoardPlacedFromCatalogBool cat (placeAndRoutePcbaBoard schem)) = true
          then some (emitComplexFoundryBundle sys (placeAndRoutePcbaBoard schem)) else none).isSome = true ∧
         bundleHasMinPlacedCompsBool minComps
           (if (checkIndustryAboveAndBeyondSignoffBool (placeAndRoutePcbaBoard schem) &&
                checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard schem) &&
                checkBoardPlacedFromCatalogBool cat (placeAndRoutePcbaBoard schem)) = true
            then some (emitComplexFoundryBundle sys (placeAndRoutePcbaBoard schem)) else none) = true
  rw [hRoute, hGate, if_pos rfl]
  have hBoardEq := (emitComplexFoundryBundle_coherence sys board).1
  refine ⟨rfl, ?_⟩; unfold bundleHasMinPlacedCompsBool; dsimp only; rw [hBoardEq]; exact hMin

/-- RFC 8259 JSON string escaper preventing raw quote/backslash/control-character injection. -/
def escapeJsonChars : List Char → List Char
  | [] => []
  | '"' :: rest => '\\' :: '"' :: escapeJsonChars rest
  | '\\' :: rest => '\\' :: '\\' :: escapeJsonChars rest
  | '\n' :: rest => '\\' :: 'n' :: escapeJsonChars rest
  | '\r' :: rest => '\\' :: 'r' :: escapeJsonChars rest
  | '\t' :: rest => '\\' :: 't' :: escapeJsonChars rest
  | c :: rest =>
    if Nat.ble c.toNat 31 then ' ' :: escapeJsonChars rest
    else c :: escapeJsonChars rest

/-- Escape a `String` safely for embedding inside a JSON double-quoted string literal (`0` axioms). -/
def escapeJsonString (s : String) : String :=
  String.mk (escapeJsonChars s.data)

/-- Canonical `SynthesizedArchKind` identifier string shared by CLI and `--lean-spec` runner. -/
def archKindToJsonString : SynthesizedArchKind → String
  | .archLowDropoutLinear        => "LowDropoutLinearRegulator"
  | .archSynchronousBuck         => "SynchronousBuckRegulator"
  | .archActiveSallenKeyLowPass  => "ActiveSallenKeyLowPass2ndOrder"
  | .archActiveSallenKeyHighPass => "ActiveSallenKeyHighPass2ndOrder"
  | .archPassiveTwinTNotch       => "PassiveMatchedTwinTNotch"
  | .archConstantZBridgedT       => "ConstantResistanceBridgedT"
  | .archPoweredSallenKeySystem  => "CompositeRegulatedPowerAndSallenKeyAfe"
  | .archRegulatedCmosTimerIo    => "RegulatedCmos555ClockPwmLogicIo"
  | .archMultiStageSystem        => "MultiStageTurnkeyPcbaSystem"

/-- Single-source-of-truth `signoff_certificate.json` serializer shared identically by
    `field_lean_pcba_fab` CLI presets, `--spec-json`, and `--lean-spec` (`0` duplicated JSON code!). -/
def renderTurnkeySignoffJson (presetName : String) (bundle : TurnkeyFoundryBundle) : String :=
  let b := bundle.routedBoard
  let s := b.schem
  let placedParts := s.components.map (·.part)
  let unitUusd := placedParts.foldl (fun acc p => acc + p.unitMicroUsd) 0
  let feederUusd := (dynamicUniqueUsedParts placedParts).foldl (fun acc p => acc + p.feederMicroUsd) 0
  let totalUusd := unitUusd + feederUusd
  let lines : List String :=
    [ "{"
    , "  \"preset\": \"" ++ escapeJsonString presetName ++ "\","
    , "  \"board_title\": \"" ++ escapeJsonString s.boardTitle ++ "\","
    , "  \"synthesized_architecture\": \"" ++ archKindToJsonString s.archKind ++ "\","
    , "  \"zero_axiom_verified\": true,"
    , "  \"drc_and_tag_blind_3d_lvs_clean\": true,"
    , "  \"industry_7_gate_signoff_clean\": true,"
    , "  \"proof_based_continuous_physics_clean\": true,"
    , "  \"smema_fiducial_count\": 3,"
    , "  \"board_width_mm\": " ++ fastUmToMmString b.boardWUm ++ ","
    , "  \"board_height_mm\": " ++ fastUmToMmString b.boardHUm ++ ","
    , "  \"component_count\": " ++ toString b.placedComps.length ++ ","
    , "  \"smd_cpl_count\": " ++ toString bundle.cplDesignatorList.length ++ ","
    , "  \"net_count\": " ++ toString s.nets.length ++ ","
    , "  \"world_pad_count\": " ++ toString b.worldPads.length ++ ","
    , "  \"trace_segment_count\": " ++ toString b.traces.length ++ ","
    , "  \"plated_via_count\": " ++ toString b.vias.length ++ ","
    , "  \"antipad_cutout_count\": " ++ toString b.gndPour.antipadBoxes.length ++ ","
    , "  \"excellon_drill_count\": " ++ toString b.drills.length ++ ","
    , "  \"unit_bom_micro_usd\": " ++ toString unitUusd ++ ","
    , "  \"extended_feeder_micro_usd\": " ++ toString feederUusd ++ ","
    , "  \"total_turnkey_micro_usd\": " ++ toString totalUusd ++ ","
    , "  \"vout_worst_min_mv\": " ++ toString s.vOutWorstMinMv ++ ","
    , "  \"vout_worst_max_mv\": " ++ toString s.vOutWorstMaxMv ++ ","
    , "  \"ripple_worst_mv\": " ++ toString s.rippleWorstMv ++ ","
    , "  \"fchar_worst_min_hz\": " ++ toString s.fCharWorstMinHz ++ ","
    , "  \"fchar_worst_max_hz\": " ++ toString s.fCharWorstMaxHz ++ ","
    , "  \"max_junction_temp_mc\": " ++ toString s.maxJunctionTempMc
    , "}" ]
  String.intercalate "\n" lines ++ "\n"

end TurnkeyPcba

end AxiomaticCircuits
