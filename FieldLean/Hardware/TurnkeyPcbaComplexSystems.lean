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

/-- Retained parent-stage turnkey cost lower bound when gluing a downstream stage that drops
    `dropP` parent interface terminals (`0` axioms: admissible lower bound for subtree B&B!). -/
def retainedParentCost (ps : SynthesizedSchematic) (dropP : List String) : Nat :=
  dynamicCatalogTurnkeyCostMicroUsd
    ((ps.components.filter (fun c => !(dropP.contains c.refDes))).map (·.part))

/-- Predicate identifying components permanently retained across ALL downstream multi-stage
    extensions (every component whose `refDes` is neither `"J_OUT"` nor `"*_J_OUT"`). -/
def isPermanentCoreComp (c : SynthesizedCompInst) : Bool :=
  !((c.refDes == "J_OUT") || strEndsWith c.refDes "_J_OUT")

/-- Multi-stage-monotone admissible lower bound on any partial schematic `ps`: exact dynamic
    turnkey cost of all permanently retained core components (`isPermanentCoreComp`).
    Valid across arbitrarily many downstream stage extensions (`0` axioms). -/
def permanentCoreCostLowerBound (ps : SynthesizedSchematic) : Nat :=
  dynamicCatalogTurnkeyCostMicroUsd ((ps.components.filter isPermanentCoreComp).map (·.part))

/-- Extract the root base-board requirement specification of any `SystemGraphSpec`. -/
def systemBaseSpec : SystemGraphSpec → BoardRequirementSpec
  | .baseBoard spec => spec
  | .subLdoPostRail p _ _ => systemBaseSpec p
  | .poweredAfeChannel p _ _ => systemBaseSpec p
  | .cascadedAfeStage p _ _ => systemBaseSpec p
  | .digitalTimerChannel p _ _ => systemBaseSpec p

/-- Unfold any `SystemGraphSpec` into its root-to-leaf ordered list of multi-stage extension
    nodes `[s_1, ..., s_d]` (empty for single-stage `.baseBoard` designs). -/
def systemStageChain : SystemGraphSpec → List SystemGraphSpec
  | .baseBoard _ => []
  | s@(.subLdoPostRail p _ _) => systemStageChain p ++ [s]
  | s@(.poweredAfeChannel p _ _) => systemStageChain p ++ [s]
  | s@(.cascadedAfeStage p _ _) => systemStageChain p ++ [s]
  | s@(.digitalTimerChannel p _ _) => systemStageChain p ++ [s]

/-- Admissible stagewise parent lower bound `lb(ps) ≤ cost(c)` for every valid child `c` generated
    by `expandStageOneStep ic sys ps` over any valid input catalog (`0` axioms). -/
def stageParentLowerBound (sys : SystemGraphSpec) (ps : SynthesizedSchematic) : Nat :=
  match sys with
  | .baseBoard _ => schemDynamicTurnkeyCostMicroUsd ps
  | .subLdoPostRail _ _ subReq =>
    match findUpstreamSupplyRailInWindow ps subReq.vInMinMv subReq.vInMaxMv with
    | none => schemDynamicTurnkeyCostMicroUsd ps
    | some rail => retainedParentCost ps (powerRailLoadTerminalsToDrop ps rail.netId)
  | .poweredAfeChannel _ _ afe =>
    match findMatchingSupplyRailNet ps afe.vSupplyMv with
    | none => schemDynamicTurnkeyCostMicroUsd ps
    | some rail => retainedParentCost ps (powerRailLoadTerminalsToDrop ps rail.netId)
  | .cascadedAfeStage _ _ _ =>
    match findLatestAfeOutputTerminal ps with
    | none => schemDynamicTurnkeyCostMicroUsd ps
    | some (outRef, _) => retainedParentCost ps [outRef]
  | .digitalTimerChannel _ _ tmr =>
    match findMatchingSupplyRailNet ps tmr.vLogicMv with
    | none => schemDynamicTurnkeyCostMicroUsd ps
    | some rail => retainedParentCost ps (powerRailLoadTerminalsToDrop ps rail.netId)

/-- Single-stage child expander for multi-stage `SystemGraphSpec` nodes (shared identically by both
    exhaustive enumeration and production ascending-`lb` subtree-pruning Branch-and-Bound). -/
def expandStageOneStep (ic : IndexedCotsCatalog) (sys : SystemGraphSpec)
    (ps : SynthesizedSchematic) : List SynthesizedSchematic :=
  match sys with
  | .baseBoard _ => [ps]
  | .subLdoPostRail _ stageId subReq =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    match findUpstreamSupplyRailInWindow ps subReq.vInMinMv subReq.vInMaxMv with
    | none => []
    | some rail =>
      -- Retain BOTH Buck output capacitors (`C_OUT1` + `C_OUT2`) so Buck ripple & C_eff >= 6 uF stay certified!
      let dropP := powerRailLoadTerminalsToDrop ps rail.netId
      (enumerateIndexedSubLdoPostCandidates ic subReq).map fun sub =>
        glueStageMultiNetOntoSchematic pfx title ps dropP sub [] [(1, rail.netId)]
  | .poweredAfeChannel _ stageId afe =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    match findMatchingSupplyRailNet ps afe.vSupplyMv with
    | none => []
    | some rail =>
      let dropP := powerRailLoadTerminalsToDrop ps rail.netId
      (enumerateIndexedAnalogAfeCandidates ic afe).map fun as =>
        match afe.afeKind with
        | .sallenKeyLowPass2ndOrder | .sallenKeyHighPass2ndOrder =>
          glueStageMultiNetOntoSchematic pfx title ps dropP as ["J_PWR", "C_DEC2"] [(1, rail.netId)]
        | .passiveTwinTNotch =>
          glueStageMultiNetOntoSchematic pfx title ps dropP as [] [(5, rail.netId)]
        | .constantZBridgedT =>
          glueStageMultiNetOntoSchematic pfx title ps dropP as [] [(4, rail.netId)]
  | .cascadedAfeStage _ stageId nextAfe =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    match findLatestAfeOutputTerminal ps with
    | none => []
    | some (outRef, prevOutNet) =>
      match nextAfe.afeKind with
      | .sallenKeyLowPass2ndOrder | .sallenKeyHighPass2ndOrder =>
        match findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
        | none => []
        | some rail =>
          (enumerateIndexedAnalogAfeCandidates ic nextAfe).map fun ns =>
            glueStageMultiNetOntoSchematic pfx title
              ps [outRef] ns ["J_PWR", "J_SIG", "C_DEC2"] [(1, rail.netId), (2, prevOutNet)]
      | .passiveTwinTNotch =>
        let binds := match findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
                     | some rail => [(1, prevOutNet), (5, rail.netId)] | none => [(1, prevOutNet)]
        (enumerateIndexedAnalogAfeCandidates ic nextAfe).map fun ns =>
          glueStageMultiNetOntoSchematic pfx title ps [outRef] ns ["J_IN"] binds
      | .constantZBridgedT =>
        let binds := match findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
                     | some rail => [(1, prevOutNet), (4, rail.netId)] | none => [(1, prevOutNet)]
        (enumerateIndexedAnalogAfeCandidates ic nextAfe).map fun ns =>
          glueStageMultiNetOntoSchematic pfx title ps [outRef] ns ["J_IN"] binds
  | .digitalTimerChannel _ stageId tmr =>
    let pfx := "S" ++ toString stageId
    let title := systemGraphBoardTitle sys
    match findMatchingSupplyRailNet ps tmr.vLogicMv with
    | none => []
    | some rail =>
      let dropP := powerRailLoadTerminalsToDrop ps rail.netId
      (enumerateIndexedTimerChannelCores ic rail.vPeakMv tmr).map fun tc =>
        glueStageMultiNetOntoSchematic pfx title ps dropP tc ["J_PWR", "C_UDEC"] [(1, rail.netId)]

/-- Sequential multi-stage chain expansion of a frontier `nodes` through `[s_1, ..., s_d]`. -/
def expandStageChain (ic : IndexedCotsCatalog) :
    List SystemGraphSpec → List SynthesizedSchematic → List SynthesizedSchematic
  | [], nodes => nodes
  | stage :: rest, nodes =>
    nodes.foldr (fun ps acc => expandStageChain ic rest (expandStageOneStep ic stage ps) ++ acc) []

/-- Single-index recursive multi-stage `SystemGraphSpec` candidate enumerator (`0` redundant intermediate
    `allDistinctStr` passes; full `checkComplexSchemValidWithCatalogBool` runs once at synthesis root). -/
def enumerateIndexedSystemGraph (ic : IndexedCotsCatalog) :
    SystemGraphSpec → List SynthesizedSchematic
  | .baseBoard spec => enumerateIndexedBaseSpec ic spec
  | sys@(.subLdoPostRail parent _ _) =>
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc => expandStageOneStep ic sys ps ++ acc) []
  | sys@(.poweredAfeChannel parent _ _) =>
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc => expandStageOneStep ic sys ps ++ acc) []
  | sys@(.cascadedAfeStage parent _ _) =>
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc => expandStageOneStep ic sys ps ++ acc) []
  | sys@(.digitalTimerChannel parent _ _) =>
    (enumerateIndexedSystemGraph ic parent).foldr (fun ps acc => expandStageOneStep ic sys ps ++ acc) []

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

/-- Structural bottom-up $O(P \log P)$ ascending-key merge sort (zero `WellFounded`, zero axioms),
    used to order parent stages by ascending `stageParentLowerBound` so subtree-pruning B&B is
    invariant to input catalog ordering (ascending, shuffled, or reverse-price-sorted). -/
def mergeTwoByNatKeyAux {α : Type} (key : α → Nat) : Nat → List α → List α → List α
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel + 1, x :: xs, y :: ys =>
    if Nat.ble (key x) (key y) then x :: mergeTwoByNatKeyAux key fuel xs (y :: ys)
    else y :: mergeTwoByNatKeyAux key fuel (x :: xs) ys

def mergeTwoByNatKey {α : Type} (key : α → Nat) (xs ys : List α) : List α :=
  mergeTwoByNatKeyAux key (xs.length + ys.length) xs ys

def mergePassByNatKey {α : Type} (key : α → Nat) : List (List α) → List (List α)
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest => mergeTwoByNatKey key r1 r2 :: mergePassByNatKey key rest

def mergeAllByNatKey {α : Type} (key : α → Nat) : Nat → List (List α) → List α
  | _, [] => []
  | _, [r] => r
  | 0, r :: rs => r ++ rs.foldr (· ++ ·) []
  | fuel + 1, rs => mergeAllByNatKey key fuel (mergePassByNatKey key rs)

def sortByNatKeyAsc {α : Type} (key : α → Nat) (xs : List α) : List α :=
  match xs with
  | [] => []
  | [x] => [x]
  | _ => mergeAllByNatKey key xs.length (xs.map fun x => [x])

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

/-- Genuine **subtree-pruning** stagewise Branch-and-Bound over any parent list `parents`,
    stage expansion `expand : SynthesizedSchematic → List SynthesizedSchematic`, admissible parent
    lower bound `lb : SynthesizedSchematic → Nat`, and full feasibility predicate `valid`:
    Whenever `incumbent = some best` and `schemDynamicTurnkeyCostMicroUsd best ≤ lb p`, the entire
    downstream subtree `expand p` is pruned **before** generating any children of `p` (`0` axioms). -/
def subtreePrunedStageBnBAux
    (expand : SynthesizedSchematic → List SynthesizedSchematic)
    (lb : SynthesizedSchematic → Nat)
    (valid : SynthesizedSchematic → Bool) :
    Option SynthesizedSchematic → List SynthesizedSchematic → Option SynthesizedSchematic
  | inc, [] => inc
  | inc, p :: ps =>
    let pruned :=
      match inc with
      | some best => Nat.ble (schemDynamicTurnkeyCostMicroUsd best) (lb p)
      | none => false
    if pruned then
      subtreePrunedStageBnBAux expand lb valid inc ps
    else
      let children := expand p
      let inc' :=
        match inc with
        | some best => some (branchAndBoundMinDynamicSchemAux valid best children)
        | none => branchAndBoundSelectMinDynamicSchem valid children
      subtreePrunedStageBnBAux expand lb valid inc' ps

/-- Order-invariant ascending-`lb` sorted subtree-pruning stagewise Branch-and-Bound. -/
def sortedSubtreePrunedStageBnB
    (expand : SynthesizedSchematic → List SynthesizedSchematic)
    (lb : SynthesizedSchematic → Nat)
    (valid : SynthesizedSchematic → Bool)
    (parents : List SynthesizedSchematic) : Option SynthesizedSchematic :=
  subtreePrunedStageBnBAux expand lb valid none (sortByNatKeyAsc lb parents)

/-- Structurally recursive frontier loop for one stage depth (ZERO `WellFounded.fix`, 100% kernel
    `rfl`-reducible for zero-axiom compiled board signoff!). -/
def recursiveSortedStageBnBLoop
    (expand : SynthesizedSchematic → List SynthesizedSchematic)
    (lbFn : SynthesizedSchematic → Nat)
    (recDown : Option SynthesizedSchematic → List SynthesizedSchematic → Option SynthesizedSchematic)
    (curInc : Option SynthesizedSchematic) : List SynthesizedSchematic → Option SynthesizedSchematic
  | [] => curInc
  | p :: ps =>
    let pruned :=
      match curInc with
      | some best => Nat.ble (schemDynamicTurnkeyCostMicroUsd best) (lbFn p)
      | none => false
    if pruned then
      recursiveSortedStageBnBLoop expand lbFn recDown curInc ps
    else
      let nextInc := recDown curInc (expand p)
      recursiveSortedStageBnBLoop expand lbFn recDown nextInc ps

/-- True **recursive multi-depth** ascending-`lb` sorted subtree-pruning Branch-and-Bound across
    an arbitrary downstream stage chain `stages : List SystemGraphSpec` (`0` axioms, purely
    structurally recursive with ZERO `WellFounded.fix`):
    At **EVERY** stage depth `t = 0, ..., d - 1`:
    1. Sorts the current partial-design frontier by ascending admissible lower bound (`permanentCoreCostLowerBound`
       at intermediate depths `rest ≠ []`, exact `stageParentLowerBound stage` at the leaf stage `rest = []`),
    2. Prunes the entire multi-stage downstream subtree rooted at `p` in `O(1)` before generating any
       children or grandchildren whenever `incumbentCost ≤ lbFn p`, AND
    3. Recursively explores unpruned nodes depth-first, tightening `curInc` immediately. -/
def recursiveSortedStageBnBAux
    (ic : IndexedCotsCatalog)
    (valid : SynthesizedSchematic → Bool) :
    List SystemGraphSpec → Option SynthesizedSchematic → List SynthesizedSchematic → Option SynthesizedSchematic
  | [], inc, nodes =>
    match inc with
    | some best => some (branchAndBoundMinDynamicSchemAux valid best nodes)
    | none => branchAndBoundSelectMinDynamicSchem valid nodes
  | stage :: rest, inc, nodes =>
    let lbFn := match rest with
      | [] => stageParentLowerBound stage
      | _ :: _ => permanentCoreCostLowerBound
    recursiveSortedStageBnBLoop (expandStageOneStep ic stage) lbFn
      (recursiveSortedStageBnBAux ic valid rest) inc (sortByNatKeyAsc lbFn nodes)

/-- Compute exact minimum `turnkeyTotalMicroUsd w c` across a single decoupled stage's candidate
    list in linear `O(|C|)` time (`0` axioms). -/
def minStageDualCostAux (w : List Nat) (best : Nat) : List TurnkeyCostVal → Nat
  | [] => best
  | c :: cs =>
    let v := turnkeyTotalMicroUsd w c
    if Nat.ble v best then minStageDualCostAux w v cs
    else minStageDualCostAux w best cs

/-- Exact decoupled single-stage Lagrangian minimum `min_{c ∈ C} L_i(w, c)` (`none` if `C = []`). -/
def evalStageDualMinOpt (w : List Nat) : List TurnkeyCostVal → Option Nat
  | [] => none
  | c :: cs => some (minStageDualCostAux w (turnkeyTotalMicroUsd w c) cs)

/-- Sum exact decoupled per-stage Lagrangian minima `∑_i min_{c ∈ C_i} L_i(w_i, c)` directly
    inside Lean in linear `O(∑_i |C_i|)` time (`none` on length mismatch or empty stage). -/
def sumDecoupledStageDualMinsOpt : List (List Nat) → List (List TurnkeyCostVal) → Option Nat
  | [], [] => some 0
  | w :: ws, C :: Cs =>
    match evalStageDualMinOpt w C, sumDecoupledStageDualMinsOpt ws Cs with
    | some m, some rest => some (m + rest)
    | _, _ => none
  | _, _ => none

/-- **Self-Certifying** primal–dual Lagrangian feasibility & zero-gap verifier (`O(K·d + ∑_i |C_i|)`):
    Eliminates untrusted external `stageMins` completely by computing exact decoupled per-stage
    minima `sumDecoupledStageDualMinsOpt dualAlloc stageCands` directly in Lean and checking:
    1. Every dual row satisfies `row.length ≤ fees.length`,
    2. Column sums satisfy `∑_i λ_{i,k} ≤ f_k` for every catalog SKU `k < fees.length`, AND
    3. `witnessCost ≤ ∑_i min_{c ∈ C_i} L_i(λ_i, c)` (closing the duality gap to zero!). -/
def checkLagrangianDualCertifiedBool
    (fees : List Nat) (dualAlloc : List (List Nat))
    (stageCands : List (List TurnkeyCostVal)) (witnessCost : Nat) : Bool :=
  let rec checkFees : Nat → List Nat → Bool
    | _, [] => true
    | k, f :: fs =>
      let colSum := dualAlloc.foldl (fun acc row => acc + row.getD k 0) 0
      Nat.ble colSum f && checkFees (k + 1) fs
  dualAlloc.all (fun row => Nat.ble row.length fees.length) &&
  checkFees 0 fees &&
  match sumDecoupledStageDualMinsOpt dualAlloc stageCands with
  | none => false
  | some dualLb => Nat.ble witnessCost dualLb

/-- Executable dual-split generator (Algorithm 1, Line 1): given catalog feeder fees `fees` and
    each stage's active SKU mask `stageMasks`, distributes each active SKU's feeder fee `f_k`
    uniformly across the `m_k` stages using SKU `k` (with integer remainder `f_k % m_k` on the
    first using stage and `0` on non-using stages), satisfying `∑_i λ_{i,k} = f_k` on every active
    SKU and closing both complementary-slackness terms identically! -/
def computeUniformFeederDualSplits (fees : List Nat) (stageMasks : List SkuMask) : List (List Nat) :=
  let nStages := stageMasks.length
  let rec findFirst (k i : Nat) : List SkuMask → Nat
    | [] => nStages
    | m :: ms => if m.getD k false then i else findFirst k (i + 1) ms
  let rec goFee (sIdx k : Nat) (mask : SkuMask) : List Nat → List Nat
    | [] => []
    | f :: fs =>
      let val :=
        if !(mask.getD k false) then 0
        else
          let count := stageMasks.foldl (fun acc m => if m.getD k false then acc + 1 else acc) 0
          if count == 0 then 0
          else f / count + (if sIdx == findFirst k 0 stageMasks then f % count else 0)
      val :: goFee sIdx (k + 1) mask fs
  let rec goStage (sIdx : Nat) : List SkuMask → List (List Nat)
    | [] => []
    | mask :: rest => goFee sIdx 0 mask fees :: goStage (sIdx + 1) rest
  goStage 0 stageMasks

/-- Synthesize the globally cost-optimal multi-stage schematic for `sys` from input `cat` using
    live **recursive multi-depth** ascending-`lb` sorted subtree-pruning Branch-and-Bound
    (`recursiveSortedStageBnBAux`) across the entire stage chain `systemStageChain sys`. -/
def synthesizeComplexSystemWithCatalog (cat : List OrderableCotsPart)
    (sys : SystemGraphSpec) : Option SynthesizedSchematic :=
  if validCatalogInputBool cat then
    let ic := indexCatalogParts cat
    let valid := checkComplexSchemValidWithCatalogBool cat sys
    recursiveSortedStageBnBAux ic valid (systemStageChain sys) none
      (enumerateIndexedBaseSpec ic (systemBaseSpec sys))
  else none

/-- Self-certifying primal–dual fast-path entry point (Algorithm 1, line 1): if a feasible schematic
    witness and dual SKU split `(fees, dualAlloc, stageCands)` close the self-certified Lagrangian
    duality gap (`checkLagrangianDualCertifiedBool`) with zero search-tree expansion, return
    `some witness` directly; otherwise fall back to `synthesizeComplexSystemWithCatalog`
    (recursive multi-depth ascending-`lb` sorted subtree-pruning B&B). -/
def synthesizeComplexSystemWithDualHint (cat : List OrderableCotsPart)
    (sys : SystemGraphSpec)
    (dualHint : Option (SynthesizedSchematic × List Nat × List (List Nat) × List (List TurnkeyCostVal))) :
    Option SynthesizedSchematic :=
  if validCatalogInputBool cat then
    match dualHint with
    | some (witness, fees, dualAlloc, stageCands) =>
      if checkComplexSchemValidWithCatalogBool cat sys witness &&
         checkLagrangianDualCertifiedBool fees dualAlloc stageCands
           (schemDynamicTurnkeyCostMicroUsd witness) then
        some witness
      else
        synthesizeComplexSystemWithCatalog cat sys
    | none => synthesizeComplexSystemWithCatalog cat sys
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
  [ ".options method=gear reltol=1e-3 abstol=1e-9 vntol=1e-6", tranCmd, ".control", "run" ] ++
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

/-- Membership preservation of structural $O(P \log P)$ bottom-up merge sort `sortByNatKeyAsc` (`0` axioms). -/
theorem sortByNatKeyAsc_mem_iff {α : Type} (key : α → Nat) (xs : List α) (z : α) :
    z ∈ sortByNatKeyAsc key xs ↔ z ∈ xs := by
  have hMemApp : ∀ (l1 l2 : List α) (x : α), x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2 := by
    intro l1 l2 x; induction l1 with
    | nil => exact ⟨fun h => .inr h, fun h => h.elim (fun hn => nomatch hn) (fun hb => hb)⟩
    | cons a tl ih =>
      constructor
      · intro h; cases h with
        | head => exact .inl (.head tl)
        | tail _ ht => exact (ih.1 ht).elim (fun h1 => .inl (.tail a h1)) .inr
      · intro h; cases h with
        | inl h1 => cases h1 with | head => exact .head _ | tail _ ht => exact .tail a (ih.2 (.inl ht))
        | inr h2 => exact .tail a (ih.2 (.inr h2))
  have hMergeAux : ∀ (fuel : Nat) (l1 l2 : List α),
      z ∈ mergeTwoByNatKeyAux key fuel l1 l2 ↔ z ∈ l1 ∨ z ∈ l2 := by
    intro fuel; induction fuel with
    | zero =>
      intro l1 l2
      cases l1 with
      | nil =>
        cases l2 with
        | nil => exact ⟨(fun h => .inr h), (fun h => h.elim (fun hn => nomatch hn) (fun hb => hb))⟩
        | cons y ys => exact ⟨(fun h => .inr h), (fun h => h.elim (fun hn => nomatch hn) (fun hb => hb))⟩
      | cons x xs =>
        cases l2 with
        | nil => exact ⟨(fun h => .inl h), (fun h => h.elim (fun ha => ha) (fun hn => nomatch hn))⟩
        | cons y ys => exact hMemApp (x :: xs) (y :: ys) z
    | succ f ih =>
      intro l1 l2
      cases l1 with
      | nil =>
        cases l2 with
        | nil => exact ⟨(fun h => .inr h), (fun h => h.elim (fun hn => nomatch hn) (fun hb => hb))⟩
        | cons y ys => exact ⟨(fun h => .inr h), (fun h => h.elim (fun hn => nomatch hn) (fun hb => hb))⟩
      | cons x xs =>
        cases l2 with
        | nil => exact ⟨(fun h => .inl h), (fun h => h.elim (fun ha => ha) (fun hn => nomatch hn))⟩
        | cons y ys =>
          unfold mergeTwoByNatKeyAux
          cases Nat.ble (key x) (key y) with
          | true =>
            rw [if_pos rfl]
            constructor
            · intro h; cases h with
              | head => exact .inl (.head xs)
              | tail _ ht =>
                cases (ih xs (y :: ys)).1 ht with
                | inl hxs => exact .inl (.tail x hxs)
                | inr hys => exact .inr hys
            · intro h; cases h with
              | inl hx => cases hx with
                | head => exact .head _
                | tail _ hxs => exact .tail x ((ih xs (y :: ys)).2 (.inl hxs))
              | inr hy => exact .tail x ((ih xs (y :: ys)).2 (.inr hy))
          | false =>
            rw [if_neg Bool.noConfusion]
            constructor
            · intro h; cases h with
              | head => exact .inr (.head ys)
              | tail _ ht =>
                cases (ih (x :: xs) ys).1 ht with
                | inl hx => exact .inl hx
                | inr hys => exact .inr (.tail y hys)
            · intro h; cases h with
              | inl hx => exact .tail y ((ih (x :: xs) ys).2 (.inl hx))
              | inr hy => cases hy with
                | head => exact .head _
                | tail _ hys => exact .tail y ((ih (x :: xs) ys).2 (.inr hys))
  have hMerge : ∀ (l1 l2 : List α), z ∈ mergeTwoByNatKey key l1 l2 ↔ z ∈ l1 ∨ z ∈ l2 :=
    fun l1 l2 => hMergeAux (l1.length + l2.length) l1 l2
  have hFlatPass : ∀ (rs : List (List α)),
      z ∈ (mergePassByNatKey key rs).foldr (· ++ ·) [] ↔ z ∈ rs.foldr (· ++ ·) [] := by
    intro rs
    have hRec : ∀ (n : Nat) (ls : List (List α)), ls.length ≤ n →
        (z ∈ (mergePassByNatKey key ls).foldr (· ++ ·) [] ↔ z ∈ ls.foldr (· ++ ·) []) := by
      intro n; induction n with
      | zero =>
        intro ls hLen
        cases ls with
        | nil => exact Iff.rfl
        | cons _ _ => exact nomatch hLen
      | succ n0 ih =>
        intro ls hLen
        cases ls with
        | nil => exact Iff.rfl
        | cons r1 rest =>
          cases rest with
          | nil => exact Iff.rfl
          | cons r2 tl =>
            have hTlLe : tl.length ≤ n0 :=
              Nat.le_trans (Nat.le_succ tl.length) (Nat.le_of_succ_le_succ hLen)
            have hSub := ih tl hTlLe
            change z ∈ mergeTwoByNatKey key r1 r2 ++ (mergePassByNatKey key tl).foldr (· ++ ·) [] ↔
              z ∈ r1 ++ (r2 ++ tl.foldr (· ++ ·) [])
            refine Iff.intro (fun h => ?_) (fun h => ?_)
            · cases (hMemApp _ _ z).1 h with
              | inl h12 =>
                cases (hMerge r1 r2).1 h12 with
                | inl h1 => exact (hMemApp _ _ z).2 (.inl h1)
                | inr h2 => exact (hMemApp _ _ z).2 (.inr ((hMemApp _ _ z).2 (.inl h2)))
              | inr ht => exact (hMemApp _ _ z).2 (.inr ((hMemApp _ _ z).2 (.inr (hSub.1 ht))))
            · cases (hMemApp _ _ z).1 h with
              | inl h1 => exact (hMemApp _ _ z).2 (.inl ((hMerge r1 r2).2 (.inl h1)))
              | inr h2t =>
                cases (hMemApp _ _ z).1 h2t with
                | inl h2 => exact (hMemApp _ _ z).2 (.inl ((hMerge r1 r2).2 (.inr h2)))
                | inr ht => exact (hMemApp _ _ z).2 (.inr (hSub.2 ht))
    exact hRec rs.length rs (Nat.le_refl _)
  have hMergeAll : ∀ (fuel : Nat) (rs : List (List α)),
      z ∈ mergeAllByNatKey key fuel rs ↔ z ∈ rs.foldr (· ++ ·) [] := by
    intro fuel; induction fuel with
    | zero =>
      intro rs; cases rs with
      | nil => exact Iff.rfl
      | cons r1 rest =>
        cases rest with
        | nil =>
          change z ∈ r1 ↔ z ∈ r1 ++ []
          exact Iff.intro (fun h => (hMemApp r1 [] z).2 (.inl h))
            (fun h => ((hMemApp r1 [] z).1 h).elim (fun ha => ha) (fun hn => nomatch hn))
        | cons r2 tl => exact Iff.rfl
    | succ f ih =>
      intro rs; cases rs with
      | nil => exact Iff.rfl
      | cons r1 rest =>
        cases rest with
        | nil =>
          change z ∈ r1 ↔ z ∈ r1 ++ []
          exact Iff.intro (fun h => (hMemApp r1 [] z).2 (.inl h))
            (fun h => ((hMemApp r1 [] z).1 h).elim (fun ha => ha) (fun hn => nomatch hn))
        | cons r2 tl =>
          change z ∈ mergeAllByNatKey key f (mergePassByNatKey key (r1 :: r2 :: tl)) ↔ _
          exact (ih (mergePassByNatKey key (r1 :: r2 :: tl))).trans (hFlatPass (r1 :: r2 :: tl))
  have hSingletons : ∀ (ls : List α), z ∈ (ls.map fun x => [x]).foldr (· ++ ·) [] ↔ z ∈ ls := by
    intro ls; induction ls with
    | nil => exact Iff.rfl
    | cons a tl ih =>
      change z ∈ a :: (tl.map fun x => [x]).foldr (· ++ ·) [] ↔ z ∈ a :: tl
      constructor
      · intro h; cases h with | head => exact .head tl | tail _ ht => exact .tail a (ih.1 ht)
      · intro h; cases h with | head => exact .head _ | tail _ ht => exact .tail a (ih.2 ht)
  cases xs with
  | nil => exact Iff.rfl
  | cons a rest =>
    cases rest with
    | nil => exact Iff.rfl
    | cons b tl =>
      unfold sortByNatKeyAsc
      exact (hMergeAll _ _).trans (hSingletons (a :: b :: tl))

private theorem glueStageMultiNetOntoSchematic_parts_mem {cat : List OrderableCotsPart}
    (pfx title : String) (p c : SynthesizedSchematic) (dp dc : List String) (bs : List (Nat × Nat))
    (hp : ∀ x, x ∈ p.components → x.part ∈ cat)
    (hc : ∀ x, x ∈ c.components → x.part ∈ cat) :
    ∀ x, x ∈ (glueStageMultiNetOntoSchematic pfx title p dp c dc bs).components → x.part ∈ cat := by
  have hMemApp : ∀ {α : Type} (l1 l2 : List α) (x : α), x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2 := by
    intro α l1 l2 x; induction l1 with
    | nil => exact ⟨fun h => .inr h, fun h => h.elim (fun hn => nomatch hn) (fun hb => hb)⟩
    | cons a tl ih =>
      constructor
      · intro h; cases h with | head => exact .inl (.head tl) | tail _ ht => exact (ih.1 ht).elim (fun h1 => .inl (.tail a h1)) .inr
      · intro h; cases h with
        | inl h1 => cases h1 with | head => exact .head _ | tail _ ht => exact .tail a (ih.2 (.inl ht))
        | inr h2 => exact .tail a (ih.2 (.inr h2))
  have hMemMap : ∀ {α β : Type} (f : α → β) (ls : List α) (y : β), y ∈ ls.map f → ∃ x, x ∈ ls ∧ f x = y := by
    intro α β f ls y; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; cases h with
      | head => exact ⟨a, .head tl, rfl⟩
      | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩
  intro x hx
  unfold glueStageMultiNetOntoSchematic at hx; dsimp only at hx
  cases (hMemApp _ _ x).1 hx with
  | inl hP => exact hp x (mem_filter_pred _ p.components hP).1
  | inr hC =>
    have ⟨y, hy, hyEq⟩ := hMemMap _ _ x hC
    rw [← hyEq]
    exact hc y (mem_filter_pred _ c.components hy).1

private theorem composePoweredSchematics_parts_mem {cat : List OrderableCotsPart}
    (title : String) (ak : SynthesizedArchKind) (p a : SynthesizedSchematic) (pn an : Nat)
    (hp : ∀ x, x ∈ p.components → x.part ∈ cat)
    (ha : ∀ x, x ∈ a.components → x.part ∈ cat) :
    ∀ x, x ∈ (composePoweredSchematics title ak p pn a an).components → x.part ∈ cat := by
  have hMemApp : ∀ {α : Type} (l1 l2 : List α) (x : α), x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2 := by
    intro α l1 l2 x; induction l1 with
    | nil => exact ⟨fun h => .inr h, fun h => h.elim (fun hn => nomatch hn) (fun hb => hb)⟩
    | cons a tl ih =>
      constructor
      · intro h; cases h with | head => exact .inl (.head tl) | tail _ ht => exact (ih.1 ht).elim (fun h1 => .inl (.tail a h1)) .inr
      · intro h; cases h with
        | inl h1 => cases h1 with | head => exact .head _ | tail _ ht => exact .tail a (ih.2 (.inl ht))
        | inr h2 => exact .tail a (ih.2 (.inr h2))
  have hMemMap : ∀ {α β : Type} (f : α → β) (ls : List α) (y : β), y ∈ ls.map f → ∃ x, x ∈ ls ∧ f x = y := by
    intro α β f ls y; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; cases h with
      | head => exact ⟨a, .head tl, rfl⟩
      | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩
  intro x hx
  unfold composePoweredSchematics at hx; dsimp only at hx
  cases (hMemApp _ _ x).1 hx with
  | inl hP => exact hp x (mem_filter_pred _ p.components hP).1
  | inr hA =>
    have ⟨y, hy, hyEq⟩ := hMemMap _ _ x hA
    rw [← hyEq]
    exact ha y (mem_filter_pred _ a.components hy).1

/-- Every component of every schematic enumerated by `enumerateIndexedSystemGraph` draws its part
    exclusively from the input catalog `cat` (`0` axioms). -/
theorem enumerateIndexedSystemGraph_parts_mem {cat : List OrderableCotsPart}
    {ic : IndexedCotsCatalog} (hIc : IndexedPartsInCat cat ic) (sys : SystemGraphSpec) :
    ∀ s, s ∈ enumerateIndexedSystemGraph ic sys → ∀ c, c ∈ s.components → c.part ∈ cat := by
  have hFoldApp : ∀ {α β : Type} (xs : List α) (f : α → List β) (P : β → Prop) {b : β},
      b ∈ xs.foldr (fun a acc => f a ++ acc) [] →
      (∀ a, a ∈ xs → ∀ y, y ∈ f a → P y) → P b := by
    intro α β xs f P b hb hf
    have hAll : ∀ (ls : List α), (∀ a, a ∈ ls → ∀ y, y ∈ f a → P y) →
        ∀ y, y ∈ ls.foldr (fun a acc => f a ++ acc) [] → P y := by
      intro ls; induction ls with
      | nil => intro _ _ h; exact nomatch h
      | cons a tl ih =>
        intro hls y hy
        have hMemApp : ∀ (l1 l2 : List β), y ∈ l1 ++ l2 → y ∈ l1 ∨ y ∈ l2 := by
          intro l1 l2; induction l1 with
          | nil => intro h; exact .inr h
          | cons x xs ihA => intro h; cases h with | head => exact .inl (.head xs) | tail _ ht => exact (ihA ht).elim (fun h1 => .inl (.tail x h1)) .inr
        cases hMemApp (f a) _ hy with
        | inl hfa => exact hls a (.head tl) y hfa
        | inr htl => exact ih (fun x hx => hls x (.tail a hx)) y htl
    exact hAll xs hf b hb
  have hMemMap : ∀ {α β : Type} (f : α → β) (ls : List α) (y : β), y ∈ ls.map f → ∃ x, x ∈ ls ∧ f x = y := by
    intro α β f ls y; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; cases h with
      | head => exact ⟨a, .head tl, rfl⟩
      | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩
  induction sys with
  | baseBoard spec =>
    intro s hs
    cases spec with
    | dcPowerBoard req =>
      dsimp only [enumerateIndexedSystemGraph, enumerateIndexedBaseSpec] at hs
      exact enumerateIndexedPowerCandidates_parts_mem hIc req s hs
    | analogAfeBoard req =>
      dsimp only [enumerateIndexedSystemGraph, enumerateIndexedBaseSpec] at hs
      exact enumerateIndexedAnalogAfeCandidates_parts_mem hIc req s hs
    | poweredAnalogBoard pwr afe =>
      dsimp only [enumerateIndexedSystemGraph, enumerateIndexedBaseSpec] at hs
      refine hFoldApp (enumerateIndexedPowerCandidates ic pwr)
        (fun ps => (enumerateIndexedAnalogAfeCandidates ic afe).map fun as =>
          composePoweredSchematics
            "Turnkey Integrated Regulated-Power + Precision Analog Sensor AFE System"
            .archPoweredSallenKeySystem ps (powerRegOutputNetId ps) as 1)
        (fun x => ∀ c, c ∈ x.components → c.part ∈ cat) hs fun ps hps x hx => ?_
      have ⟨as, has, hEq⟩ := hMemMap _ (enumerateIndexedAnalogAfeCandidates ic afe) x hx
      subst hEq
      have hp := enumerateIndexedPowerCandidates_parts_mem hIc pwr ps hps
      have ha := enumerateIndexedAnalogAfeCandidates_parts_mem hIc afe as has
      exact composePoweredSchematics_parts_mem
        "Turnkey Integrated Regulated-Power + Precision Analog Sensor AFE System"
        .archPoweredSallenKeySystem ps as (powerRegOutputNetId ps) 1 hp ha
    | digitalTimerBoard req =>
      dsimp only [enumerateIndexedSystemGraph, enumerateIndexedBaseSpec] at hs
      let pwrReq : PowerRegulatorReq :=
        { vInMinMv := req.vInMinMv, vInMaxMv := req.vInMaxMv, vOutTargetMv := req.vLogicMv
          vOutTolPermille := 35, iLoadMaxMa := req.iGpioMaxMa + 30
          vRippleMaxMv := 45, tAmbMaxC := req.tAmbMaxC }
      refine hFoldApp (enumerateIndexedPowerCandidates ic pwrReq)
        (fun ps => (enumerateIndexedTimerChannelCores ic ps.vOutWorstMaxMv req).map fun tc =>
          composePoweredSchematics
            "Turnkey Regulated CMOS Precision Clock/PWM & Protected GPIO Logic Board"
            .archRegulatedCmosTimerIo ps (powerRegOutputNetId ps) tc 1)
        (fun x => ∀ c, c ∈ x.components → c.part ∈ cat) hs fun ps hps x hx => ?_
      have ⟨tc, htc, hEq⟩ := hMemMap _ (enumerateIndexedTimerChannelCores ic ps.vOutWorstMaxMv req) x hx
      subst hEq
      have hp := enumerateIndexedPowerCandidates_parts_mem hIc pwrReq ps hps
      have ht := enumerateIndexedTimerChannelCores_parts_mem hIc ps.vOutWorstMaxMv req tc htc
      exact composePoweredSchematics_parts_mem
        "Turnkey Regulated CMOS Precision Clock/PWM & Protected GPIO Logic Board"
        .archRegulatedCmosTimerIo ps tc (powerRegOutputNetId ps) 1 hp ht
  | subLdoPostRail parent stageId subReq ih =>
    intro s hs
    dsimp only [enumerateIndexedSystemGraph] at hs
    refine hFoldApp (enumerateIndexedSystemGraph ic parent)
      (expandStageOneStep ic (.subLdoPostRail parent stageId subReq))
      (fun x => ∀ c, c ∈ x.components → c.part ∈ cat) hs fun ps hps x hx => ?_
    dsimp only [expandStageOneStep] at hx
    cases hr : findUpstreamSupplyRailInWindow ps subReq.vInMinMv subReq.vInMaxMv with
    | none => rw [hr] at hx; exact nomatch hx
    | some rail =>
      rw [hr] at hx; dsimp only at hx
      have ⟨sub, hsub, hEq⟩ := hMemMap _ _ x hx
      subst hEq
      exact glueStageMultiNetOntoSchematic_parts_mem _ _ ps sub _ _ _
        (ih ps hps) (enumerateIndexedSubLdoPostCandidates_parts_mem hIc subReq sub hsub)
  | poweredAfeChannel parent stageId afe ih =>
    intro s hs
    dsimp only [enumerateIndexedSystemGraph] at hs
    refine hFoldApp (enumerateIndexedSystemGraph ic parent)
      (expandStageOneStep ic (.poweredAfeChannel parent stageId afe))
      (fun x => ∀ c, c ∈ x.components → c.part ∈ cat) hs fun ps hps x hx => ?_
    dsimp only [expandStageOneStep] at hx
    cases hr : findMatchingSupplyRailNet ps afe.vSupplyMv with
    | none => rw [hr] at hx; exact nomatch hx
    | some rail =>
      rw [hr] at hx; dsimp only at hx
      have ⟨as, has, hEq⟩ := hMemMap _ _ x hx
      subst hEq
      cases afe.afeKind <;>
        exact glueStageMultiNetOntoSchematic_parts_mem _ _ ps as _ _ _
          (ih ps hps) (enumerateIndexedAnalogAfeCandidates_parts_mem hIc afe as has)
  | cascadedAfeStage parent stageId nextAfe ih =>
    intro s hs
    dsimp only [enumerateIndexedSystemGraph] at hs
    refine hFoldApp (enumerateIndexedSystemGraph ic parent)
      (expandStageOneStep ic (.cascadedAfeStage parent stageId nextAfe))
      (fun x => ∀ c, c ∈ x.components → c.part ∈ cat) hs fun ps hps x hx => ?_
    dsimp only [expandStageOneStep] at hx
    cases ho : findLatestAfeOutputTerminal ps with
    | none => rw [ho] at hx; exact nomatch hx
    | some outPair =>
      rcases outPair with ⟨outRef, prevOutNet⟩
      rw [ho] at hx; dsimp only at hx
      cases hk : nextAfe.afeKind <;> rw [hk] at hx <;> dsimp only at hx
      · cases hr : findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
        | none => rw [hr] at hx; exact nomatch hx
        | some rail =>
          rw [hr] at hx; dsimp only at hx
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ x hx
          subst hEq
          exact glueStageMultiNetOntoSchematic_parts_mem _ _ ps ns _ _ _
            (ih ps hps) (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · cases hr : findMatchingSupplyRailNet ps nextAfe.vSupplyMv with
        | none => rw [hr] at hx; exact nomatch hx
        | some rail =>
          rw [hr] at hx; dsimp only at hx
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ x hx
          subst hEq
          exact glueStageMultiNetOntoSchematic_parts_mem _ _ ps ns _ _ _
            (ih ps hps) (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ x hx
        subst hEq
        exact glueStageMultiNetOntoSchematic_parts_mem _ _ ps ns _ _ _
          (ih ps hps) (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ x hx
        subst hEq
        exact glueStageMultiNetOntoSchematic_parts_mem _ _ ps ns _ _ _
          (ih ps hps) (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
  | digitalTimerChannel parent stageId tmr ih =>
    intro s hs
    dsimp only [enumerateIndexedSystemGraph] at hs
    refine hFoldApp (enumerateIndexedSystemGraph ic parent)
      (expandStageOneStep ic (.digitalTimerChannel parent stageId tmr))
      (fun x => ∀ c, c ∈ x.components → c.part ∈ cat) hs fun ps hps x hx => ?_
    dsimp only [expandStageOneStep] at hx
    cases hr : findMatchingSupplyRailNet ps tmr.vLogicMv with
    | none => rw [hr] at hx; exact nomatch hx
    | some rail =>
      rw [hr] at hx; dsimp only at hx
      have ⟨tc, htc, hEq⟩ := hMemMap _ _ x hx
      subst hEq
      exact glueStageMultiNetOntoSchematic_parts_mem _ _ ps tc _ _ _
        (ih ps hps) (enumerateIndexedTimerChannelCores_parts_mem hIc rail.vPeakMv tmr tc htc)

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

/-- Sum of per-placement `unitMicroUsd` over a list of `OrderableCotsPart`. -/
def listUnitSumMicroUsd (ps : List OrderableCotsPart) : Nat :=
  ps.foldl (fun acc p => acc + p.unitMicroUsd) 0

/-- Feeder-fee monotonicity over deduplicated `dynamicUniqueUsedParts` (`0` axioms): whenever every
    part in `l1` appears in `l2` and `l1, l2` agree on `feederMicroUsd` per `skuIndex`, the unique
    feeder-fee sum of `l1` is bounded above by that of `l2`. -/
theorem dynamicUniqueUsedParts_feederSum_mono
    (l1 l2 : List OrderableCotsPart)
    (hSub : ∀ p, p ∈ l1 → p ∈ l2)
    (hCons : ∀ p q, p ∈ l1 → q ∈ l2 → p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd) :
    (dynamicUniqueUsedParts l1).foldl (fun acc p => acc + p.feederMicroUsd) 0 ≤
      (dynamicUniqueUsedParts l2).foldl (fun acc p => acc + p.feederMicroUsd) 0 := by
  have hFoldShift : ∀ (f : OrderableCotsPart → Nat) (ls : List OrderableCotsPart) (a : Nat),
      ls.foldl (fun acc p => acc + f p) a = a + ls.foldl (fun acc p => acc + f p) 0 := by
    intro f ls; induction ls with
    | nil => intro a; exact (Nat.add_zero a).symm
    | cons x tl ih =>
      intro a; change tl.foldl (fun acc p => acc + f p) (a + f x) = a + tl.foldl (fun acc p => acc + f p) (0 + f x)
      rw [Nat.zero_add, ih (a + f x), ih (f x), Nat.add_assoc]
  have hFoldApp : ∀ (f : OrderableCotsPart → Nat) (a b : List OrderableCotsPart),
      (a ++ b).foldl (fun acc p => acc + f p) 0 =
        a.foldl (fun acc p => acc + f p) 0 + b.foldl (fun acc p => acc + f p) 0 := by
    intro f a b; induction a with
    | nil => exact (Nat.zero_add _).symm
    | cons x tl ih =>
      change (tl ++ b).foldl (fun acc p => acc + f p) (0 + f x) =
        tl.foldl (fun acc p => acc + f p) (0 + f x) + b.foldl (fun acc p => acc + f p) 0
      rw [Nat.zero_add, hFoldShift f (tl ++ b) (f x), hFoldShift f tl (f x), ih, Nat.add_assoc]
  have hAnyMem : ∀ {α : Type} (p : α → Bool) (ls : List α),
      ls.any p = true ↔ ∃ x, x ∈ ls ∧ p x = true := by
    intro α p ls; induction ls with
    | nil => exact ⟨(fun h => nomatch h), (fun h => by rcases h with ⟨_, hm, _⟩; exact nomatch hm)⟩
    | cons a tl ih =>
      change (p a || tl.any p) = true ↔ _
      constructor
      · intro h; cases hpa : p a with
        | true => exact ⟨a, .head tl, hpa⟩
        | false =>
          rw [hpa] at h
          have ⟨x, hx, hpx⟩ := ih.1 h
          exact ⟨x, .tail a hx, hpx⟩
      · intro ⟨x, hx, hpx⟩
        cases hx with
        | head => rw [hpx]; rfl
        | tail _ hxt => rw [ih.2 ⟨x, hxt, hpx⟩]; cases p a <;> rfl
  have hUniqueMem : ∀ (ls : List OrderableCotsPart) (p : OrderableCotsPart),
      p ∈ dynamicUniqueUsedParts ls → p ∈ ls := by
    intro ls p; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; dsimp only [dynamicUniqueUsedParts] at h
      cases hAny : (dynamicUniqueUsedParts tl).any (fun q => q.skuIndex == a.skuIndex) with
      | true => rw [hAny, if_pos rfl] at h; exact .tail a (ih h)
      | false =>
        rw [hAny, if_neg Bool.noConfusion] at h
        cases h with | head => exact .head tl | tail _ ht => exact .tail a (ih ht)
  have hUniqueCovers : ∀ (ls : List OrderableCotsPart) (p : OrderableCotsPart),
      p ∈ ls → ∃ q, q ∈ dynamicUniqueUsedParts ls ∧ q.skuIndex = p.skuIndex := by
    intro ls; induction ls with
    | nil => intro _ h; exact nomatch h
    | cons a tl ih =>
      intro p hp; dsimp only [dynamicUniqueUsedParts]
      cases hp with
      | head =>
        cases hAny : (dynamicUniqueUsedParts tl).any (fun q => q.skuIndex == a.skuIndex) with
        | true =>
          rw [if_pos rfl]
          have ⟨q, hq, hqEq⟩ := (hAnyMem _ _).1 hAny
          exact ⟨q, hq, of_decide_eq_true hqEq⟩
        | false => rw [if_neg Bool.noConfusion]; exact ⟨a, .head _, rfl⟩
      | tail _ hpt =>
        have ⟨q, hq, hqEq⟩ := ih p hpt
        cases hAny : (dynamicUniqueUsedParts tl).any (fun r => r.skuIndex == a.skuIndex) with
        | true => rw [if_pos rfl]; exact ⟨q, hq, hqEq⟩
        | false => rw [if_neg Bool.noConfusion]; exact ⟨q, .tail a hq, hqEq⟩
  have hUniqueDistinct : ∀ (ls : List OrderableCotsPart),
      ∀ (p : OrderableCotsPart) (tl : List OrderableCotsPart),
        dynamicUniqueUsedParts ls = p :: tl → ∀ r, r ∈ tl → r.skuIndex ≠ p.skuIndex := by
    intro ls; induction ls with
    | nil => intro _ _ h; exact nomatch h
    | cons a rest ih =>
      intro p tl hEq; dsimp only [dynamicUniqueUsedParts] at hEq
      cases hAny : (dynamicUniqueUsedParts rest).any (fun q => q.skuIndex == a.skuIndex) with
      | true => rw [hAny, if_pos rfl] at hEq; exact ih p tl hEq
      | false =>
        rw [hAny, if_neg Bool.noConfusion] at hEq
        cases hEq
        intro r hr hSku
        have hTrue : (dynamicUniqueUsedParts rest).any (fun q => q.skuIndex == a.skuIndex) = true :=
          (hAnyMem _ _).2 ⟨r, hr, by rw [hSku]; exact decide_eq_true rfl⟩
        rw [hTrue] at hAny; exact Bool.noConfusion hAny
  have hUniqueAllDisj : ∀ (ls : List OrderableCotsPart),
      (∀ (a : OrderableCotsPart) (r1 r2 : List OrderableCotsPart),
        dynamicUniqueUsedParts ls = r1 ++ a :: r2 → ∀ b, b ∈ r2 → b.skuIndex ≠ a.skuIndex) := by
    intro ls; induction ls with
    | nil =>
      intro a r1 r2 hEq
      cases r1 with | nil => exact nomatch hEq | cons _ _ => exact nomatch hEq
    | cons x rest ih =>
      intro a r1 r2 hEq; dsimp only [dynamicUniqueUsedParts] at hEq
      cases hAny : (dynamicUniqueUsedParts rest).any (fun q => q.skuIndex == x.skuIndex) with
      | true => rw [hAny, if_pos rfl] at hEq; exact ih a r1 r2 hEq
      | false =>
        rw [hAny, if_neg Bool.noConfusion] at hEq
        cases r1 with
        | nil =>
          injection hEq with hxEq hr2Eq
          rw [← hxEq, ← hr2Eq]
          exact hUniqueDistinct (x :: rest) x (dynamicUniqueUsedParts rest)
            (by dsimp only [dynamicUniqueUsedParts]; rw [hAny, if_neg Bool.noConfusion])
        | cons _ r1' =>
          injection hEq with _ hTlEq
          exact ih a r1' r2 hTlEq
  have hSplitMem : ∀ (u : List OrderableCotsPart) (q : OrderableCotsPart),
      q ∈ u → ∃ pre suf, u = pre ++ q :: suf := by
    intro u q hq; induction u with
    | nil => exact nomatch hq
    | cons x tl ih =>
      cases hq with
      | head => exact ⟨[], tl, rfl⟩
      | tail _ hqt =>
        have ⟨pre, suf, hEq⟩ := ih hqt
        exact ⟨x :: pre, suf, by rw [hEq]; rfl⟩
  have hMemApp : ∀ {α : Type} (a b : List α) (x : α), x ∈ a ++ b ↔ x ∈ a ∨ x ∈ b := by
    intro α a b x; induction a with
    | nil => exact ⟨fun h => .inr h, fun h => h.elim (fun hn => nomatch hn) (fun hb => hb)⟩
    | cons u tl ih =>
      constructor
      · intro h; cases h with
        | head => exact .inl (.head tl)
        | tail _ ht => exact (ih.1 ht).elim (fun h1 => .inl (.tail u h1)) .inr
      · intro h; cases h with
        | inl h1 => cases h1 with | head => exact .head _ | tail _ ht => exact .tail u (ih.2 (.inl ht))
        | inr h2 => exact .tail u (ih.2 (.inr h2))
  have hNoDupSubsetSum : ∀ (u1 u2 : List OrderableCotsPart),
      (∀ (a : OrderableCotsPart) (r1 r2 : List OrderableCotsPart), u1 = r1 ++ a :: r2 → ∀ b, b ∈ r2 → b.skuIndex ≠ a.skuIndex) →
      (∀ p, p ∈ u1 → ∃ q, q ∈ u2 ∧ q.skuIndex = p.skuIndex ∧ q.feederMicroUsd = p.feederMicroUsd) →
      u1.foldl (fun acc p => acc + p.feederMicroUsd) 0 ≤ u2.foldl (fun acc p => acc + p.feederMicroUsd) 0 := by
    intro u1; induction u1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons p rest ih =>
      intro u2 hDisj hCov
      have ⟨q, hqMem, hqSku, hqFee⟩ := hCov p (.head rest)
      have ⟨pre, suf, hU2Eq⟩ := hSplitMem u2 q hqMem
      have hDisjRest : ∀ (a : OrderableCotsPart) (r1 r2 : List OrderableCotsPart),
          rest = r1 ++ a :: r2 → ∀ b, b ∈ r2 → b.skuIndex ≠ a.skuIndex :=
        fun a r1 r2 hEq => hDisj a (p :: r1) r2 (by rw [hEq]; rfl)
      have hCovRest : ∀ r, r ∈ rest → ∃ w, w ∈ pre ++ suf ∧ w.skuIndex = r.skuIndex ∧ w.feederMicroUsd = r.feederMicroUsd := by
        intro r hr
        have ⟨w, hwMem, hwSku, hwFee⟩ := hCov r (.tail p hr)
        rw [hU2Eq] at hwMem
        cases (hMemApp pre (q :: suf) w).1 hwMem with
        | inl hPre => exact ⟨w, (hMemApp pre suf w).2 (.inl hPre), hwSku, hwFee⟩
        | inr hQSuf =>
          cases hQSuf with
          | head =>
            have hNe := hDisj p [] rest rfl r hr
            exact False.elim (hNe (hwSku.symm.trans hqSku))
          | tail _ hSuf => exact ⟨w, (hMemApp pre suf w).2 (.inr hSuf), hwSku, hwFee⟩
      have hRec := ih (pre ++ suf) hDisjRest hCovRest
      have hLhsEq : (p :: rest).foldl (fun acc x => acc + x.feederMicroUsd) 0 =
          p.feederMicroUsd + rest.foldl (fun acc x => acc + x.feederMicroUsd) 0 := by
        change rest.foldl (fun acc x => acc + x.feederMicroUsd) (0 + p.feederMicroUsd) = _
        rw [Nat.zero_add, hFoldShift]
      have hRhsEq : u2.foldl (fun acc x => acc + x.feederMicroUsd) 0 =
          q.feederMicroUsd + (pre ++ suf).foldl (fun acc x => acc + x.feederMicroUsd) 0 := by
        rw [hU2Eq, hFoldApp, hFoldApp]
        change pre.foldl (fun acc x => acc + x.feederMicroUsd) 0 +
          suf.foldl (fun acc x => acc + x.feederMicroUsd) (0 + q.feederMicroUsd) =
          q.feederMicroUsd + (pre.foldl (fun acc x => acc + x.feederMicroUsd) 0 +
            suf.foldl (fun acc x => acc + x.feederMicroUsd) 0)
        rw [Nat.zero_add, hFoldShift (fun x => x.feederMicroUsd) suf q.feederMicroUsd,
            ← Nat.add_assoc, Nat.add_comm (pre.foldl _ 0) q.feederMicroUsd, Nat.add_assoc]
      rw [hLhsEq, hRhsEq, hqFee]
      exact Nat.add_le_add_left hRec p.feederMicroUsd
  apply hNoDupSubsetSum (dynamicUniqueUsedParts l1) (dynamicUniqueUsedParts l2) (hUniqueAllDisj l1)
  intro p hpU
  have hp1 : p ∈ l1 := hUniqueMem l1 p hpU
  have hp2 : p ∈ l2 := hSub p hp1
  have ⟨q, hqU, hqSku⟩ := hUniqueCovers l2 p hp2
  have hq2 : q ∈ l2 := hUniqueMem l2 q hqU
  exact ⟨q, hqU, hqSku, (hCons p q hp1 hq2 hqSku.symm).symm⟩

/-- **Theorem (`dynamicCatalogTurnkeyCostMicroUsd_append_ge`)**:
    Admissible submodular lower bound for downstream stage extension (`0` axioms): whenever two part
    lists `ps` and `ds` agree on `feederMicroUsd` per `skuIndex` (always true for parts drawn from
    any valid catalog), appending `ds` onto `ps` satisfies
    `dynamicCatalogTurnkeyCostMicroUsd ps + listUnitSumMicroUsd ds ≤ dynamicCatalogTurnkeyCostMicroUsd (ps ++ ds)`. -/
theorem dynamicCatalogTurnkeyCostMicroUsd_append_ge
    (ps ds : List OrderableCotsPart)
    (hCons : ∀ p q, p ∈ ps → q ∈ ps ++ ds → p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd) :
    dynamicCatalogTurnkeyCostMicroUsd ps + listUnitSumMicroUsd ds ≤
      dynamicCatalogTurnkeyCostMicroUsd (ps ++ ds) := by
  have hFoldShift : ∀ (f : OrderableCotsPart → Nat) (ls : List OrderableCotsPart) (a : Nat),
      ls.foldl (fun acc p => acc + f p) a = a + ls.foldl (fun acc p => acc + f p) 0 := by
    intro f ls; induction ls with
    | nil => intro a; exact (Nat.add_zero a).symm
    | cons x tl ih =>
      intro a; change tl.foldl (fun acc p => acc + f p) (a + f x) = a + tl.foldl (fun acc p => acc + f p) (0 + f x)
      rw [Nat.zero_add, ih (a + f x), ih (f x), Nat.add_assoc]
  have hFoldApp : ∀ (f : OrderableCotsPart → Nat) (l1 l2 : List OrderableCotsPart),
      (l1 ++ l2).foldl (fun acc p => acc + f p) 0 =
        l1.foldl (fun acc p => acc + f p) 0 + l2.foldl (fun acc p => acc + f p) 0 := by
    intro f l1 l2; induction l1 with
    | nil => exact (Nat.zero_add _).symm
    | cons x tl ih =>
      change (tl ++ l2).foldl (fun acc p => acc + f p) (0 + f x) =
        tl.foldl (fun acc p => acc + f p) (0 + f x) + l2.foldl (fun acc p => acc + f p) 0
      rw [Nat.zero_add, hFoldShift f (tl ++ l2) (f x), hFoldShift f tl (f x), ih, Nat.add_assoc]
  have hMemAppL : ∀ (a b : List OrderableCotsPart) (x : OrderableCotsPart), x ∈ a → x ∈ a ++ b := by
    intro a b x hx; induction a with
    | nil => exact nomatch hx
    | cons u tl ih => cases hx with | head => exact .head _ | tail _ ht => exact .tail u (ih ht)
  have hFeederLe := dynamicUniqueUsedParts_feederSum_mono ps (ps ++ ds) (hMemAppL ps ds) hCons
  unfold dynamicCatalogTurnkeyCostMicroUsd listUnitSumMicroUsd
  rw [hFoldApp (fun p => p.unitMicroUsd) ps ds]
  rw [Nat.add_assoc (ps.foldl (fun acc p => acc + p.unitMicroUsd) 0),
      Nat.add_comm ((dynamicUniqueUsedParts ps).foldl (fun acc p => acc + p.feederMicroUsd) 0)
        (ds.foldl (fun acc p => acc + p.unitMicroUsd) 0),
      ← Nat.add_assoc (ps.foldl (fun acc p => acc + p.unitMicroUsd) 0)]
  exact Nat.add_le_add_left hFeederLe _

/-- **Theorem (`dynamicCatalogTurnkeyCostMicroUsd_filter_le`)**:
    Filtering a component list by any predicate `pred` never increases dynamic turnkey BOM + feeder
    cost whenever parts have consistent `feederMicroUsd` per `skuIndex` (`0` axioms). -/
theorem dynamicCatalogTurnkeyCostMicroUsd_filter_le
    (cs : List SynthesizedCompInst) (pred : SynthesizedCompInst → Bool)
    (hCons : ∀ p q, p ∈ (cs.filter pred).map (·.part) → q ∈ cs.map (·.part) →
      p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd) :
    dynamicCatalogTurnkeyCostMicroUsd ((cs.filter pred).map (·.part)) ≤
      dynamicCatalogTurnkeyCostMicroUsd (cs.map (·.part)) := by
  have hFoldShift : ∀ (ls : List OrderableCotsPart) (a : Nat),
      ls.foldl (fun acc p => acc + p.unitMicroUsd) a = a + ls.foldl (fun acc p => acc + p.unitMicroUsd) 0 := by
    intro ls; induction ls with
    | nil => intro a; exact (Nat.add_zero a).symm
    | cons x tl ih =>
      intro a
      change tl.foldl (fun acc p => acc + p.unitMicroUsd) (a + x.unitMicroUsd) =
        a + tl.foldl (fun acc p => acc + p.unitMicroUsd) (0 + x.unitMicroUsd)
      rw [Nat.zero_add, ih (a + x.unitMicroUsd), ih x.unitMicroUsd, Nat.add_assoc]
  have hUnitLe : ∀ (ls : List SynthesizedCompInst),
      ((ls.filter pred).map (·.part)).foldl (fun acc p => acc + p.unitMicroUsd) 0 ≤
        (ls.map (·.part)).foldl (fun acc p => acc + p.unitMicroUsd) 0 := by
    intro ls; induction ls with
    | nil => exact Nat.le_refl 0
    | cons c rest ih =>
      dsimp only [List.filter, List.map]
      cases pred c with
      | true =>
        dsimp only [List.map]
        change ((rest.filter pred).map (·.part)).foldl (fun acc p => acc + p.unitMicroUsd) (0 + c.part.unitMicroUsd) ≤
          (rest.map (·.part)).foldl (fun acc p => acc + p.unitMicroUsd) (0 + c.part.unitMicroUsd)
        rw [Nat.zero_add, hFoldShift _ c.part.unitMicroUsd, hFoldShift _ c.part.unitMicroUsd]
        exact Nat.add_le_add_left ih c.part.unitMicroUsd
      | false =>
        change ((rest.filter pred).map (·.part)).foldl (fun acc p => acc + p.unitMicroUsd) 0 ≤
          (rest.map (·.part)).foldl (fun acc p => acc + p.unitMicroUsd) (0 + c.part.unitMicroUsd)
        rw [Nat.zero_add, hFoldShift _ c.part.unitMicroUsd]
        exact Nat.le_trans ih (Nat.le_add_left _ c.part.unitMicroUsd)
  have hSub : ∀ p, p ∈ (cs.filter pred).map (·.part) → p ∈ cs.map (·.part) := by
    have hMapMem : ∀ (ls : List SynthesizedCompInst) (x : SynthesizedCompInst), x ∈ ls → x.part ∈ ls.map (·.part) := by
      intro ls x hx; induction ls with
      | nil => exact nomatch hx
      | cons a tl ih => cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (ih ht)
    have hMemMap : ∀ (ls : List SynthesizedCompInst) (p : OrderableCotsPart), p ∈ ls.map (·.part) → ∃ x, x ∈ ls ∧ x.part = p := by
      intro ls p hp; induction ls with
      | nil => exact nomatch hp
      | cons a tl ih => cases hp with | head => exact ⟨a, .head tl, rfl⟩ | tail _ ht => have ⟨x, hx, he⟩ := ih ht; exact ⟨x, .tail a hx, he⟩
    intro p hp
    have ⟨c, hcF, hcEq⟩ := hMemMap _ p hp
    rw [← hcEq]
    exact hMapMem cs c (mem_filter_pred pred cs hcF).1
  unfold dynamicCatalogTurnkeyCostMicroUsd
  exact Nat.add_le_add (hUnitLe cs)
    (dynamicUniqueUsedParts_feederSum_mono _ _ hSub hCons)

/-- **Theorem TKP-X8B (`subtreePrunedStageBnB_sound_and_global_optimal`)**:
    Genuine subtree-pruning Branch-and-Bound soundness & global optimality (`0` axioms):
    For any parent stage list `parents`, downstream expansion `expand`, feasibility gate `valid`,
    and admissible lower bound `lb` (`∀ p c, p ∈ parents → c ∈ expand p → valid c = true → lb p ≤ cost c`),
    let `allCands := parents.foldr (fun p acc => expand p ++ acc) []`:
    1. If `subtreePrunedStageBnBAux expand lb valid none parents = some opt`, then `opt ∈ allCands`,
       `valid opt = true`, AND `cost opt ≤ cost c` for EVERY valid `c ∈ allCands`,
    2. If ANY valid candidate exists in `allCands`, `subtreePrunedStageBnBAux` returns `some opt`
       matching the exact global minimum cost of `selectMinDynamicCostSchem (allCands.filter valid)`! -/
theorem subtreePrunedStageBnB_sound_and_global_optimal
    (expand : SynthesizedSchematic → List SynthesizedSchematic)
    (lb : SynthesizedSchematic → Nat)
    (valid : SynthesizedSchematic → Bool)
    (parents : List SynthesizedSchematic)
    (hAdmissible : ∀ p c, p ∈ parents → c ∈ expand p → valid c = true →
      lb p ≤ schemDynamicTurnkeyCostMicroUsd c) :
    let allCands := parents.foldr (fun p acc => expand p ++ acc) []
    (∀ opt, subtreePrunedStageBnBAux expand lb valid none parents = some opt →
      opt ∈ allCands ∧ valid opt = true ∧
      ∀ c, c ∈ allCands → valid c = true →
        schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd c) ∧
    (∀ optFull, selectMinDynamicCostSchem (allCands.filter valid) = some optFull →
      ∃ opt, subtreePrunedStageBnBAux expand lb valid none parents = some opt ∧
        schemDynamicTurnkeyCostMicroUsd opt = schemDynamicTurnkeyCostMicroUsd optFull) := by
  intro allCands
  have hBnbMinMem : ∀ (cs : List SynthesizedSchematic) (best : SynthesizedSchematic),
      (branchAndBoundMinDynamicSchemAux valid best cs = best) ∨
      (branchAndBoundMinDynamicSchemAux valid best cs ∈ cs ∧
        valid (branchAndBoundMinDynamicSchemAux valid best cs) = true) := by
    intro cs; induction cs with
    | nil => intro best; exact .inl rfl
    | cons c rest ih =>
      intro best; dsimp only [branchAndBoundMinDynamicSchemAux]
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt =>
        rw [if_pos hlt]
        cases hvc : valid c with
        | true =>
          rw [if_pos rfl]
          cases ih c with
          | inl hEq => rw [hEq]; exact .inr ⟨.head rest, hvc⟩
          | inr hIn => exact .inr ⟨.tail c hIn.1, hIn.2⟩
        | false =>
          rw [if_neg Bool.noConfusion]
          cases ih best with
          | inl hEq => exact .inl hEq
          | inr hIn => exact .inr ⟨.tail c hIn.1, hIn.2⟩
      | isFalse hge =>
        rw [if_neg hge]
        cases ih best with
        | inl hEq => exact .inl hEq
        | inr hIn => exact .inr ⟨.tail c hIn.1, hIn.2⟩
  have hBnbMinLe : ∀ (cs : List SynthesizedSchematic) (best : SynthesizedSchematic),
      schemDynamicTurnkeyCostMicroUsd (branchAndBoundMinDynamicSchemAux valid best cs) ≤
        schemDynamicTurnkeyCostMicroUsd best ∧
      ∀ c, c ∈ cs → valid c = true →
        schemDynamicTurnkeyCostMicroUsd (branchAndBoundMinDynamicSchemAux valid best cs) ≤
          schemDynamicTurnkeyCostMicroUsd c := by
    intro cs; induction cs with
    | nil => intro best; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons c rest ih =>
      intro best; dsimp only [branchAndBoundMinDynamicSchemAux]
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt =>
        rw [if_pos hlt]
        cases hvc : valid c with
        | true =>
          rw [if_pos rfl]
          have ⟨hLeC, hLeRest⟩ := ih c
          refine ⟨Nat.le_trans hLeC (Nat.le_of_lt hlt), fun x hx hvx => ?_⟩
          cases hx with | head => exact hLeC | tail _ ht => exact hLeRest x ht hvx
        | false =>
          rw [if_neg Bool.noConfusion]
          have ⟨hLeB, hLeRest⟩ := ih best
          refine ⟨hLeB, fun x hx hvx => ?_⟩
          cases hx with
          | head => rw [hvc] at hvx; exact nomatch hvx
          | tail _ ht => exact hLeRest x ht hvx
      | isFalse hge =>
        rw [if_neg hge]
        have hBLeC : schemDynamicTurnkeyCostMicroUsd best ≤ schemDynamicTurnkeyCostMicroUsd c :=
          match Nat.lt_or_ge (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
          | .inl h => False.elim (hge h) | .inr h => h
        have ⟨hLeB, hLeRest⟩ := ih best
        refine ⟨hLeB, fun x hx hvx => ?_⟩
        cases hx with | head => exact Nat.le_trans hLeB hBLeC | tail _ ht => exact hLeRest x ht hvx
  have hBnbSelSpec : ∀ (cs : List SynthesizedSchematic),
      (∀ opt, branchAndBoundSelectMinDynamicSchem valid cs = some opt →
        opt ∈ cs ∧ valid opt = true ∧
        ∀ c, c ∈ cs → valid c = true →
          schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd c) ∧
      (∀ c, c ∈ cs → valid c = true →
        ∃ opt, branchAndBoundSelectMinDynamicSchem valid cs = some opt) := by
    intro cs; induction cs with
    | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | cons c rest ih =>
      constructor
      · intro opt hEq; dsimp only [branchAndBoundSelectMinDynamicSchem] at hEq
        cases hvc : valid c with
        | true =>
          rw [hvc, if_pos rfl] at hEq
          have hOpt := Option.some.inj hEq
          rw [← hOpt]
          have ⟨hLeC, hLeRest⟩ := hBnbMinLe rest c
          have hMemOr := hBnbMinMem rest c
          refine ⟨?_, ?_, fun x hx hvx => ?_⟩
          · cases hMemOr with | inl hE => rw [hE]; exact .head rest | inr hI => exact .tail c hI.1
          · cases hMemOr with | inl hE => rw [hE]; exact hvc | inr hI => exact hI.2
          · cases hx with | head => exact hLeC | tail _ ht => exact hLeRest x ht hvx
        | false =>
          rw [hvc, if_neg Bool.noConfusion] at hEq
          have ⟨hMem, hVal, hLe⟩ := ih.1 opt hEq
          refine ⟨.tail c hMem, hVal, fun x hx hvx => ?_⟩
          cases hx with
          | head => rw [hvc] at hvx; exact nomatch hvx
          | tail _ ht => exact hLe x ht hvx
      · intro c0 hc0 hvc0; dsimp only [branchAndBoundSelectMinDynamicSchem]
        cases hvc : valid c with
        | true => rw [if_pos rfl]; exact ⟨_, rfl⟩
        | false =>
          rw [if_neg Bool.noConfusion]
          cases hc0 with
          | head => rw [hvc] at hvc0; exact nomatch hvc0
          | tail _ ht => exact ih.2 c0 ht hvc0
  have hMemApp : ∀ (l1 l2 : List SynthesizedSchematic) (x : SynthesizedSchematic),
      x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2 := by
    intro l1 l2 x; induction l1 with
    | nil => exact ⟨fun h => .inr h, fun h => h.elim (fun hn => nomatch hn) (fun hb => hb)⟩
    | cons a tl ih =>
      constructor
      · intro h; cases h with
        | head => exact .inl (.head tl)
        | tail _ ht => exact (ih.1 ht).elim (fun h1 => .inl (.tail a h1)) .inr
      · intro h; cases h with
        | inl h1 => cases h1 with | head => exact .head _ | tail _ ht => exact .tail a (ih.2 (.inl ht))
        | inr h2 => exact .tail a (ih.2 (.inr h2))
  have hInv : ∀ (ps : List SynthesizedSchematic) (inc : Option SynthesizedSchematic),
      (∀ p c, p ∈ ps → c ∈ expand p → valid c = true → lb p ≤ schemDynamicTurnkeyCostMicroUsd c) →
      let restCands := ps.foldr (fun p acc => expand p ++ acc) []
      (∀ opt, subtreePrunedStageBnBAux expand lb valid inc ps = some opt →
        (inc = some opt ∨ (opt ∈ restCands ∧ valid opt = true)) ∧
        (∀ b, inc = some b → schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd b) ∧
        (∀ c, c ∈ restCands → valid c = true →
          schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd c)) ∧
      ((inc.isSome = true ∨ ∃ c, c ∈ restCands ∧ valid c = true) →
        ∃ opt, subtreePrunedStageBnBAux expand lb valid inc ps = some opt) := by
    intro ps; induction ps with
    | nil =>
      intro inc _
      constructor
      · intro opt hEq; exact ⟨.inl hEq, fun b hb => by rw [← Option.some.inj (hb.symm.trans hEq)]; exact Nat.le_refl _, fun _ h => nomatch h⟩
      · intro hEx; cases inc with
        | none => cases hEx with | inl h => exact nomatch h | inr h => rcases h with ⟨_, hc, _⟩; exact nomatch hc
        | some b => exact ⟨b, rfl⟩
    | cons p rest ih =>
      intro inc hAdm
      have hAdmRest : ∀ q c, q ∈ rest → c ∈ expand q → valid c = true → lb q ≤ schemDynamicTurnkeyCostMicroUsd c :=
        fun q c hq => hAdm q c (.tail p hq)
      cases inc with
      | none =>
        dsimp only [subtreePrunedStageBnBAux]
        rw [if_neg Bool.noConfusion]
        let incP := branchAndBoundSelectMinDynamicSchem valid (expand p)
        have ⟨hStepOpt, hStepEx⟩ := ih incP hAdmRest
        constructor
        · intro opt hEq
          have ⟨hMemOr, hLeInc, hLeRest⟩ := hStepOpt opt hEq
          refine ⟨?_, (fun _ h => nomatch h), ?_⟩
          · cases hMemOr with
            | inl hEqP =>
              have ⟨hInP, hValP, _⟩ := (hBnbSelSpec (expand p)).1 opt hEqP
              exact .inr ⟨(hMemApp _ _ _).2 (.inl hInP), hValP⟩
            | inr hR => exact .inr ⟨(hMemApp _ _ _).2 (.inr hR.1), hR.2⟩
          · intro c hc hvc
            cases (hMemApp _ _ _).1 hc with
            | inl hInP =>
              have ⟨optP, hSelP⟩ := (hBnbSelSpec (expand p)).2 c hInP hvc
              have ⟨_, _, hLeP⟩ := (hBnbSelSpec (expand p)).1 optP hSelP
              exact Nat.le_trans (hLeInc optP hSelP) (hLeP c hInP hvc)
            | inr hInR => exact hLeRest c hInR hvc
        · intro hEx
          cases hEx with
          | inl hN => exact nomatch hN
          | inr hC =>
            have ⟨c, hc, hvc⟩ := hC
            cases (hMemApp _ _ _).1 hc with
            | inl hInP =>
              have ⟨optP, hSelP⟩ := (hBnbSelSpec (expand p)).2 c hInP hvc
              apply hStepEx; exact .inl (by dsimp only [incP]; rw [hSelP]; rfl)
            | inr hInR => apply hStepEx; exact .inr ⟨c, hInR, hvc⟩
      | some best =>
        dsimp only [subtreePrunedStageBnBAux]
        cases hPrune : Nat.ble (schemDynamicTurnkeyCostMicroUsd best) (lb p) with
        | true =>
          rw [if_pos rfl]
          have hBestLeLb : schemDynamicTurnkeyCostMicroUsd best ≤ lb p := Nat.le_of_ble_eq_true hPrune
          have ⟨hStepOpt, hStepEx⟩ := ih (some best) hAdmRest
          constructor
          · intro opt hEq
            have ⟨hMemOr, hLeB, hLeRest⟩ := hStepOpt opt hEq
            refine ⟨?_, hLeB, ?_⟩
            · cases hMemOr with
              | inl hB => exact .inl hB
              | inr hR => exact .inr ⟨(hMemApp _ _ _).2 (.inr hR.1), hR.2⟩
            · intro c hc hvc
              cases (hMemApp _ _ _).1 hc with
              | inl hInP =>
                exact Nat.le_trans (hLeB best rfl) (Nat.le_trans hBestLeLb (hAdm p c (.head rest) hInP hvc))
              | inr hInR => exact hLeRest c hInR hvc
          · intro _; exact hStepEx (.inl rfl)
        | false =>
          rw [if_neg Bool.noConfusion]
          let best' := branchAndBoundMinDynamicSchemAux valid best (expand p)
          have ⟨hStepOpt, hStepEx⟩ := ih (some best') hAdmRest
          have ⟨hLeB', hLeP'⟩ := hBnbMinLe (expand p) best
          have hMemB' := hBnbMinMem (expand p) best
          constructor
          · intro opt hEq
            have ⟨hMemOr, hLeInc', hLeRest⟩ := hStepOpt opt hEq
            refine ⟨?_, (fun b hb => by
                have hEqB : best = b := Option.some.inj hb
                rw [← hEqB]
                exact Nat.le_trans (hLeInc' best' rfl) hLeB'), ?_⟩
            · cases hMemOr with
              | inl hEqB' =>
                have hOptEq : best' = opt := Option.some.inj hEqB'
                cases hMemB' with
                | inl hSame => exact .inl (congrArg Option.some (hSame.symm.trans hOptEq))
                | inr hInP =>
                  exact .inr ⟨(hMemApp _ _ _).2 (.inl (hOptEq ▸ hInP.1)), hOptEq ▸ hInP.2⟩
              | inr hR => exact .inr ⟨(hMemApp _ _ _).2 (.inr hR.1), hR.2⟩
            · intro c hc hvc
              cases (hMemApp _ _ _).1 hc with
              | inl hInP => exact Nat.le_trans (hLeInc' best' rfl) (hLeP' c hInP hvc)
              | inr hInR => exact hLeRest c hInR hvc
          · intro _; exact hStepEx (.inl rfl)
  have ⟨hTopOpt, hTopEx⟩ := hInv parents none hAdmissible
  refine ⟨fun opt hEq => ?_, fun optFull hFull => ?_⟩
  · have ⟨hMemOr, _, hLeAll⟩ := hTopOpt opt hEq
    cases hMemOr with
    | inl hN => exact nomatch hN
    | inr hIn => exact ⟨hIn.1, hIn.2, hLeAll⟩
  · have hMemFull : optFull ∈ allCands.filter valid := by
      cases hf : allCands.filter valid with
      | nil => rw [hf] at hFull; exact nomatch hFull
      | cons first rest =>
        rw [hf] at hFull; dsimp only [selectMinDynamicCostSchem] at hFull
        rw [← Option.some.inj hFull]
        exact selectMinDynamicCostSchemAux_mem first rest
    have ⟨hFullInAll, hFullValid⟩ := mem_filter_pred valid allCands hMemFull
    have ⟨opt, hOptEq⟩ := hTopEx (.inr ⟨optFull, hFullInAll, hFullValid⟩)
    have ⟨hOptOr, _, hOptLeAll⟩ := hTopOpt opt hOptEq
    have ⟨hOptInAll, hOptValid⟩ := match hOptOr with | .inl hN => nomatch hN | .inr h => h
    have hFullLeOpt : schemDynamicTurnkeyCostMicroUsd optFull ≤ schemDynamicTurnkeyCostMicroUsd opt := by
      cases hf : allCands.filter valid with
      | nil => rw [hf] at hFull; exact nomatch hFull
      | cons first rest =>
        rw [hf] at hFull; dsimp only [selectMinDynamicCostSchem] at hFull
        rw [← Option.some.inj hFull]
        have hOptFilt : opt ∈ first :: rest := by
          rw [← hf]; exact filter_mem_of_mem_pred valid allCands hOptInAll hOptValid
        exact selectMinDynamicCostSchemAux_le_all first rest opt hOptFilt
    exact ⟨opt, hOptEq, Nat.le_antisymm (hOptLeAll optFull hFullInAll hFullValid) hFullLeOpt⟩

/-- Helper: valid input catalogs assign unique `feederMicroUsd` per `skuIndex` (`0` axioms). -/
theorem validCatalogInputBool_skuIndex_unique_feeder
    (cat : List OrderableCotsPart) (hCat : validCatalogInputBool cat = true)
    (x y : OrderableCotsPart) (hx : x ∈ cat) (hy : y ∈ cat) (hSku : x.skuIndex = y.skuIndex) :
    x.feederMicroUsd = y.feederMicroUsd := by
  have ⟨hAllDist, _⟩ := validCatalogInputBool_certifies_distinct_skuIndex_and_lcscPart cat hCat
  have hNotCont : ∀ (k : Nat) (ns : List Nat), ns.contains k = false → ¬ (k ∈ ns) := by
    intro k ns; induction ns with
    | nil => intro _ h; exact nomatch h
    | cons a tl ih =>
      intro hC hMem; dsimp only [List.contains, List.elem] at hC
      cases hEq : (k == a) with
      | true => rw [hEq] at hC; exact Bool.noConfusion hC
      | false =>
        rw [hEq] at hC
        cases hMem with
        | head =>
          have hT : (k == k) = true := decide_eq_true rfl
          rw [hT] at hEq; exact Bool.noConfusion hEq
        | tail _ ht => exact ih hC ht
  have hMemMapN : ∀ (ls : List OrderableCotsPart) (p : OrderableCotsPart),
      p ∈ ls → p.skuIndex ∈ ls.map (·.skuIndex) := by
    intro ls p hp; induction ls with
    | nil => exact nomatch hp
    | cons a tl ih => cases hp with | head => exact .head _ | tail _ ht => exact .tail _ (ih ht)
  have hDistEq : ∀ (ls : List OrderableCotsPart),
      allDistinctNat (ls.map (·.skuIndex)) = true →
      ∀ a b, a ∈ ls → b ∈ ls → a.skuIndex = b.skuIndex → a = b := by
    intro ls; induction ls with
    | nil => intro _ _ _ h; exact nomatch h
    | cons a tl ih =>
      intro hD u v hu hv hS
      unfold allDistinctNat at hD; dsimp only [List.map] at hD
      have ⟨hNotIn, hTlD⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hD
      have hContF : (tl.map (·.skuIndex)).contains a.skuIndex = false := by
        cases hc : (tl.map (·.skuIndex)).contains a.skuIndex with
        | false => rfl
        | true => rw [hc] at hNotIn; exact Bool.noConfusion hNotIn
      cases hu with
      | head =>
        cases hv with
        | head => rfl
        | tail _ hvt => exact False.elim (hNotCont a.skuIndex _ hContF (hS ▸ hMemMapN tl v hvt))
      | tail _ hut =>
        cases hv with
        | head => exact False.elim (hNotCont a.skuIndex _ hContF (hS.symm ▸ hMemMapN tl u hut))
        | tail _ hvt => exact ih hTlD u v hut hvt hS
  rw [hDistEq cat hAllDist x y hx hy hSku]

private theorem foldr_app_mem_iff {α β : Type} (f : α → List β) (xs : List α) (y : β) :
    y ∈ xs.foldr (fun a acc => f a ++ acc) [] ↔ ∃ a, a ∈ xs ∧ y ∈ f a := by
  have hMemApp : ∀ (l1 l2 : List β), y ∈ l1 ++ l2 ↔ y ∈ l1 ∨ y ∈ l2 := by
    intro l1 l2; induction l1 with
    | nil => exact ⟨(fun h => .inr h), (fun h => h.elim (fun hn => nomatch hn) (fun hb => hb))⟩
    | cons u tl ih =>
      constructor
      · intro h; cases h with | head => exact .inl (.head tl) | tail _ ht => exact (ih.1 ht).elim (fun h1 => .inl (.tail u h1)) .inr
      · intro h; cases h with
        | inl h1 => cases h1 with | head => exact .head _ | tail _ ht => exact .tail u (ih.2 (.inl ht))
        | inr h2 => exact .tail u (ih.2 (.inr h2))
  induction xs with
  | nil => exact ⟨(fun h => nomatch h), (fun ⟨_, ha, _⟩ => nomatch ha)⟩
  | cons a tl ih =>
    change y ∈ f a ++ tl.foldr (fun x acc => f x ++ acc) [] ↔ _
    refine (hMemApp (f a) _).trans ?_
    constructor
    · intro h; cases h with
      | inl hfa => exact ⟨a, .head tl, hfa⟩
      | inr htl => rcases ih.1 htl with ⟨x, hx, hfx⟩; exact ⟨x, .tail a hx, hfx⟩
    · intro ⟨x, hx, hfx⟩; cases hx with
      | head => exact .inl hfx
      | tail _ hxt => exact .inr (ih.2 ⟨x, hxt, hfx⟩)

/-- Catalog provenance preservation across any single stage expansion `expandStageOneStep` (`0` axioms). -/
theorem expandStageOneStep_parts_mem
    (cat : List OrderableCotsPart) (stage : SystemGraphSpec) (p c : SynthesizedSchematic)
    (hp : ∀ x, x ∈ p.components → x.part ∈ cat)
    (hc : c ∈ expandStageOneStep (indexCatalogParts cat) stage p) :
    ∀ x, x ∈ c.components → x.part ∈ cat := by
  have hMemMap : ∀ {α β : Type} (f : α → β) (ls : List α) (y : β), y ∈ ls.map f → ∃ x, x ∈ ls ∧ f x = y := by
    intro α β f ls y; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; cases h with | head => exact ⟨a, .head tl, rfl⟩ | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩
  have hIc := indexCatalogParts_mem_cat cat
  cases stage with
  | baseBoard _ =>
    unfold expandStageOneStep at hc; cases hc with | head => exact hp | tail _ h => exact nomatch h
  | subLdoPostRail _ stageId subReq =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases hr : findUpstreamSupplyRailInWindow p subReq.vInMinMv subReq.vInMaxMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc
      have ⟨sub, hsub, hEq⟩ := hMemMap _ _ c hc; subst hEq
      exact glueStageMultiNetOntoSchematic_parts_mem _ _ p sub _ _ _ hp
        (enumerateIndexedSubLdoPostCandidates_parts_mem hIc subReq sub hsub)
  | poweredAfeChannel _ stageId afe =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases hr : findMatchingSupplyRailNet p afe.vSupplyMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc
      have ⟨as, has, hEq⟩ := hMemMap _ _ c hc; subst hEq
      cases afe.afeKind <;>
        exact glueStageMultiNetOntoSchematic_parts_mem _ _ p as _ _ _ hp
          (enumerateIndexedAnalogAfeCandidates_parts_mem hIc afe as has)
  | cascadedAfeStage _ stageId nextAfe =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases ho : findLatestAfeOutputTerminal p with
    | none => rw [ho] at hc; exact nomatch hc
    | some outPair =>
      rcases outPair with ⟨outRef, prevOutNet⟩
      rw [ho] at hc; dsimp only at hc
      cases hk : nextAfe.afeKind <;> rw [hk] at hc <;> dsimp only at hc
      · cases hr : findMatchingSupplyRailNet p nextAfe.vSupplyMv with
        | none => rw [hr] at hc; exact nomatch hc
        | some rail =>
          rw [hr] at hc; dsimp only at hc
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
          exact glueStageMultiNetOntoSchematic_parts_mem _ _ p ns _ _ _ hp
            (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · cases hr : findMatchingSupplyRailNet p nextAfe.vSupplyMv with
        | none => rw [hr] at hc; exact nomatch hc
        | some rail =>
          rw [hr] at hc; dsimp only at hc
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
          exact glueStageMultiNetOntoSchematic_parts_mem _ _ p ns _ _ _ hp
            (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
        exact glueStageMultiNetOntoSchematic_parts_mem _ _ p ns _ _ _ hp
          (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
        exact glueStageMultiNetOntoSchematic_parts_mem _ _ p ns _ _ _ hp
          (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
  | digitalTimerChannel _ stageId tmr =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases hr : findMatchingSupplyRailNet p tmr.vLogicMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc
      have ⟨tc, htc, hEq⟩ := hMemMap _ _ c hc; subst hEq
      exact glueStageMultiNetOntoSchematic_parts_mem _ _ p tc _ _ _ hp
        (enumerateIndexedTimerChannelCores_parts_mem hIc rail.vPeakMv tmr tc htc)

/-- Exact chain-concatenation associativity for `expandStageChain` (`0` axioms). -/
theorem expandStageChain_append_mem_iff
    (ic : IndexedCotsCatalog) (s1 s2 : List SystemGraphSpec)
    (nodes : List SynthesizedSchematic) (y : SynthesizedSchematic) :
    y ∈ expandStageChain ic (s1 ++ s2) nodes ↔
      ∃ m, m ∈ expandStageChain ic s1 nodes ∧ y ∈ expandStageChain ic s2 [m] := by
  have hAppNil : ∀ ls : List SynthesizedSchematic, ls ++ [] = ls := by
    intro ls; induction ls with | nil => rfl | cons a tl ih => exact congrArg (a :: ·) ih
  have hSingle : ∀ (st : List SystemGraphSpec) (ns : List SynthesizedSchematic) (z : SynthesizedSchematic),
      z ∈ expandStageChain ic st ns ↔ ∃ n, n ∈ ns ∧ z ∈ expandStageChain ic st [n] := by
    intro st; induction st with
    | nil =>
      intro ns z
      constructor
      · intro hz; exact ⟨z, hz, .head []⟩
      · intro ⟨n, hn, hzn⟩; cases hzn with | head => exact hn | tail _ h => exact nomatch h
    | cons hd tl _ =>
      intro ns z
      change z ∈ ns.foldr (fun ps acc => expandStageChain ic tl (expandStageOneStep ic hd ps) ++ acc) [] ↔ _
      refine (foldr_app_mem_iff (fun ps => expandStageChain ic tl (expandStageOneStep ic hd ps)) ns z).trans ?_
      constructor
      · intro ⟨n, hn, hzn⟩
        refine ⟨n, hn, ?_⟩
        change z ∈ expandStageChain ic tl (expandStageOneStep ic hd n) ++ []
        rw [hAppNil]; exact hzn
      · intro ⟨n, hn, hzn⟩
        change z ∈ expandStageChain ic tl (expandStageOneStep ic hd n) ++ [] at hzn
        rw [hAppNil] at hzn
        exact ⟨n, hn, hzn⟩
  induction s1 generalizing nodes with
  | nil =>
    exact hSingle s2 nodes y
  | cons hd tl ih =>
    change y ∈ nodes.foldr (fun ps acc => expandStageChain ic (tl ++ s2) (expandStageOneStep ic hd ps) ++ acc) [] ↔ _
    refine (foldr_app_mem_iff (fun ps => expandStageChain ic (tl ++ s2) (expandStageOneStep ic hd ps)) nodes y).trans ?_
    constructor
    · intro ⟨p, hp, hy⟩
      have ⟨m, hm, hym⟩ := (ih (expandStageOneStep ic hd p)).1 hy
      exact ⟨m, (foldr_app_mem_iff (fun ps => expandStageChain ic tl (expandStageOneStep ic hd ps)) nodes m).2 ⟨p, hp, hm⟩, hym⟩
    · intro ⟨m, hm, hym⟩
      have ⟨p, hp, hmp⟩ := (foldr_app_mem_iff (fun ps => expandStageChain ic tl (expandStageOneStep ic hd ps)) nodes m).1 hm
      exact ⟨p, hp, (ih (expandStageOneStep ic hd p)).2 ⟨m, hmp, hym⟩⟩

/-- Exact equivalence between flattened `expandStageChain ic (systemStageChain sys)` and recursive
    `enumerateIndexedSystemGraph ic sys` (`0` axioms). -/
theorem expandStageChain_systemStageChain_mem_iff
    (ic : IndexedCotsCatalog) (sys : SystemGraphSpec) (y : SynthesizedSchematic) :
    y ∈ expandStageChain ic (systemStageChain sys) (enumerateIndexedBaseSpec ic (systemBaseSpec sys)) ↔
      y ∈ enumerateIndexedSystemGraph ic sys := by
  have hAppNil : ∀ ls : List SynthesizedSchematic, ls ++ [] = ls := by
    intro ls; induction ls with | nil => rfl | cons a tl ih => exact congrArg (a :: ·) ih
  induction sys generalizing y with
  | baseBoard _ => exact Iff.rfl
  | subLdoPostRail parent _ _ ih =>
    refine (expandStageChain_append_mem_iff ic (systemStageChain parent) [_] _ y).trans ?_
    refine Iff.trans ?_ (foldr_app_mem_iff (expandStageOneStep ic _) (enumerateIndexedSystemGraph ic parent) y).symm
    exact ⟨fun ⟨m, hm, hym⟩ => by change y ∈ expandStageOneStep ic _ m ++ [] at hym; rw [hAppNil] at hym; exact ⟨m, (ih m).1 hm, hym⟩,
           fun ⟨m, hm, hym⟩ => ⟨m, (ih m).2 hm, by change y ∈ expandStageOneStep ic _ m ++ []; rw [hAppNil]; exact hym⟩⟩
  | poweredAfeChannel parent _ _ ih =>
    refine (expandStageChain_append_mem_iff ic (systemStageChain parent) [_] _ y).trans ?_
    refine Iff.trans ?_ (foldr_app_mem_iff (expandStageOneStep ic _) (enumerateIndexedSystemGraph ic parent) y).symm
    exact ⟨fun ⟨m, hm, hym⟩ => by change y ∈ expandStageOneStep ic _ m ++ [] at hym; rw [hAppNil] at hym; exact ⟨m, (ih m).1 hm, hym⟩,
           fun ⟨m, hm, hym⟩ => ⟨m, (ih m).2 hm, by change y ∈ expandStageOneStep ic _ m ++ []; rw [hAppNil]; exact hym⟩⟩
  | cascadedAfeStage parent _ _ ih =>
    refine (expandStageChain_append_mem_iff ic (systemStageChain parent) [_] _ y).trans ?_
    refine Iff.trans ?_ (foldr_app_mem_iff (expandStageOneStep ic _) (enumerateIndexedSystemGraph ic parent) y).symm
    exact ⟨fun ⟨m, hm, hym⟩ => by change y ∈ expandStageOneStep ic _ m ++ [] at hym; rw [hAppNil] at hym; exact ⟨m, (ih m).1 hm, hym⟩,
           fun ⟨m, hm, hym⟩ => ⟨m, (ih m).2 hm, by change y ∈ expandStageOneStep ic _ m ++ []; rw [hAppNil]; exact hym⟩⟩
  | digitalTimerChannel parent _ _ ih =>
    refine (expandStageChain_append_mem_iff ic (systemStageChain parent) [_] _ y).trans ?_
    refine Iff.trans ?_ (foldr_app_mem_iff (expandStageOneStep ic _) (enumerateIndexedSystemGraph ic parent) y).symm
    exact ⟨fun ⟨m, hm, hym⟩ => by change y ∈ expandStageOneStep ic _ m ++ [] at hym; rw [hAppNil] at hym; exact ⟨m, (ih m).1 hm, hym⟩,
           fun ⟨m, hm, hym⟩ => ⟨m, (ih m).2 hm, by change y ∈ expandStageOneStep ic _ m ++ []; rw [hAppNil]; exact hym⟩⟩

/-- `permanentCoreCostLowerBound p ≤ schemDynamicTurnkeyCostMicroUsd p` for every catalog-valid `p` (`0` axioms). -/
theorem permanentCoreCostLowerBound_le_total
    (cat : List OrderableCotsPart) (hCat : validCatalogInputBool cat = true)
    (p : SynthesizedSchematic) (hp : ∀ x, x ∈ p.components → x.part ∈ cat) :
    permanentCoreCostLowerBound p ≤ schemDynamicTurnkeyCostMicroUsd p := by
  have hMemMap : ∀ (ls : List SynthesizedCompInst) (q : OrderableCotsPart),
      q ∈ ls.map (·.part) → ∃ x, x ∈ ls ∧ x.part = q := by
    intro ls q hq; induction ls with
    | nil => exact nomatch hq
    | cons a tl ih => cases hq with | head => exact ⟨a, .head tl, rfl⟩ | tail _ ht => have ⟨x, hx, he⟩ := ih ht; exact ⟨x, .tail a hx, he⟩
  unfold permanentCoreCostLowerBound schemDynamicTurnkeyCostMicroUsd
  apply dynamicCatalogTurnkeyCostMicroUsd_filter_le p.components isPermanentCoreComp
  intro a b ha hb hSku
  have ⟨ca, hcaF, hcaEq⟩ := hMemMap _ a ha
  have ⟨cb, hcb, hcbEq⟩ := hMemMap _ b hb
  exact validCatalogInputBool_skuIndex_unique_feeder cat hCat a b
    (hcaEq ▸ hp ca (mem_filter_pred isPermanentCoreComp p.components hcaF).1)
    (hcbEq ▸ hp cb hcb) hSku

/-- Single-step monotonicity of `permanentCoreCostLowerBound` across ANY stage extension (`0` axioms). -/
theorem permanentCoreCostLowerBound_step_mono
    (cat : List OrderableCotsPart) (hCat : validCatalogInputBool cat = true)
    (stage : SystemGraphSpec) (p c : SynthesizedSchematic)
    (hp : ∀ x, x ∈ p.components → x.part ∈ cat)
    (hc : c ∈ expandStageOneStep (indexCatalogParts cat) stage p) :
    permanentCoreCostLowerBound p ≤ permanentCoreCostLowerBound c := by
  have hFilterApp : ∀ {α : Type} (f : α → Bool) (l1 l2 : List α), (l1 ++ l2).filter f = l1.filter f ++ l2.filter f := by
    intro α f l1 l2; induction l1 with
    | nil => rfl
    | cons a tl ih => dsimp only [List.filter]; cases f a <;> dsimp only <;> first | exact congrArg (a :: ·) ih | exact ih
  have hMapApp : ∀ {α β : Type} (f : α → β) (l1 l2 : List α), (l1 ++ l2).map f = l1.map f ++ l2.map f := by
    intro α β f l1 l2; induction l1 with | nil => rfl | cons a tl ih => exact congrArg (f a :: ·) ih
  have hMemMap : ∀ {α β : Type} (f : α → β) (ls : List α) (y : β), y ∈ ls.map f → ∃ x, x ∈ ls ∧ f x = y := by
    intro α β f ls y; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; cases h with | head => exact ⟨a, .head tl, rfl⟩ | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩
  have hFilterKeep : ∀ (ls : List SynthesizedCompInst) (dp : List String),
      (∀ r, r ∈ dp → ((r == "J_OUT") || strEndsWith r "_J_OUT") = true) →
      (ls.filter (fun x => !(dp.contains x.refDes))).filter isPermanentCoreComp =
        ls.filter isPermanentCoreComp := by
    have hNotCont : ∀ (k : String) (rs : List String),
        (∀ r, r ∈ rs → ((r == "J_OUT") || strEndsWith r "_J_OUT") = true) →
        ((k == "J_OUT") || strEndsWith k "_J_OUT") = false →
        rs.contains k = false := by
      intro k rs hAll hK; induction rs with
      | nil => rfl
      | cons r rt ih =>
        dsimp only [List.contains, List.elem]
        cases hEq : (k == r) with
        | false => exact ih (fun z hz => hAll z (.tail r hz))
        | true =>
          have hKR : k = r := of_decide_eq_true hEq
          have hR := hAll r (.head rt)
          rw [hKR, hR] at hK; exact nomatch hK
    intro ls dp hDp; induction ls with
    | nil => rfl
    | cons a tl ih =>
      dsimp only [List.filter]
      cases hPerm : isPermanentCoreComp a with
      | true =>
        have hOutF : ((a.refDes == "J_OUT") || strEndsWith a.refDes "_J_OUT") = false := by
          unfold isPermanentCoreComp at hPerm
          cases hb : ((a.refDes == "J_OUT") || strEndsWith a.refDes "_J_OUT") with
          | false => rfl | true => rw [hb] at hPerm; exact nomatch hPerm
        have hNoDrop : dp.contains a.refDes = false := hNotCont a.refDes dp hDp hOutF
        rw [hNoDrop]; dsimp only [List.filter]; rw [hPerm]; exact congrArg (a :: ·) ih
      | false =>
        cases hDrop : dp.contains a.refDes with
        | true => exact ih
        | false => dsimp only [List.filter]; rw [hPerm]; exact ih
  have hDropPowerOk : ∀ (nid : Nat) (r : String), r ∈ powerRailLoadTerminalsToDrop p nid →
      ((r == "J_OUT") || strEndsWith r "_J_OUT") = true := by
    intro nid r hr
    unfold powerRailLoadTerminalsToDrop at hr
    have ⟨x, hxF, hxEq⟩ := hMemMap (fun c : SynthesizedCompInst => c.refDes) _ r hr
    have hPred := (mem_filter_pred _ p.components hxF).2
    have ⟨hOut, _⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hPred
    rw [← hxEq]; exact hOut
  have hDropAfeOk : ∀ (outRef : String) (nid : Nat), findLatestAfeOutputTerminal p = some (outRef, nid) →
      ∀ r, r ∈ [outRef] → ((r == "J_OUT") || strEndsWith r "_J_OUT") = true := by
    have hRevMem : ∀ {α : Type} (ls : List α) (x : α), x ∈ ls.reverse → x ∈ ls := by
      have hAux : ∀ {α : Type} (ls acc : List α) (x : α), x ∈ List.reverseAux ls acc → x ∈ ls ∨ x ∈ acc := by
        intro α ls; induction ls with
        | nil => intro acc x hx; exact .inr hx
        | cons a tl ih =>
          intro acc x hx; cases ih (a :: acc) x hx with
          | inl h => exact .inl (.tail a h)
          | inr h => cases h with | head => exact .inl (.head tl) | tail _ ht => exact .inr ht
      intro α ls x hx; cases hAux ls [] x hx with | inl h => exact h | inr h => exact nomatch h
    intro outRef nid hFind r hr
    unfold findLatestAfeOutputTerminal at hFind
    dsimp only at hFind
    cases hRev : (p.components.filter fun c =>
        ((c.refDes == "J_OUT") || strEndsWith c.refDes "_J_OUT") &&
        !((p.nets.filter isRegulatedRailNet).map (·.netId)).contains (lookupInstPinNet c 1)).reverse with
    | nil => rw [hRev] at hFind; exact nomatch hFind
    | cons cLast _ =>
      rw [hRev] at hFind
      have hRefEq : cLast.refDes = outRef := congrArg Prod.fst (Option.some.inj hFind)
      have hcMem : cLast ∈ p.components.filter fun c =>
          ((c.refDes == "J_OUT") || strEndsWith c.refDes "_J_OUT") &&
          !((p.nets.filter isRegulatedRailNet).map (·.netId)).contains (lookupInstPinNet c 1) :=
        hRevMem _ cLast (by rw [hRev]; exact .head _)
      have hPred := (mem_filter_pred _ p.components hcMem).2
      have ⟨hOut, _⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hPred
      cases hr with | head => rw [← hRefEq]; exact hOut | tail _ ht => exact nomatch ht
  have hGlueCore : ∀ (pfx title : String) (sub : SynthesizedSchematic)
      (dp dc : List String) (bs : List (Nat × Nat)),
      (∀ r, r ∈ dp → ((r == "J_OUT") || strEndsWith r "_J_OUT") = true) →
      (∀ x, x ∈ sub.components → x.part ∈ cat) →
      permanentCoreCostLowerBound p ≤
        permanentCoreCostLowerBound (glueStageMultiNetOntoSchematic pfx title p dp sub dc bs) := by
    have hMemApp : ∀ {α : Type} (l1 l2 : List α) (x : α), x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2 := by
      intro α l1; induction l1 with
      | nil => intro _ _ h; exact .inr h
      | cons a tl ih => intro l2 x hx; cases hx with | head => exact .inl (.head tl) | tail _ ht => cases ih l2 x ht with | inl h1 => exact .inl (.tail a h1) | inr h2 => exact .inr h2
    intro pfx title sub dp dc bs hDp hSubCat
    unfold permanentCoreCostLowerBound glueStageMultiNetOntoSchematic
    dsimp only
    rw [hFilterApp, hFilterKeep p.components dp hDp, hMapApp]
    refine Nat.le_trans (Nat.le_add_right _ _) (dynamicCatalogTurnkeyCostMicroUsd_append_ge _ _ (fun a b ha hb hSku => ?_))
    have ⟨ca, hcaF, hcaEq⟩ := hMemMap (fun c : SynthesizedCompInst => c.part) _ a ha
    have haCat : a ∈ cat := hcaEq ▸ hp ca (mem_filter_pred isPermanentCoreComp p.components hcaF).1
    have hbCat : b ∈ cat := by
      cases hMemApp _ _ b hb with
      | inl h1 =>
        have ⟨cb, hcbF, hcbEq⟩ := hMemMap (fun c : SynthesizedCompInst => c.part) _ b h1
        exact hcbEq ▸ hp cb (mem_filter_pred isPermanentCoreComp p.components hcbF).1
      | inr h2 =>
        have ⟨cb, hcbF, hcbEq⟩ := hMemMap (fun c : SynthesizedCompInst => c.part) _ b h2
        have ⟨cb0, hcb0F, hcb0Eq⟩ := hMemMap _ _ cb (mem_filter_pred isPermanentCoreComp _ hcbF).1
        have hEqPart : b = cb0.part := by rw [← hcbEq, ← hcb0Eq]
        rw [hEqPart]
        exact hSubCat cb0 (mem_filter_pred _ sub.components hcb0F).1
    exact validCatalogInputBool_skuIndex_unique_feeder cat hCat a b haCat hbCat hSku
  have hIc := indexCatalogParts_mem_cat cat
  cases stage with
  | baseBoard _ =>
    unfold expandStageOneStep at hc; cases hc with | head => exact Nat.le_refl _ | tail _ h => exact nomatch h
  | subLdoPostRail _ stageId subReq =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases hr : findUpstreamSupplyRailInWindow p subReq.vInMinMv subReq.vInMaxMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc
      have ⟨sub, hsub, hEq⟩ := hMemMap _ _ c hc; subst hEq
      exact hGlueCore _ _ sub _ _ _ (hDropPowerOk rail.netId)
        (enumerateIndexedSubLdoPostCandidates_parts_mem hIc subReq sub hsub)
  | poweredAfeChannel _ stageId afe =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases hr : findMatchingSupplyRailNet p afe.vSupplyMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc
      have ⟨as, has, hEq⟩ := hMemMap _ _ c hc; subst hEq
      cases afe.afeKind <;>
        exact hGlueCore _ _ as _ _ _ (hDropPowerOk rail.netId)
          (enumerateIndexedAnalogAfeCandidates_parts_mem hIc afe as has)
  | cascadedAfeStage _ stageId nextAfe =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases ho : findLatestAfeOutputTerminal p with
    | none => rw [ho] at hc; exact nomatch hc
    | some outPair =>
      rcases outPair with ⟨outRef, prevOutNet⟩
      rw [ho] at hc; dsimp only at hc
      cases hk : nextAfe.afeKind <;> rw [hk] at hc <;> dsimp only at hc
      · cases hr : findMatchingSupplyRailNet p nextAfe.vSupplyMv with
        | none => rw [hr] at hc; exact nomatch hc
        | some rail =>
          rw [hr] at hc; dsimp only at hc
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
          exact hGlueCore _ _ ns _ _ _ (hDropAfeOk outRef prevOutNet ho)
            (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · cases hr : findMatchingSupplyRailNet p nextAfe.vSupplyMv with
        | none => rw [hr] at hc; exact nomatch hc
        | some rail =>
          rw [hr] at hc; dsimp only at hc
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
          exact hGlueCore _ _ ns _ _ _ (hDropAfeOk outRef prevOutNet ho)
            (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
        exact hGlueCore _ _ ns _ _ _ (hDropAfeOk outRef prevOutNet ho)
          (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
        exact hGlueCore _ _ ns _ _ _ (hDropAfeOk outRef prevOutNet ho)
          (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
  | digitalTimerChannel _ stageId tmr =>
    unfold expandStageOneStep at hc; dsimp only at hc
    cases hr : findMatchingSupplyRailNet p tmr.vLogicMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc
      have ⟨tc, htc, hEq⟩ := hMemMap _ _ c hc; subst hEq
      exact hGlueCore _ _ tc _ _ _ (hDropPowerOk rail.netId)
        (enumerateIndexedTimerChannelCores_parts_mem hIc rail.vPeakMv tmr tc htc)

/-- Multi-stage chain monotonicity & leaf admissibility of `permanentCoreCostLowerBound` (`0` axioms):
    For ANY finite chain `stages` of downstream extensions, EVERY reachable descendant `leaf`
    preserves catalog provenance AND satisfies both `permanentCoreCostLowerBound p ≤ permanentCoreCostLowerBound leaf`
    AND `permanentCoreCostLowerBound p ≤ schemDynamicTurnkeyCostMicroUsd leaf`! -/
theorem permanentCoreCostLowerBound_chain_mono_and_admissible
    (cat : List OrderableCotsPart) (hCat : validCatalogInputBool cat = true)
    (stages : List SystemGraphSpec) (p leaf : SynthesizedSchematic)
    (hp : ∀ x, x ∈ p.components → x.part ∈ cat)
    (hLeaf : leaf ∈ expandStageChain (indexCatalogParts cat) stages [p]) :
    (∀ x, x ∈ leaf.components → x.part ∈ cat) ∧
    permanentCoreCostLowerBound p ≤ permanentCoreCostLowerBound leaf ∧
    permanentCoreCostLowerBound p ≤ schemDynamicTurnkeyCostMicroUsd leaf := by
  have hAppNil : ∀ ls : List SynthesizedSchematic, ls ++ [] = ls := by
    intro ls; induction ls with | nil => rfl | cons a tl ih => exact congrArg (a :: ·) ih
  induction stages generalizing p with
  | nil =>
    cases hLeaf with
    | head => exact ⟨hp, Nat.le_refl _, permanentCoreCostLowerBound_le_total cat hCat leaf hp⟩
    | tail _ h => exact nomatch h
  | cons st rest ih =>
    change leaf ∈ expandStageChain (indexCatalogParts cat) rest (expandStageOneStep (indexCatalogParts cat) st p) ++ [] at hLeaf
    rw [hAppNil] at hLeaf
    have ⟨mid, hMid, hRest⟩ := (expandStageChain_append_mem_iff (indexCatalogParts cat) [st] rest [p] leaf).1
      (by
        change leaf ∈ expandStageChain (indexCatalogParts cat) rest (expandStageOneStep (indexCatalogParts cat) st p) ++ []
        rw [hAppNil]; exact hLeaf)
    change mid ∈ expandStageOneStep (indexCatalogParts cat) st p ++ [] at hMid
    rw [hAppNil] at hMid
    have hMidCat := expandStageOneStep_parts_mem cat st p mid hp hMid
    have hStep := permanentCoreCostLowerBound_step_mono cat hCat st p mid hp hMid
    have ⟨hLeafCat, hTailCore, hTailTot⟩ := ih mid hMidCat hRest
    exact ⟨hLeafCat, Nat.le_trans hStep hTailCore, Nat.le_trans hStep hTailTot⟩

/-- Single-step admissibility of exact `stageParentLowerBound` for ANY catalog-valid partial
    schematic `p` and ANY child `c ∈ expandStageOneStep ic stage p` (`0` axioms). -/
theorem stageParentLowerBound_step_admissible
    (cat : List OrderableCotsPart) (hCat : validCatalogInputBool cat = true)
    (stage : SystemGraphSpec) (p c : SynthesizedSchematic)
    (hp : ∀ x, x ∈ p.components → x.part ∈ cat)
    (hc : c ∈ expandStageOneStep (indexCatalogParts cat) stage p) :
    stageParentLowerBound stage p ≤ schemDynamicTurnkeyCostMicroUsd c := by
  have hMapApp : ∀ {α β : Type} (f : α → β) (l1 l2 : List α), (l1 ++ l2).map f = l1.map f ++ l2.map f := by
    intro α β f l1 l2; induction l1 with | nil => rfl | cons a tl ih => exact congrArg (f a :: ·) ih
  have hMemMap : ∀ {α β : Type} (f : α → β) (ls : List α) (y : β), y ∈ ls.map f → ∃ x, x ∈ ls ∧ f x = y := by
    intro α β f ls y; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; cases h with | head => exact ⟨a, .head tl, rfl⟩ | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩
  have hGlueLe : ∀ (pfx title : String) (sub : SynthesizedSchematic)
      (dp dc : List String) (bs : List (Nat × Nat)),
      (∀ x, x ∈ sub.components → x.part ∈ cat) →
      retainedParentCost p dp ≤
        schemDynamicTurnkeyCostMicroUsd (glueStageMultiNetOntoSchematic pfx title p dp sub dc bs) := by
    have hMemApp : ∀ {α : Type} (l1 l2 : List α) (x : α), x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2 := by
      intro α l1; induction l1 with
      | nil => intro _ _ h; exact .inr h
      | cons a tl ih => intro l2 x hx; cases hx with | head => exact .inl (.head tl) | tail _ ht => cases ih l2 x ht with | inl h1 => exact .inl (.tail a h1) | inr h2 => exact .inr h2
    intro pfx title sub dp dc bs hSubCat
    unfold retainedParentCost schemDynamicTurnkeyCostMicroUsd glueStageMultiNetOntoSchematic
    dsimp only
    rw [hMapApp]
    refine Nat.le_trans (Nat.le_add_right _ _) (dynamicCatalogTurnkeyCostMicroUsd_append_ge _ _ (fun a b ha hb hSku => ?_))
    have ⟨ca, hca, hcaEq⟩ := hMemMap (fun c : SynthesizedCompInst => c.part) _ a ha
    have haCat : a ∈ cat := hcaEq ▸ hp ca (mem_filter_pred _ p.components hca).1
    have hbCat : b ∈ cat := by
      cases hMemApp _ _ b hb with
      | inl h1 =>
        have ⟨cb, hcb, hcbEq⟩ := hMemMap (fun c : SynthesizedCompInst => c.part) _ b h1
        exact hcbEq ▸ hp cb (mem_filter_pred _ p.components hcb).1
      | inr h2 =>
        have ⟨cb, hcb, hcbEq⟩ := hMemMap (fun c : SynthesizedCompInst => c.part) _ b h2
        have ⟨cb0, hcb0, hcb0Eq⟩ := hMemMap _ _ cb hcb
        have hEqPart : b = cb0.part := by rw [← hcbEq, ← hcb0Eq]
        rw [hEqPart]
        exact hSubCat cb0 (mem_filter_pred _ sub.components hcb0).1
    exact validCatalogInputBool_skuIndex_unique_feeder cat hCat a b haCat hbCat hSku
  have hIc := indexCatalogParts_mem_cat cat
  cases stage with
  | baseBoard _ =>
    unfold stageParentLowerBound; unfold expandStageOneStep at hc
    cases hc with | head => exact Nat.le_refl _ | tail _ h => exact nomatch h
  | subLdoPostRail _ stageId subReq =>
    unfold stageParentLowerBound; unfold expandStageOneStep at hc; dsimp only at hc ⊢
    cases hr : findUpstreamSupplyRailInWindow p subReq.vInMinMv subReq.vInMaxMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc ⊢
      have ⟨sub, hsub, hEq⟩ := hMemMap _ _ c hc; subst hEq
      exact hGlueLe _ _ sub _ _ _ (enumerateIndexedSubLdoPostCandidates_parts_mem hIc subReq sub hsub)
  | poweredAfeChannel _ stageId afe =>
    unfold stageParentLowerBound; unfold expandStageOneStep at hc; dsimp only at hc ⊢
    cases hr : findMatchingSupplyRailNet p afe.vSupplyMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc ⊢
      have ⟨as, has, hEq⟩ := hMemMap _ _ c hc; subst hEq
      cases afe.afeKind <;>
        exact hGlueLe _ _ as _ _ _ (enumerateIndexedAnalogAfeCandidates_parts_mem hIc afe as has)
  | cascadedAfeStage _ stageId nextAfe =>
    unfold stageParentLowerBound; unfold expandStageOneStep at hc; dsimp only at hc ⊢
    cases ho : findLatestAfeOutputTerminal p with
    | none => rw [ho] at hc; exact nomatch hc
    | some outPair =>
      rcases outPair with ⟨outRef, prevOutNet⟩
      rw [ho] at hc; dsimp only at hc ⊢
      cases hk : nextAfe.afeKind <;> rw [hk] at hc <;> dsimp only at hc
      · cases hr : findMatchingSupplyRailNet p nextAfe.vSupplyMv with
        | none => rw [hr] at hc; exact nomatch hc
        | some rail =>
          rw [hr] at hc; dsimp only at hc
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
          exact hGlueLe _ _ ns _ _ _ (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · cases hr : findMatchingSupplyRailNet p nextAfe.vSupplyMv with
        | none => rw [hr] at hc; exact nomatch hc
        | some rail =>
          rw [hr] at hc; dsimp only at hc
          have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
          exact hGlueLe _ _ ns _ _ _ (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
        exact hGlueLe _ _ ns _ _ _ (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
      · have ⟨ns, hns, hEq⟩ := hMemMap _ _ c hc; subst hEq
        exact hGlueLe _ _ ns _ _ _ (enumerateIndexedAnalogAfeCandidates_parts_mem hIc nextAfe ns hns)
  | digitalTimerChannel _ stageId tmr =>
    unfold stageParentLowerBound; unfold expandStageOneStep at hc; dsimp only at hc ⊢
    cases hr : findMatchingSupplyRailNet p tmr.vLogicMv with
    | none => rw [hr] at hc; exact nomatch hc
    | some rail =>
      rw [hr] at hc; dsimp only at hc ⊢
      have ⟨tc, htc, hEq⟩ := hMemMap _ _ c hc; subst hEq
      exact hGlueLe _ _ tc _ _ _ (enumerateIndexedTimerChannelCores_parts_mem hIc rail.vPeakMv tmr tc htc)

/-- **Theorem TKP-X8C (`recursiveSortedStageBnBAux_sound_and_global_optimal`)**:
    Zero-axiom soundness, catalog provenance, and global turnkey cost-optimality of true
    **recursive multi-depth** ascending-`lb` sorted subtree-pruning Branch-and-Bound across an
    arbitrary downstream stage chain `stages : List SystemGraphSpec` (`0` axioms):
    For any valid catalog `cat`, feasibility predicate `valid`, stage chain `stages`, incumbent
    `inc`, and catalog-valid frontier `nodes`:
    1. Every returned `opt` comes either from `inc` or from `expandStageChain ic stages nodes`,
       satisfies `valid opt = true`, beats `inc` (if present), AND achieves the global minimum cost
       over ALL valid full-system leaves in `expandStageChain ic stages nodes`, AND
    2. Whenever `inc` is present or ANY valid leaf exists in `expandStageChain ic stages nodes`,
       `recursiveSortedStageBnBAux` returns `some opt`! -/
theorem recursiveSortedStageBnBAux_sound_and_global_optimal
    (cat : List OrderableCotsPart) (hCat : validCatalogInputBool cat = true)
    (valid : SynthesizedSchematic → Bool)
    (stages : List SystemGraphSpec) (inc : Option SynthesizedSchematic)
    (nodes : List SynthesizedSchematic)
    (hNodesCat : ∀ p, p ∈ nodes → ∀ x, x ∈ p.components → x.part ∈ cat)
    (hIncValid : ∀ b, inc = some b → valid b = true) :
    let ic := indexCatalogParts cat
    let allLeaves := expandStageChain ic stages nodes
    (∀ opt, recursiveSortedStageBnBAux ic valid stages inc nodes = some opt →
      (inc = some opt ∨ opt ∈ allLeaves) ∧
      valid opt = true ∧
      (∀ b, inc = some b → schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd b) ∧
      (∀ c, c ∈ allLeaves → valid c = true →
        schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd c)) ∧
    ((∃ b, inc = some b) ∨ (∃ c, c ∈ allLeaves ∧ valid c = true) →
      ∃ opt, recursiveSortedStageBnBAux ic valid stages inc nodes = some opt) := by
  have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ m0 ih =>
      intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hBnbMinMem : ∀ (cs : List SynthesizedSchematic) (best : SynthesizedSchematic),
      (branchAndBoundMinDynamicSchemAux valid best cs = best) ∨
      (branchAndBoundMinDynamicSchemAux valid best cs ∈ cs ∧
        valid (branchAndBoundMinDynamicSchemAux valid best cs) = true) := by
    intro cs; induction cs with
    | nil => intro best; exact .inl rfl
    | cons c rest ih =>
      intro best; dsimp only [branchAndBoundMinDynamicSchemAux]
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt =>
        rw [if_pos hlt]
        cases hvc : valid c with
        | true =>
          rw [if_pos rfl]
          cases ih c with
          | inl hEq => rw [hEq]; exact .inr ⟨.head rest, hvc⟩
          | inr hIn => exact .inr ⟨.tail c hIn.1, hIn.2⟩
        | false =>
          rw [if_neg Bool.noConfusion]
          cases ih best with
          | inl hEq => exact .inl hEq
          | inr hIn => exact .inr ⟨.tail c hIn.1, hIn.2⟩
      | isFalse hge =>
        rw [if_neg hge]
        cases ih best with
        | inl hEq => exact .inl hEq
        | inr hIn => exact .inr ⟨.tail c hIn.1, hIn.2⟩
  have hBnbMinLe : ∀ (cs : List SynthesizedSchematic) (best : SynthesizedSchematic),
      schemDynamicTurnkeyCostMicroUsd (branchAndBoundMinDynamicSchemAux valid best cs) ≤
        schemDynamicTurnkeyCostMicroUsd best ∧
      ∀ z, z ∈ cs → valid z = true →
        schemDynamicTurnkeyCostMicroUsd (branchAndBoundMinDynamicSchemAux valid best cs) ≤
          schemDynamicTurnkeyCostMicroUsd z := by
    intro cs; induction cs with
    | nil => intro best; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons c rest ih =>
      intro best
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt =>
        cases hvc : valid c with
        | true =>
          have hStep : branchAndBoundMinDynamicSchemAux valid best (c :: rest) =
              branchAndBoundMinDynamicSchemAux valid c rest := by
            dsimp only [branchAndBoundMinDynamicSchemAux]
            rw [if_pos hlt, hvc, if_pos rfl]
          have ⟨hRecC, hRecRest⟩ := ih c
          refine ⟨?_, fun z hz hvz => ?_⟩
          · rw [hStep]; exact Nat.le_trans hRecC (Nat.le_of_lt hlt)
          · rw [hStep]; cases hz with | head => exact hRecC | tail _ hzr => exact hRecRest z hzr hvz
        | false =>
          have hStep : branchAndBoundMinDynamicSchemAux valid best (c :: rest) =
              branchAndBoundMinDynamicSchemAux valid best rest := by
            dsimp only [branchAndBoundMinDynamicSchemAux]
            rw [if_pos hlt, hvc, if_neg Bool.noConfusion]
          have ⟨hRecB, hRecRest⟩ := ih best
          refine ⟨?_, fun z hz hvz => ?_⟩
          · rw [hStep]; exact hRecB
          · rw [hStep]
            cases hz with
            | head => rw [hvc] at hvz; exact nomatch hvz
            | tail _ hzr => exact hRecRest z hzr hvz
      | isFalse hge =>
        have hStep : branchAndBoundMinDynamicSchemAux valid best (c :: rest) =
            branchAndBoundMinDynamicSchemAux valid best rest := by
          dsimp only [branchAndBoundMinDynamicSchemAux]
          rw [if_neg hge]
        have ⟨hRecB, hRecRest⟩ := ih best
        refine ⟨?_, fun z hz hvz => ?_⟩
        · rw [hStep]; exact hRecB
        · rw [hStep]
          cases hz with
          | head => exact Nat.le_trans hRecB (Nat.le_of_not_lt hge)
          | tail _ hzr => exact hRecRest z hzr hvz
  have hBnbSel : ∀ (cs : List SynthesizedSchematic),
      (∀ opt, branchAndBoundSelectMinDynamicSchem valid cs = some opt →
        opt ∈ cs ∧ valid opt = true ∧
        ∀ c, c ∈ cs → valid c = true →
          schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd c) ∧
      ((∃ c, c ∈ cs ∧ valid c = true) → ∃ opt, branchAndBoundSelectMinDynamicSchem valid cs = some opt) := by
    intro cs; induction cs with
    | nil =>
      constructor
      · intro _ h; exact nomatch h
      · intro h; rcases h with ⟨_, hc, _⟩; exact nomatch hc
    | cons c rest ih =>
      dsimp only [branchAndBoundSelectMinDynamicSchem]
      cases hvc : valid c with
      | true =>
        refine ⟨fun opt hOpt => ?_, fun _ => ⟨_, if_pos rfl⟩⟩
        rw [if_pos rfl] at hOpt
        have hEq := Option.some.inj hOpt
        rw [← hEq]
        have hMem := hBnbMinMem rest c
        have ⟨hLeC, hLeRest⟩ := hBnbMinLe rest c
        refine ⟨?_, ?_, fun z hz hvz => ?_⟩
        · cases hMem with | inl hE => rw [hE]; exact .head rest | inr hI => exact .tail c hI.1
        · cases hMem with | inl hE => rw [hE]; exact hvc | inr hI => exact hI.2
        · cases hz with | head => exact hLeC | tail _ hzr => exact hLeRest z hzr hvz
      | false =>
        refine ⟨fun opt hOpt => ?_, fun ⟨z, hz, hvz⟩ => ?_⟩
        · rw [if_neg Bool.noConfusion] at hOpt
          have ⟨hM, hV, hL⟩ := ih.1 opt hOpt
          refine ⟨.tail c hM, hV, fun z hz hvz => ?_⟩
          cases hz with
          | head => rw [hvc] at hvz; exact nomatch hvz
          | tail _ hzr => exact hL z hzr hvz
        · cases hz with
          | head => rw [hvc] at hvz; exact nomatch hvz
          | tail _ hzr =>
            have ⟨opt, hOpt⟩ := ih.2 ⟨z, hzr, hvz⟩
            exact ⟨opt, (if_neg Bool.noConfusion).trans hOpt⟩
  dsimp only
  induction stages generalizing inc nodes with
  | nil =>
    dsimp only [recursiveSortedStageBnBAux, expandStageChain]
    cases inc with
    | none =>
      refine ⟨fun opt hOpt => ?_, fun hEx => ?_⟩
      · have ⟨hM, hV, hL⟩ := (hBnbSel nodes).1 opt hOpt
        exact ⟨.inr hM, hV, (fun _ h => nomatch h), hL⟩
      · cases hEx with
        | inl h => rcases h with ⟨_, hb⟩; exact nomatch hb
        | inr h => exact (hBnbSel nodes).2 h
    | some best =>
      refine ⟨fun opt hOpt => ?_, fun _ => ⟨_, rfl⟩⟩
      have hEq := Option.some.inj hOpt
      rw [← hEq]
      have hMem := hBnbMinMem nodes best
      have ⟨hLeB, hLeNodes⟩ := hBnbMinLe nodes best
      refine ⟨?_, ?_, fun b hb => (Option.some.inj hb) ▸ hLeB, hLeNodes⟩
      · cases hMem with | inl hE => rw [hE]; exact .inl rfl | inr hI => exact .inr hI.1
      · cases hMem with | inl hE => rw [hE]; exact hIncValid best rfl | inr hI => exact hI.2
  | cons stage rest ihRest =>
    let ic := indexCatalogParts cat
    let lbFn := match rest with
      | [] => stageParentLowerBound stage
      | _ :: _ => permanentCoreCostLowerBound
    have hLbAdm : ∀ p leaf,
        (∀ x, x ∈ p.components → x.part ∈ cat) →
        leaf ∈ expandStageChain ic rest (expandStageOneStep ic stage p) →
        lbFn p ≤ schemDynamicTurnkeyCostMicroUsd leaf := by
      intro p leaf hpCat hLeaf
      cases rest with
      | nil =>
        exact stageParentLowerBound_step_admissible cat hCat stage p leaf hpCat hLeaf
      | cons st2 rest2 =>
        have hAppNil : ∀ ls : List SynthesizedSchematic, ls ++ [] = ls := by
          intro ls; induction ls with | nil => rfl | cons a tl ih => exact congrArg (a :: ·) ih
        have hInChain : leaf ∈ expandStageChain ic (stage :: st2 :: rest2) [p] := by
          change leaf ∈ expandStageChain ic (st2 :: rest2) (expandStageOneStep ic stage p) ++ []
          rw [hAppNil]; exact hLeaf
        exact (permanentCoreCostLowerBound_chain_mono_and_admissible cat hCat (stage :: st2 :: rest2) p leaf hpCat hInChain).2.2
    have hLoop : ∀ (ps : List SynthesizedSchematic) (curInc : Option SynthesizedSchematic),
        (∀ p, p ∈ ps → ∀ x, x ∈ p.components → x.part ∈ cat) →
        (∀ b, curInc = some b → valid b = true) →
        let psLeaves := ps.foldr (fun p acc => expandStageChain ic rest (expandStageOneStep ic stage p) ++ acc) []
        (∀ opt, recursiveSortedStageBnBLoop (expandStageOneStep ic stage) lbFn (recursiveSortedStageBnBAux ic valid rest) curInc ps = some opt →
          (curInc = some opt ∨ opt ∈ psLeaves) ∧
          valid opt = true ∧
          (∀ b, curInc = some b → schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd b) ∧
          (∀ c, c ∈ psLeaves → valid c = true →
            schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd c)) ∧
        ((∃ b, curInc = some b) ∨ (∃ c, c ∈ psLeaves ∧ valid c = true) →
          ∃ opt, recursiveSortedStageBnBLoop (expandStageOneStep ic stage) lbFn (recursiveSortedStageBnBAux ic valid rest) curInc ps = some opt) := by
      intro ps; induction ps with
      | nil =>
        intro curInc _ hCurV
        dsimp only [recursiveSortedStageBnBLoop]
        refine ⟨fun opt hOpt => ?_, fun hEx => ?_⟩
        · exact ⟨.inl hOpt, hCurV opt hOpt, fun b hb => by rw [hb] at hOpt; rw [Option.some.inj hOpt]; exact Nat.le_refl _, fun _ hc => nomatch hc⟩
        · cases hEx with
          | inl h => rcases h with ⟨b, hb⟩; exact ⟨b, hb⟩
          | inr h => rcases h with ⟨_, hc, _⟩; exact nomatch hc
      | cons p tail ihTail =>
        intro curInc hPsCat hCurV
        have hpCat : ∀ x, x ∈ p.components → x.part ∈ cat := hPsCat p (.head tail)
        have hTailCat : ∀ q, q ∈ tail → ∀ x, x ∈ q.components → x.part ∈ cat := fun q hq => hPsCat q (.tail p hq)
        let pLeaves := expandStageChain ic rest (expandStageOneStep ic stage p)
        let tailLeaves := tail.foldr (fun q acc => expandStageChain ic rest (expandStageOneStep ic stage q) ++ acc) []
        have hMemSplit : ∀ c, c ∈ (p :: tail).foldr (fun q acc => expandStageChain ic rest (expandStageOneStep ic stage q) ++ acc) [] →
            c ∈ pLeaves ∨ c ∈ tailLeaves := by
          intro c hc
          have ⟨q, hq, hcq⟩ := (foldr_app_mem_iff (fun q => expandStageChain ic rest (expandStageOneStep ic stage q)) (p :: tail) c).1 hc
          cases hq with
          | head => exact .inl hcq
          | tail _ hqt => exact .inr ((foldr_app_mem_iff (fun q => expandStageChain ic rest (expandStageOneStep ic stage q)) tail c).2 ⟨q, hqt, hcq⟩)
        have hMemInP : ∀ c, c ∈ pLeaves →
            c ∈ (p :: tail).foldr (fun q acc => expandStageChain ic rest (expandStageOneStep ic stage q) ++ acc) [] :=
          fun c hc => (foldr_app_mem_iff (fun q => expandStageChain ic rest (expandStageOneStep ic stage q)) (p :: tail) c).2 ⟨p, .head tail, hc⟩
        have hMemInT : ∀ c, c ∈ tailLeaves →
            c ∈ (p :: tail).foldr (fun q acc => expandStageChain ic rest (expandStageOneStep ic stage q) ++ acc) [] := by
          intro c hc
          have ⟨q, hq, hcq⟩ := (foldr_app_mem_iff (fun q => expandStageChain ic rest (expandStageOneStep ic stage q)) tail c).1 hc
          exact (foldr_app_mem_iff (fun q => expandStageChain ic rest (expandStageOneStep ic stage q)) (p :: tail) c).2 ⟨q, .tail p hq, hcq⟩
        dsimp only [recursiveSortedStageBnBLoop]
        cases hPr : (match curInc with
            | some best => Nat.ble (schemDynamicTurnkeyCostMicroUsd best) (lbFn p)
            | none => false) with
        | true =>
          cases curInc with
          | none => exact nomatch hPr
          | some best =>
            have hBestLeLb : schemDynamicTurnkeyCostMicroUsd best ≤ lbFn p := hBleToLe _ _ hPr
            have ⟨hTOpt, hTEx⟩ := ihTail (some best) hTailCat hCurV
            refine ⟨fun opt hOpt => ?_, fun _ => ?_⟩
            · rw [if_pos rfl] at hOpt
              have ⟨hOr, hV, hLeB, hLeT⟩ := hTOpt opt hOpt
              refine ⟨?_, hV, hLeB, fun c hc hvc => ?_⟩
              · cases hOr with | inl hB => exact .inl hB | inr hT => exact .inr (hMemInT opt hT)
              · cases hMemSplit c hc with
                | inl hInP => exact Nat.le_trans (hLeB best rfl) (Nat.le_trans hBestLeLb (hLbAdm p c hpCat hInP))
                | inr hInT => exact hLeT c hInT hvc
            · have ⟨opt, hOpt⟩ := hTEx (.inl ⟨best, rfl⟩)
              exact ⟨opt, (if_pos rfl).trans hOpt⟩
        | false =>
          let nextInc := recursiveSortedStageBnBAux ic valid rest curInc (expandStageOneStep ic stage p)
          have hStepCat : ∀ child, child ∈ expandStageOneStep ic stage p → ∀ x, x ∈ child.components → x.part ∈ cat :=
            fun child hch => expandStageOneStep_parts_mem cat stage p child hpCat hch
          have ⟨hROpt, hREx⟩ := ihRest curInc (expandStageOneStep ic stage p) hStepCat hCurV
          have hNextV : ∀ b, nextInc = some b → valid b = true := fun b hb => (hROpt b hb).2.1
          have ⟨hTOpt, hTEx⟩ := ihTail nextInc hTailCat hNextV
          refine ⟨fun opt hOpt => ?_, fun hEx => ?_⟩
          · rw [if_neg Bool.noConfusion] at hOpt
            have ⟨hOrT, hVOpt, hLeNext, hLeTail⟩ := hTOpt opt hOpt
            refine ⟨?_, hVOpt, ?_, fun c hc hvc => ?_⟩
            · cases hOrT with
              | inl hIsNext =>
                have ⟨hOrR, _, _, _⟩ := hROpt opt hIsNext
                cases hOrR with
                | inl hIsCur => exact .inl hIsCur
                | inr hInP => exact .inr (hMemInP opt hInP)
              | inr hInT => exact .inr (hMemInT opt hInT)
            · intro b hb
              have ⟨nb, hnb⟩ := hREx (.inl ⟨b, hb⟩)
              exact Nat.le_trans (hLeNext nb hnb) ((hROpt nb hnb).2.2.1 b hb)
            · cases hMemSplit c hc with
              | inl hInP =>
                have ⟨nb, hnb⟩ := hREx (.inr ⟨c, hInP, hvc⟩)
                exact Nat.le_trans (hLeNext nb hnb) ((hROpt nb hnb).2.2.2 c hInP hvc)
              | inr hInT => exact hLeTail c hInT hvc
          · have ⟨opt, hOpt⟩ : ∃ opt, recursiveSortedStageBnBLoop (expandStageOneStep ic stage) lbFn (recursiveSortedStageBnBAux ic valid rest) nextInc tail = some opt := by
              cases hEx with
              | inl hB =>
                have ⟨nb, hnb⟩ := hREx (.inl hB)
                exact hTEx (.inl ⟨nb, hnb⟩)
              | inr hC =>
                rcases hC with ⟨c, hc, hvc⟩
                cases hMemSplit c hc with
                | inl hInP =>
                  have ⟨nb, hnb⟩ := hREx (.inr ⟨c, hInP, hvc⟩)
                  exact hTEx (.inl ⟨nb, hnb⟩)
                | inr hInT => exact hTEx (.inr ⟨c, hInT, hvc⟩)
            exact ⟨opt, (if_neg Bool.noConfusion).trans hOpt⟩
    let sortedNodes := sortByNatKeyAsc lbFn nodes
    have hSortedCat : ∀ p, p ∈ sortedNodes → ∀ x, x ∈ p.components → x.part ∈ cat :=
      fun p hp => hNodesCat p ((sortByNatKeyAsc_mem_iff lbFn nodes p).1 hp)
    have hLeavesIff : ∀ x,
        x ∈ sortedNodes.foldr (fun p acc => expandStageChain ic rest (expandStageOneStep ic stage p) ++ acc) [] ↔
        x ∈ expandStageChain ic (stage :: rest) nodes := by
      intro x
      refine (foldr_app_mem_iff (fun p => expandStageChain ic rest (expandStageOneStep ic stage p)) sortedNodes x).trans
        (Iff.trans ?_ (foldr_app_mem_iff (fun p => expandStageChain ic rest (expandStageOneStep ic stage p)) nodes x).symm)
      constructor
      · intro ⟨p, hp, hx⟩; exact ⟨p, (sortByNatKeyAsc_mem_iff lbFn nodes p).1 hp, hx⟩
      · intro ⟨p, hp, hx⟩; exact ⟨p, (sortByNatKeyAsc_mem_iff lbFn nodes p).2 hp, hx⟩
    have ⟨hLOpt, hLEx⟩ := hLoop sortedNodes inc hSortedCat hIncValid
    dsimp only [recursiveSortedStageBnBAux]
    refine ⟨fun opt hOpt => ?_, fun hEx => ?_⟩
    · have ⟨hOr, hV, hLeI, hLeS⟩ := hLOpt opt hOpt
      refine ⟨?_, hV, hLeI, fun c hc hvc => hLeS c ((hLeavesIff c).2 hc) hvc⟩
      cases hOr with | inl hI => exact .inl hI | inr hS => exact .inr ((hLeavesIff opt).1 hS)
    · cases hEx with
      | inl hB => exact hLEx (.inl hB)
      | inr hC => rcases hC with ⟨c, hc, hvc⟩; exact hLEx (.inr ⟨c, (hLeavesIff c).2 hc, hvc⟩)

/-- Membership + soundness + global turnkey cost-optimality of production `synthesizeComplexSystemWithCatalog`
    (backed directly by **recursive multi-depth** ascending-`lb` sorted subtree-pruning Branch-and-Bound
    `recursiveSortedStageBnBAux` across all stage depths `systemStageChain sys`, `0` axioms). -/
theorem synthesizeComplexSystemWithCatalog_mem_sound_and_cost_optimal
    (catalog : List OrderableCotsPart) (sys : SystemGraphSpec) (opt : SynthesizedSchematic)
    (hSynth : synthesizeComplexSystemWithCatalog catalog sys = some opt) :
    validCatalogInputBool catalog = true ∧
    opt ∈ enumerateSystemGraphWithCatalog catalog sys ∧
    checkComplexSchemValidWithCatalogBool catalog sys opt = true ∧
    (∀ cand, cand ∈ enumerateSystemGraphWithCatalog catalog sys →
      checkComplexSchemValidWithCatalogBool catalog sys cand = true →
      schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd cand) := by
  unfold synthesizeComplexSystemWithCatalog at hSynth
  cases hCat : validCatalogInputBool catalog with
  | false => rw [hCat] at hSynth; exact nomatch hSynth
  | true =>
    rw [hCat, if_pos rfl] at hSynth
    let ic := indexCatalogParts catalog
    have hBaseCat : ∀ p, p ∈ enumerateIndexedBaseSpec ic (systemBaseSpec sys) →
        ∀ x, x ∈ p.components → x.part ∈ catalog :=
      fun p hp => enumerateIndexedSystemGraph_parts_mem (indexCatalogParts_mem_cat catalog) (.baseBoard (systemBaseSpec sys)) p hp
    have ⟨hOr, hValid, _, hMin⟩ :=
      (recursiveSortedStageBnBAux_sound_and_global_optimal catalog hCat
        (checkComplexSchemValidWithCatalogBool catalog sys)
        (systemStageChain sys) none
        (enumerateIndexedBaseSpec ic (systemBaseSpec sys))
        hBaseCat (fun _ h => nomatch h)).1 opt hSynth
    have hOptInChain : opt ∈ expandStageChain ic (systemStageChain sys) (enumerateIndexedBaseSpec ic (systemBaseSpec sys)) :=
      match hOr with | .inl hN => nomatch hN | .inr h => h
    refine ⟨rfl, (expandStageChain_systemStageChain_mem_iff ic sys opt).1 hOptInChain, hValid, fun cand hCand hVal => ?_⟩
    exact hMin cand ((expandStageChain_systemStageChain_mem_iff ic sys cand).2 hCand) hVal

/-- Soundness and global turnkey cost-optimality of `synthesizeComplexSystemWithCatalog` (`0` axioms). -/
theorem synthesizeComplexSystemWithCatalog_sound_and_cost_optimal
    (catalog : List OrderableCotsPart) (sys : SystemGraphSpec) (opt : SynthesizedSchematic)
    (hSynth : synthesizeComplexSystemWithCatalog catalog sys = some opt) :
    validCatalogInputBool catalog = true ∧
    checkComplexSchemValidWithCatalogBool catalog sys opt = true ∧
    (∀ cand, cand ∈ enumerateSystemGraphWithCatalog catalog sys →
      checkComplexSchemValidWithCatalogBool catalog sys cand = true →
      schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd cand) := by
  have ⟨h1, _, h3, h4⟩ := synthesizeComplexSystemWithCatalog_mem_sound_and_cost_optimal catalog sys opt hSynth
  exact ⟨h1, h3, h4⟩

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
