import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc
import FieldLean.Hardware.TurnkeyPcbaFrontierBridges

set_option autoImplicit false

/-!
# Turnkey PCBA General Arbitrary-Circuit Compiler, Diagnostic Verifier & 4-Board Signoff

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`,
`-DwarningAsError=true`, `0 maxHeartbeats` overrides) generalization of the Turnkey PCBA compiler
to **ANY ARBITRARY CIRCUIT NETLIST** completely beyond the 4 fixed power/AFE/timer board families:

1. **First-Class Arbitrary-Circuit IR (`ArbitraryCompSpec`, `ArbitraryElectricalCheck`, `ArbitraryCircuitSpec`)**:
   Declarative netlist + operating-stress + general user electrical/stability certificates
   (`.quarticKharitonov`, `.cubicRouth`, `.dividerRatio`, `.rcCutoffBand`).
2. **Executable Arbitrary-Circuit Compiler (`compileArbitraryCircuitWithCatalog`) & Structured
   Counterexample / Diagnostic Reporter (`DiagnosticVerdict`, `diagnoseArbitraryCircuit`)**:
   - Validates arbitrary dynamic input catalog `cat` (`validCatalogInputBool cat`),
   - Resolves every component dynamically by `lcscPart`, rejecting unknown SKUs, duplicate refDes,
     mismatched pin counts, or invalid net IDs,
   - Enforces exact electrical & electro-thermal Safe Operating Area (`checkArbitraryCompSoaBool`),
   - Computes exact submodular turnkey cost `TurnkeyCostVal` (unit prices + deduplicated Extended fees),
   - Places & 2-layer routes via `placeAndRoutePcbaBoard`,
   - Verifies ALL physical, electrical & CAM gates: multi-layer `O(M log M)` Sweep-Line DRC,
     tag-blind 3D excised-pour Quotient-LVS (both Zero-Shorts coloring & Zero-Opens spanning),
     low-`Z` `≥ 400 µm` excised-pour ground corridor connectivity, edge keepout, drill/FR-4 web,
     SMEMA 3-fiducial Poka-Yoke, zero-acid-trap, `105°C` IR-drop, catalog SKU provenance, and all
     user `ArbitraryElectricalCheck` predicates,
   - Emits the full 13-stream `TurnkeyFoundryBundle` (9 Gerber X2 + Excellon2 + BOM + SMD CPL + SPICE).
3. **Master Zero-Axiom Soundness Theorems (`compileArbitraryCircuitWithCatalog_sound`,
   `diagnoseArbitraryCircuit_iff_compile`, `arbitraryCircuit_fourWay_certifies_compile`)**:
   Certify catalog membership (`part ∈ cat`), electrical/thermal SOA, IPC DRC, tag-blind Quotient-LVS
   + pin-partition LVS, low-`Z` ground connectivity, universal `[OrderedField F]` 5D Kharitonov
   quartic + 4D cubic Routh + 3D saddle divider + `1/(2πRC)` cutoff band stability, `%`-free Gerber X2
   `G04` headers, exact `%FSLAX46Y46*%` coordinate round-trip, and 13-stream AST bijection.
4. **4 Diverse Real-World Arbitrary Circuits + Zero-Axiom Kernel Signoff (`0` axioms, `0 maxHeartbeats`)**:
   - `arbSpecWheatstoneInstAmp` (Wheatstone Bridge + Dual Op-Amp Instrumentation Front-End, 15 comps),
   - `arbSpecSpiI2cProtectedBus` (ESD/TVS-Protected Dual 4-Pin I2C/SPI Bus Breakout, 14 comps),
   - `arbSpecPiLcLowPassFilter` (Pi-Topology LC Low-Pass Filter + Dual Op-Amp Output Buffer, 12 comps),
   - `arbSpecDualWindowComparator` (3-Resistor Precision Ladder + Dual Window Comparator, 15 comps).
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

universe u

/-! ## Part 1: First-Class General Arbitrary-Circuit IR -/

/-- Declarative specification of a single component instance in an arbitrary user circuit netlist,
    referencing an orderable part dynamically by LCSC SKU string (`lcscPart`) with explicit pin-to-net
    bindings and peak electrical/thermal operating stress. -/
structure ArbitraryCompSpec where
  refDes    : String
  lcscPart  : String
  pinNets   : List (Nat × Nat)
  vOpPeakMv : Nat
  iOpPeakMa : Nat
  pOpPeakMw : Nat
deriving DecidableEq

/-- General user-supplied electrical & continuous-interval stability certificates checked against
    the resolved schematic netlist and lifted to universal `[OrderedField F]` soundness theorems. -/
inductive ArbitraryElectricalCheck where
  | quarticKharitonov (label : String)
      (a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi : Nat)
  | cubicRouth (label : String)
      (a3Hi a2Lo a1Lo a0Hi : Nat)
  | dividerRatio (label : String) (rTopRef rBotRef : String)
      (vRefMinMv vRefMaxMv vOutMinMv vOutMaxMv : Nat)
  | rcCutoffBand (label : String) (rRef cRef : String)
      (fMinHz fMaxHz : Nat)
deriving DecidableEq

/-- Human-readable label of an `ArbitraryElectricalCheck` for structured diagnostics. -/
def arbitraryElectricalCheckLabel : ArbitraryElectricalCheck → String
  | .quarticKharitonov lbl _ _ _ _ _ _ _ _ _ _ => lbl
  | .cubicRouth lbl _ _ _ _                    => lbl
  | .dividerRatio lbl _ _ _ _ _ _              => lbl
  | .rcCutoffBand lbl _ _ _ _                  => lbl

/-- First-class arbitrary circuit specification completely independent of fixed board families. -/
structure ArbitraryCircuitSpec where
  boardTitle       : String
  tAmbMaxC         : Nat
  nets             : List SchemNet
  components       : List ArbitraryCompSpec
  electricalChecks : List ArbitraryElectricalCheck
deriving DecidableEq

/-- Structured compilation result returning either the certified 13-stream `TurnkeyFoundryBundle`
    or the exact failing gate identifier and human-readable diagnostic counterexample. -/
inductive DiagnosticVerdict where
  | pass (bundle : TurnkeyFoundryBundle)
  | fail (gateName : String) (details : String)

/-! ## Part 2: Executable Electrical, Stability & Safe Operating Area (SOA) Gates -/

/-- Executable sharp 2-corner Anderson–Jury–Mansour Kharitonov quartic stability gate (`0` axioms):
    for `a4 s⁴ + a3 s³ + a2 s² + a1 s + a0` with positive coefficient intervals `[a_k^lo, a_k^hi]`,
    checks positivity (`1 ≤ lo ≤ hi`) and strict positivity of BOTH `K₂` and `K₃` determinants. -/
def quartic2CornerKharitonovOk
    (a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi : Nat) : Bool :=
  Nat.ble 1 a4Lo && Nat.ble a4Lo a4Hi &&
  Nat.ble 1 a3Lo && Nat.ble a3Lo a3Hi &&
  Nat.ble 1 a2Lo && Nat.ble a2Lo a2Hi &&
  Nat.ble 1 a1Lo && Nat.ble a1Lo a1Hi &&
  Nat.ble 1 a0Lo && Nat.ble a0Lo a0Hi &&
  Nat.ble (a4Hi * a1Hi * a1Hi + a3Lo * a3Lo * a0Hi + 1) (a3Lo * a2Lo * a1Hi) &&
  Nat.ble (a4Hi * a1Lo * a1Lo + a3Hi * a3Hi * a0Hi + 1) (a3Hi * a2Lo * a1Lo)

/-- Executable 1-corner cubic Routh–Hurwitz stability gate (`0` axioms):
    for `a3 s³ + a2 s² + a1 s + a0`, verifies positive worst-case bounds and `a3Hi * a0Hi < a2Lo * a1Lo`. -/
def cubicRouthOk (a3Hi a2Lo a1Lo a0Hi : Nat) : Bool :=
  Nat.ble 1 a3Hi && Nat.ble 1 a2Lo && Nat.ble 1 a1Lo && Nat.ble 1 a0Hi &&
  Nat.ble (a3Hi * a0Hi + 1) (a2Lo * a1Lo)

/-- Exact electrical & electro-thermal Safe Operating Area (SOA) check for an arbitrary resolved
    component instance (exact `Nat` arithmetic, `0` axioms):
    - `vOpPeakMv ≤ part.vMaxMv`
    - `iOpPeakMa ≤ part.iMaxMa`
    - `pOpPeakMw ≤ part.pMaxMw`
    - `tAmbMaxC * 1000 + part.rThetaJaCPerW * pOpPeakMw < part.tJMaxC * 1000`
    - For `.powerInductor _ _ iSatMa`: `iOpPeakMa ≤ iSatMa` (saturation safety). -/
def checkArbitraryCompSoaBool (tAmbMaxC : Nat) (inst : SynthesizedCompInst) : Bool :=
  Nat.ble inst.vOpPeakMv inst.part.vMaxMv &&
  Nat.ble inst.iOpPeakMa inst.part.iMaxMa &&
  Nat.ble inst.pOpPeakMw inst.part.pMaxMw &&
  Nat.ble (tAmbMaxC * 1000 + inst.part.rThetaJaCPerW * inst.pOpPeakMw + 1) (inst.part.tJMaxC * 1000) &&
  match inst.part.category with
  | .powerInductor _ _ iSatMa => Nat.ble inst.iOpPeakMa iSatMa
  | _ => true

/-- Evaluate a single user `ArbitraryElectricalCheck` against the resolved schematic `schem`:
    - `.quarticKharitonov`: exact 2-corner Kharitonov quartic check (`quartic2CornerKharitonovOk`),
    - `.cubicRouth`: exact 1-corner cubic Routh–Hurwitz check (`cubicRouthOk`),
    - `.dividerRatio`: exact division-free 3D saddle-corner ratio check extracting `rTop`, `rBot`
      and their manufacturing tolerances directly from `schem.components`,
    - `.rcCutoffBand`: exact division-free interval `1/(2πRC)` cutoff band check extracting `R` and
      DC-bias-derated `C` directly from `schem.components` with certified `2π ∈ [6.283, 6.284]`. -/
def checkSingleArbitraryElectricalBool (schem : SynthesizedSchematic) :
    ArbitraryElectricalCheck → Bool
  | .quarticKharitonov _ a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi =>
    quartic2CornerKharitonovOk a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi
  | .cubicRouth _ a3Hi a2Lo a1Lo a0Hi =>
    cubicRouthOk a3Hi a2Lo a1Lo a0Hi
  | .dividerRatio _ rTopRef rBotRef vRefMinMv vRefMaxMv vOutMinMv vOutMaxMv =>
    match schem.components.find? (fun c => c.refDes == rTopRef),
          schem.components.find? (fun c => c.refDes == rBotRef) with
    | some cTop, some cBot =>
      let rTopM := resistorMilliOhm cTop.part
      let rBotM := resistorMilliOhm cBot.part
      let tTop  := cTop.part.tolPermille
      let tBot  := cBot.part.tolPermille
      if !(Nat.ble 1 rTopM && Nat.ble 1 rBotM &&
           Nat.ble (tTop + 1) 1000 && Nat.ble (tBot + 1) 1000 &&
           Nat.ble 1 vRefMinMv && Nat.ble vRefMinMv vRefMaxMv &&
           Nat.ble vOutMinMv vOutMaxMv) then false
      else
        let rTopLo := rTopM * (1000 - tTop)
        let rTopHi := rTopM * (1000 + tTop)
        let rBotLo := rBotM * (1000 - tBot)
        let rBotHi := rBotM * (1000 + tBot)
        Nat.ble (vOutMinMv * (rTopHi + rBotLo)) (vRefMinMv * rBotLo) &&
        Nat.ble (vRefMaxMv * rBotHi) (vOutMaxMv * (rTopLo + rBotHi))
    | _, _ => false
  | .rcCutoffBand _ rRef cRef fMinHz fMaxHz =>
    match schem.components.find? (fun c => c.refDes == rRef),
          schem.components.find? (fun c => c.refDes == cRef) with
    | some cR, some cC =>
      let rM   := resistorMilliOhm cR.part
      let cPf  := effectiveCapacitancePf cC.part cC.vOpPeakMv
      let tolR := cR.part.tolPermille
      let tolC := cC.part.tolPermille
      if !(Nat.ble 1 rM && Nat.ble 1 cPf &&
           Nat.ble (tolR + 1) 1000 && Nat.ble (tolC + 1) 1000 &&
           Nat.ble 1 fMinHz && Nat.ble fMinHz fMaxHz) then false
      else
        let rLo := rM * (1000 - tolR)
        let rHi := rM * (1000 + tolR)
        let cLo := cPf * (1000 - tolC)
        let cHi := cPf * (1000 + tolC)
        Nat.ble (fMinHz * 6284 * rHi * cHi) 1000000000000000000000000 &&
        Nat.ble 1000000000000000000000000 (fMaxHz * 6283 * rLo * cLo)
    | _, _ => false

/-- Check all user electrical/stability predicates on `schem`. -/
def checkAllArbitraryElectricalBool (schem : SynthesizedSchematic)
    (checks : List ArbitraryElectricalCheck) : Bool :=
  checks.all (checkSingleArbitraryElectricalBool schem)

/-- Return the first failing user electrical check (if any), for structured failure diagnostics. -/
def findFirstFailingElectricalCheck (schem : SynthesizedSchematic) :
    List ArbitraryElectricalCheck → Option ArbitraryElectricalCheck
  | [] => none
  | chk :: rest =>
    if checkSingleArbitraryElectricalBool schem chk then
      findFirstFailingElectricalCheck schem rest
    else some chk

/-! ## Part 3: Dynamic Catalog Resolution, CAM/SPICE Emission, Diagnostics & Compiler -/

/-- Find the first duplicate or empty string in a list (for pinpoint `DUPLICATE_REFDES` diagnostics). -/
private def findBadRefDesGo (seen : List String) : List ArbitraryCompSpec → Option String
  | [] => none
  | c :: rest =>
    if c.refDes.isEmpty then some "<empty>"
    else if seen.contains c.refDes then some c.refDes
    else findBadRefDesGo (c.refDes :: seen) rest

/-- Check exact pin coverage of `c.pinNets` against `part.footprint.pads` and declared net IDs. -/
def checkArbitraryCompPinsBool (declaredNetIds : List Nat) (part : OrderableCotsPart)
    (pinNets : List (Nat × Nat)) : Bool :=
  (pinNets.length == part.pinCount) &&
  allDistinctNat (pinNets.map (·.1)) &&
  part.footprint.pads.all fun pad =>
    match pinNets.find? (fun pn => pn.1 == pad.pinNumber) with
    | none => false
    | some (_, nid) => declaredNetIds.contains nid

/-- Lookup an `OrderableCotsPart` dynamically from `cat` by exact `lcscPart` string. -/
def lookupCatalogPartByLcsc : List OrderableCotsPart → String → Option OrderableCotsPart
  | [], _ => none
  | p :: ps, lcsc =>
    if p.lcscPart == lcsc then some p
    else lookupCatalogPartByLcsc ps lcsc

/-- Structured outcome of resolving an `ArbitraryCircuitSpec` against dynamic catalog `cat`. -/
inductive ArbResolveResult where
  | ok   (schem : SynthesizedSchematic)
  | fail (gateName : String) (details : String)

private def resolveArbitraryCompsGo (cat : List OrderableCotsPart) (declaredNetIds : List Nat)
    (tAmbMaxC : Nat) :
    List ArbitraryCompSpec → List SynthesizedCompInst → Except (String × String) (List SynthesizedCompInst)
  | [], acc => .ok acc.reverse
  | c :: rest, acc =>
    match lookupCatalogPartByLcsc cat c.lcscPart with
    | none =>
      .error ("SKU_NOT_FOUND: " ++ c.lcscPart,
        "Component '" ++ c.refDes ++ "' references LCSC SKU '" ++ c.lcscPart ++
        "' which is not present in the active catalog.")
    | some part =>
      if !(checkArbitraryCompPinsBool declaredNetIds part c.pinNets) then
        .error ("PIN_NET_MISMATCH: " ++ c.refDes,
          "Component '" ++ c.refDes ++ "' (" ++ c.lcscPart ++ ") pin map does not match its " ++
          toString part.pinCount ++ "-pin footprint or references an undeclared net ID.")
      else
        let inst : SynthesizedCompInst :=
          { refDes    := c.refDes
            part      := part
            vOpPeakMv := c.vOpPeakMv
            iOpPeakMa := c.iOpPeakMa
            pOpPeakMw := c.pOpPeakMw
            pinNets   := c.pinNets }
        if !(checkArbitraryCompSoaBool tAmbMaxC inst) then
          let tjMc := tAmbMaxC * 1000 + part.rThetaJaCPerW * c.pOpPeakMw
          .error ("SOA_THERMAL_BREACH: " ++ c.refDes,
            "Component '" ++ c.refDes ++ "' (" ++ c.lcscPart ++ ") breached electrical/thermal SOA at T_amb=" ++
            toString tAmbMaxC ++ "C (V=" ++ toString c.vOpPeakMv ++ "/" ++ toString part.vMaxMv ++
            "mV, I=" ++ toString c.iOpPeakMa ++ "/" ++ toString part.iMaxMa ++
            "mA, P=" ++ toString c.pOpPeakMw ++ "/" ++ toString part.pMaxMw ++
            "mW, Tj=" ++ toString tjMc ++ "/" ++ toString (part.tJMaxC * 1000) ++ "mC).")
        else
          resolveArbitraryCompsGo cat declaredNetIds tAmbMaxC rest (inst :: acc)

/-- Core arbitrary netlist resolution & SOA verification (assuming `cat` is already validated). -/
def resolveArbitrarySchematicCore (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) :
    ArbResolveResult :=
  if spec.nets.isEmpty || spec.components.isEmpty then
    .fail "NETLIST_EMPTY"
      "Arbitrary circuit netlist must contain at least one net and at least one component."
  else if !(allDistinctNat (spec.nets.map (·.netId))) ||
          !(spec.nets.any (fun n => n.netId == 0)) ||
          !(spec.nets.all (fun n => !n.netName.isEmpty)) then
    .fail "NETLIST_INVALID_NETS"
      "Netlist must declare canonical GND net (netId=0), unique net IDs, and non-empty net names."
  else
    match findBadRefDesGo [] spec.components with
    | some badRef =>
      .fail ("DUPLICATE_REFDES: " ++ badRef)
        ("Component reference designator '" ++ badRef ++ "' is empty or duplicated in netlist.")
    | none =>
      let declaredNetIds := spec.nets.map (·.netId)
      match resolveArbitraryCompsGo cat declaredNetIds spec.tAmbMaxC spec.components [] with
      | .error (gate, msg) => .fail gate msg
      | .ok resolvedComps =>
        let maxTjMc := resolvedComps.foldl (fun acc inst =>
          let tj := spec.tAmbMaxC * 1000 + inst.part.rThetaJaCPerW * inst.pOpPeakMw
          if Nat.ble acc tj then tj else acc) (spec.tAmbMaxC * 1000)
        let maxVNet := spec.nets.foldl (fun acc n =>
          if Nat.ble acc n.vPeakMv then n.vPeakMv else acc) 0
        let schem : SynthesizedSchematic :=
          { boardTitle        := spec.boardTitle
            archKind          := .archMultiStageSystem
            nets              := spec.nets
            components        := resolvedComps
            vOutWorstMinMv    := 0
            vOutWorstMaxMv    := maxVNet
            rippleWorstMv     := 0
            fCharWorstMinHz   := 0
            fCharWorstMaxHz   := 0
            maxJunctionTempMc := maxTjMc
            costVal           := partsListTurnkeyCost (resolvedComps.map (·.part)) }
        .ok schem

/-- Validate `cat`, resolve every `ArbitraryCompSpec` dynamically from `cat`, enforce pin-net
    integrity and component electrical/thermal SOA, compute exact submodular turnkey cost
    `TurnkeyCostVal`, and construct a `SynthesizedSchematic` (`archKind := .archMultiStageSystem`). -/
def resolveArbitrarySchematic (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) :
    ArbResolveResult :=
  if !(validCatalogInputBool cat) then
    .fail "CATALOG_INVALID"
      "Input component catalog failed uniqueness, footprint pin-count, or rating validation."
  else resolveArbitrarySchematicCore cat spec

/-- Zero-axiom structural prefix check on `List Char` (`0 propext`, avoids `Substring` well-foundedness). -/
private def charsStartWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps => (c == p) && charsStartWith cs ps

private def strStartsWith (s pfx : String) : Bool :=
  charsStartWith s.data pfx.data

private def isSupplyLikeNetName (nm : String) : Bool :=
  strStartsWith nm "VDD" || strStartsWith nm "VCC" || strStartsWith nm "VIN" ||
  strStartsWith nm "PWR" || strStartsWith nm "V3V3" || strStartsWith nm "V5V"

private def lookupNetPeakMv (nets : List SchemNet) (nid : Nat) : Nat :=
  match nets.find? (fun n => n.netId == nid) with
  | some n => n.vPeakMv
  | none   => 3300

private def lookupNetName (nets : List SchemNet) (nid : Nat) : String :=
  match nets.find? (fun n => n.netId == nid) with
  | some n => n.netName
  | none   => "N" ++ toString nid

private def arbInstPinNet (inst : SynthesizedCompInst) (pinNum : Nat) : Nat :=
  match inst.pinNets.find? (fun pn => pn.1 == pinNum) with
  | some (_, nid) => nid
  | none          => 0

/-- Emit general nonsingular post-layout SPICE bench stimulus & load cards for any arbitrary
    placed circuit (powering supply terminals once per supply rail without voltage-source loops,
    terminating all remaining external connector pins cleanly to ground via `100k`). -/
def emitArbitraryBenchHarness (b : RoutedPcbaBoard) : List String :=
  let (stimLines, _) :=
    b.placedComps.foldl (fun (acc : List String × List Nat) pc =>
      let lines := acc.1
      let driven := acc.2
      let inst := pc.compInst
      let ref := inst.refDes
      match inst.part.category with
      | .screwTerm2P =>
        let nid := arbInstPinNet inst 1
        let nm := lookupNetName b.schem.nets nid
        let vMv := lookupNetPeakMv b.schem.nets nid
        if (isSupplyLikeNetName nm || ref == "J_PWR" || ref == "J_IN") &&
           !(driven.contains nid) && nid != 0 then
          let vStr := fastUmToMmString (if vMv == 0 then 5000 else vMv)
          (lines ++ [ "V_SUP_" ++ ref ++ " ext_" ++ ref ++ "_1 0 DC " ++ vStr ], nid :: driven)
        else
          (lines ++ [ "R_TERM_" ++ ref ++ " ext_" ++ ref ++ "_1 0 100k" ], driven)
      | .gpioHeader4P =>
        let (hLines, hDriven) :=
          ([1, 2, 3] : List Nat).foldl (fun (hAcc : List String × List Nat) k =>
            let nid := arbInstPinNet inst k
            let nm := lookupNetName b.schem.nets nid
            let vMv := lookupNetPeakMv b.schem.nets nid
            let extNd := "ext_" ++ ref ++ "_" ++ toString k
            if isSupplyLikeNetName nm && !(hAcc.2.contains nid) && nid != 0 then
              let vStr := fastUmToMmString (if vMv == 0 then 3300 else vMv)
              (hAcc.1 ++ [ "V_SUP_" ++ ref ++ "_" ++ toString k ++ " " ++ extNd ++ " 0 DC " ++ vStr ],
               nid :: hAcc.2)
            else
              (hAcc.1 ++ [ "R_TERM_" ++ ref ++ "_" ++ toString k ++ " " ++ extNd ++ " 0 100k" ],
               hAcc.2)) ([], driven)
        (lines ++ hLines, hDriven)
      | _ => (lines, driven)) ([], [])
  [ "* --- Arbitrary-Circuit Post-Layout Operating-Point Bench Harness ---" ] ++
  stimLines ++
  [ ".options method=gear reltol=1e-3 abstol=1e-9 vntol=1e-6"
  , ".op"
  , ".control"
  , "run"
  , "print all"
  , "quit"
  , ".endc" ]

/-- Emit the complete AST-identical post-layout `ngspice` deck (`board_post_layout.cir`) for any
    arbitrary routed PCB `b`. -/
def emitArbitraryCircuitNgspiceCir (b : RoutedPcbaBoard) : (List String × String) :=
  let spiceRefs := b.placedComps.map (·.compInst.refDes)
  let compCards := b.placedComps.foldr (fun pc acc => emitSingleCompSpiceCards b pc ++ acc) []
  let lines :=
    [ "* " ++ b.schem.boardTitle ++ " — Arbitrary-Circuit Post-Layout Parasitic-Extracted SPICE Deck"
    , "* Generated directly from RoutedPcbaBoard AST by FieldLean Zero-Axiom Turnkey PCBA Compiler", "" ] ++
    spiceCotsSubcircuitLibrary ++
    [ "", "* --- Placed & Routed PCB Components + Layout-Extracted Copper Trace Resistances ---" ] ++
    compCards ++ [ "" ] ++ emitArbitraryBenchHarness b ++ [ ".end" ]
  (spiceRefs, String.intercalate "\n" lines ++ "\n")

/-- Emit the full 13-stream `TurnkeyFoundryBundle` (9 Gerber X2 + Excellon2 + BOM + SMD CPL +
    Post-Layout SPICE) for any arbitrary routed PCBA board `b`. -/
def emitArbitraryCircuitFoundryBundle (b : RoutedPcbaBoard) : TurnkeyFoundryBundle :=
  let (bomRefs, bomCsv)     := emitJlcpcbBomCsv b
  let (cplRefs, cplCsv)     := emitJlcpcbCplCsv b
  let (spiceRefs, spiceCir) := emitArbitraryCircuitNgspiceCir b
  { routedBoard         := b
    bomDesignatorList   := bomRefs
    cplDesignatorList   := cplRefs
    spiceElementRefList := spiceRefs
    fCuGerber           := emitTopCopperGerber b
    bCuGerber           := emitBotCopperGerber b
    fMaskGerber         := emitSolderMaskGerber true b
    bMaskGerber         := emitSolderMaskGerber false b
    fPasteGerber        := emitSolderPasteGerber true b
    bPasteGerber        := emitSolderPasteGerber false b
    fSilkGerber         := emitTopSilkscreenGerber b
    bSilkGerber         := emitBotSilkscreenGerber b
    edgeCutsGerber      := emitEdgeCutsGerber b
    excellonDrill       := emitExcellonDrillFile b
    bomJlcpcbCsv        := bomCsv
    cplJlcpcbCsv        := cplCsv
    postLayoutSpiceCir  := spiceCir }

/-- Check all CAM / DFM / Fiducial / Acid-Trap / `105°C` IR-Drop / SKU-provenance tail gates on a
    routed arbitrary board using a single cached `extractBoardFeatureBoxes` extraction, returning
    `none` on pass or `some detailMsg` naming the exact failing sub-gate. -/
def checkArbitraryCamTailDiag (cat : List OrderableCotsPart) (b : RoutedPcbaBoard) : Option String :=
  match extractBoardFeatureBoxes b with
  | cache@⟨_, _, _, _, _⟩ =>
    if !(checkKeepoutFromCachedBoxes b cache 1000) then
      some "Board edge 1.0 mm copper keepout violation detected."
    else if !(checkDrillToDrillWebClearanceBool b 500) then
      some "Drill-to-drill 0.5 mm FR-4 web or annular-ring DFM check failed."
    else if !(checkSmemaFiducialsFromCachedBoxes b cache) then
      some "SMEMA 3-fiducial asymmetric Poka-Yoke check failed."
    else if !(checkZeroAcidTrapOrthogonalTracesBool b) then
      some "Non-orthogonal / acute acid-trap copper trace segment detected."
    else if !(checkFastTableDivisionFreeIrDropBudgetBool b) then
      some "Post-layout 105C copper trace IR-drop budget exceeded on at least one net."
    else if !(checkBoardPlacedBySkuKeyBool cat b) then
      some "Placed component catalog SKU provenance verification failed."
    else none

/-- Boolean view of the arbitrary-circuit physical tail gates (excised GND pour + CAM/DFM/IR-drop
    + SKU provenance) on a pre-routed `RoutedPcbaBoard` (one cached feature-box scan). -/
def checkArbitraryBoardTailBool (cat : List OrderableCotsPart) (b : RoutedPcbaBoard) : Bool :=
  shallowBoardK b fun fb =>
    checkExcisedGndPourConnectivityBool fb &&
    match extractBoardFeatureBoxes fb with
    | cache@⟨_, _, _, _, _⟩ =>
      checkKeepoutFromCachedBoxes fb cache 1000 &&
      checkDrillToDrillWebClearanceBool fb 500 &&
      checkSmemaFiducialsFromCachedBoxes fb cache &&
      checkZeroAcidTrapOrthogonalTracesBool fb &&
      checkFastTableDivisionFreeIrDropBudgetBool fb &&
      checkBoardPlacedBySkuKeyBool cat fb

/-- Split-budget tail-gate helper on a resolved `SynthesizedSchematic` (`1×` routing via `shallowBoardK`). -/
def checkArbitrarySplitTailBool (cat : List OrderableCotsPart) (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  shallowBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkArbitraryBoardTailBool cat fb

/-- Structured arbitrary-circuit compiler & diagnostic counterexample reporter:
    validates catalog, resolves netlist, checks component SOA and user electrical certificates,
    places and routes the PCB, runs ALL verified physical/LVS/GND/CAM gates, and returns either
    `.pass bundle` or `.fail gateName details` pinpointing the exact rejecting gate. -/
def diagnoseArbitraryCircuit (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) :
    DiagnosticVerdict :=
  match resolveArbitrarySchematic cat spec with
  | .fail gate details => .fail gate details
  | .ok schem =>
    match findFirstFailingElectricalCheck schem spec.electricalChecks with
    | some badChk =>
      .fail ("ELECTRICAL_CHECK_FAILED: " ++ arbitraryElectricalCheckLabel badChk)
        ("User electrical/stability check '" ++ arbitraryElectricalCheckLabel badChk ++
         "' failed worst-case interval verification on resolved schematic.")
    | none =>
      shallowBoardK (placeAndRoutePcbaBoard schem) fun fb =>
        if !(checkBoardOnlyDrcBool fb) then
          .fail "DRC_CLEARANCE_COLLISION"
            "Multi-layer O(M log M) Sweep-Line IPC DRC detected a copper, mask, courtyard, or silkscreen collision."
        else if !(checkBoardOnlyLvsColoringBool fb) then
          .fail "LVS_SHORT_OR_OPEN"
            "Tag-blind 3D excised-pour Quotient-LVS detected a cross-net copper short (coloring check failed)."
        else if !(checkBoardOnlyLvsSpanningBool fb) then
          .fail "LVS_SHORT_OR_OPEN"
            "Tag-blind 3D excised-pour Quotient-LVS detected an open net or disconnected pin (spanning check failed)."
        else if !(checkExcisedGndPourConnectivityBool fb) then
          .fail "EXCISED_GND_DISCONNECTED"
            "Bottom-layer excised GND pour has a split ground island or < 400 um corridor neck to the ground spine."
        else
          match checkArbitraryCamTailDiag cat fb with
          | some detail => .fail "CAM_DFM_GATE_FAILED" detail
          | none        => .pass (emitArbitraryCircuitFoundryBundle fb)

/-- Executable arbitrary-circuit Turnkey PCBA compiler: compiles ANY dynamic catalog `cat` and ANY
    arbitrary circuit netlist `spec` into a verified 13-stream `TurnkeyFoundryBundle`. -/
def compileArbitraryCircuitWithCatalog (cat : List OrderableCotsPart)
    (spec : ArbitraryCircuitSpec) : Option TurnkeyFoundryBundle :=
  match diagnoseArbitraryCircuit cat spec with
  | .pass bundle => some bundle
  | .fail _ _    => none

/-! ## Part 4: Zero-Axiom Master Soundness, Continuous Physics & Equivalence Theorems -/

section ZeroAxiomHelpers

private theorem lookupCatalogPartBySku_mem :
    ∀ (cat : List OrderableCotsPart) (k : Nat) (p : OrderableCotsPart),
      lookupCatalogPartBySku cat k = some p → p ∈ cat
  | [], _, _, h => nomatch h
  | q :: qs, k, p, h => by
    unfold lookupCatalogPartBySku at h
    cases hEq : (q.skuIndex == k) with
    | true =>
      rw [hEq] at h
      have hpq : q = p := Option.some.inj h
      rw [← hpq]
      exact .head qs
    | false =>
      rw [hEq] at h
      exact .tail q (lookupCatalogPartBySku_mem qs k p h)

private theorem lookupCatalogPartByLcsc_mem :
    ∀ (cat : List OrderableCotsPart) (lcsc : String) (p : OrderableCotsPart),
      lookupCatalogPartByLcsc cat lcsc = some p → p ∈ cat
  | [], _, _, h => nomatch h
  | q :: qs, lcsc, p, h => by
    unfold lookupCatalogPartByLcsc at h
    cases hEq : (q.lcscPart == lcsc) with
    | true =>
      rw [hEq, if_pos rfl] at h
      have hpq : q = p := Option.some.inj h
      rw [← hpq]
      exact .head qs
    | false =>
      rw [hEq, if_neg Bool.noConfusion] at h
      exact .tail q (lookupCatalogPartByLcsc_mem qs lcsc p h)

private theorem findFirstFailingElectricalCheck_none_iff (schem : SynthesizedSchematic) :
    ∀ (chks : List ArbitraryElectricalCheck),
      findFirstFailingElectricalCheck schem chks = none ↔
      checkAllArbitraryElectricalBool schem chks = true
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | c :: rest => by
    unfold findFirstFailingElectricalCheck checkAllArbitraryElectricalBool
    dsimp only [List.all]
    cases hC : checkSingleArbitraryElectricalBool schem c with
    | false =>
      rw [if_neg Bool.noConfusion]
      exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | true =>
      rw [if_pos rfl]
      exact findFirstFailingElectricalCheck_none_iff schem rest

private theorem list_reverseAux_mem {α : Type} :
    ∀ (xs acc : List α) (x : α), x ∈ List.reverseAux xs acc → x ∈ xs ∨ x ∈ acc
  | [], _, _, h => .inr h
  | a :: rest, acc, x, h =>
    match list_reverseAux_mem rest (a :: acc) x h with
    | .inl hr => .inl (.tail a hr)
    | .inr ha =>
      match ha with
      | .head _    => .inl (.head rest)
      | .tail _ hm => .inr hm

private theorem resolveArbitraryCompsGo_sound
    (cat : List OrderableCotsPart) (declaredNetIds : List Nat) (tAmbMaxC : Nat)
    (specs : List ArbitraryCompSpec) (acc out : List SynthesizedCompInst)
    (hAcc : ∀ inst, inst ∈ acc → inst.part ∈ cat ∧ checkArbitraryCompSoaBool tAmbMaxC inst = true)
    (hOk : resolveArbitraryCompsGo cat declaredNetIds tAmbMaxC specs acc = .ok out) :
    ∀ inst, inst ∈ out → inst.part ∈ cat ∧ checkArbitraryCompSoaBool tAmbMaxC inst = true := by
  induction specs generalizing acc with
  | nil =>
    unfold resolveArbitraryCompsGo at hOk
    have hOut : acc.reverse = out := Except.ok.inj hOk
    intro inst hMem
    rw [← hOut] at hMem
    cases list_reverseAux_mem acc [] inst hMem with
    | inl hm => exact hAcc inst hm
    | inr hn => exact nomatch hn
  | cons c rest ih =>
    unfold resolveArbitraryCompsGo at hOk
    cases hLook : lookupCatalogPartByLcsc cat c.lcscPart with
    | none => rw [hLook] at hOk; exact nomatch hOk
    | some part =>
      rw [hLook] at hOk
      dsimp only at hOk
      cases hPins : checkArbitraryCompPinsBool declaredNetIds part c.pinNets with
      | false =>
        have hNT : (!false) = true := rfl
        rw [hPins, hNT, if_pos rfl] at hOk; exact nomatch hOk
      | true =>
        have hNF : (!true) = false := rfl
        rw [hPins, hNF, if_neg Bool.noConfusion] at hOk
        let inst : SynthesizedCompInst :=
          { refDes := c.refDes, part := part, vOpPeakMv := c.vOpPeakMv
            iOpPeakMa := c.iOpPeakMa, pOpPeakMw := c.pOpPeakMw, pinNets := c.pinNets }
        cases hSoa : checkArbitraryCompSoaBool tAmbMaxC inst with
        | false =>
          have hNT : (!false) = true := rfl
          rw [hSoa, hNT, if_pos rfl] at hOk; exact nomatch hOk
        | true =>
          rw [hSoa, hNF, if_neg Bool.noConfusion] at hOk
          refine ih (inst :: acc) ?_ hOk
          intro x hx
          cases hx with
          | head => exact ⟨lookupCatalogPartByLcsc_mem cat c.lcscPart part hLook, hSoa⟩
          | tail _ ht => exact hAcc x ht

private theorem resolveArbitrarySchematic_sound
    (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) (schem : SynthesizedSchematic)
    (hRes : resolveArbitrarySchematic cat spec = .ok schem) :
    validCatalogInputBool cat = true ∧
    ∀ inst, inst ∈ schem.components →
      inst.part ∈ cat ∧ checkArbitraryCompSoaBool spec.tAmbMaxC inst = true := by
  unfold resolveArbitrarySchematic at hRes
  cases hCat : validCatalogInputBool cat with
  | false =>
    have hT : (!false) = true := rfl
    rw [hCat, hT, if_pos rfl] at hRes; exact nomatch hRes
  | true =>
    have hF : (!true) = false := rfl
    rw [hCat, hF, if_neg Bool.noConfusion] at hRes
    unfold resolveArbitrarySchematicCore at hRes
    cases hEmpty : (spec.nets.isEmpty || spec.components.isEmpty) with
    | true => rw [hEmpty, if_pos rfl] at hRes; exact nomatch hRes
    | false =>
      rw [hEmpty, if_neg Bool.noConfusion] at hRes
      cases hNets : (!(allDistinctNat (spec.nets.map (·.netId))) ||
                     !(spec.nets.any (fun n => n.netId == 0)) ||
                     !(spec.nets.all (fun n => !n.netName.isEmpty))) with
      | true => rw [hNets, if_pos rfl] at hRes; exact nomatch hRes
      | false =>
        rw [hNets, if_neg Bool.noConfusion] at hRes
        cases hRef : findBadRefDesGo [] spec.components with
        | some bad => rw [hRef] at hRes; exact nomatch hRes
        | none =>
          rw [hRef] at hRes
          dsimp only at hRes
          cases hComps : resolveArbitraryCompsGo cat (spec.nets.map (·.netId)) spec.tAmbMaxC spec.components [] with
          | error e => rw [hComps] at hRes; exact nomatch hRes
          | ok resolved =>
            rw [hComps] at hRes
            dsimp only at hRes
            have hEq : schem.components = resolved := by cases hRes; rfl
            rw [hEq]
            exact ⟨rfl, resolveArbitraryCompsGo_sound cat (spec.nets.map (·.netId)) spec.tAmbMaxC
                          spec.components [] resolved (fun _ h => nomatch h) hComps⟩

private theorem checkArbitraryCompSoaBool_spec (tAmbMaxC : Nat) (inst : SynthesizedCompInst)
    (hSoa : checkArbitraryCompSoaBool tAmbMaxC inst = true) :
    inst.vOpPeakMv ≤ inst.part.vMaxMv ∧
    inst.iOpPeakMa ≤ inst.part.iMaxMa ∧
    inst.pOpPeakMw ≤ inst.part.pMaxMw ∧
    tAmbMaxC * 1000 + inst.part.rThetaJaCPerW * inst.pOpPeakMw < inst.part.tJMaxC * 1000 := by
  have hBleLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ m0 ih =>
      intro n h; cases n with
      | zero => exact nomatch h
      | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  unfold checkArbitraryCompSoaBool at hSoa
  have ⟨h14, _⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hSoa
  have ⟨h13, hTj⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h14
  have ⟨h12, hP⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h13
  have ⟨hV, hI⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  exact ⟨hBleLe _ _ hV, hBleLe _ _ hI, hBleLe _ _ hP, hBleLe _ _ hTj⟩

private theorem checkBoardPlacedBySkuKeyBool_mem_cat
    (cat : List OrderableCotsPart) (b : RoutedPcbaBoard)
    (hSku : checkBoardPlacedBySkuKeyBool cat b = true) :
    ∀ pc, pc ∈ b.placedComps → pc.compInst.part ∈ cat := by
  have hAllMem : ∀ (p : PlacedPcbaComp → Bool) (xs : List PlacedPcbaComp),
      xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro p xs
    induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a rest ih =>
      intro hAll x hx
      have ⟨ha, hr⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hAll
      cases hx with
      | head => exact ha
      | tail _ ht => exact ih hr x ht
  intro pc hMem
  have hPc := hAllMem _ b.placedComps hSku pc hMem
  dsimp only at hPc
  cases hLook : lookupCatalogPartBySku cat pc.compInst.part.skuIndex with
  | none => rw [hLook] at hPc; exact nomatch hPc
  | some found =>
    rw [hLook] at hPc
    have hEq : found = pc.compInst.part := of_decide_eq_true hPc
    rw [← hEq]
    exact lookupCatalogPartBySku_mem cat pc.compInst.part.skuIndex found hLook

private theorem checkArbitraryCamTailDiag_none_iff
    (cat : List OrderableCotsPart) (b : RoutedPcbaBoard) :
    checkArbitraryCamTailDiag cat b = none ↔
    (let cache := extractBoardFeatureBoxes b
     checkKeepoutFromCachedBoxes b cache 1000 = true ∧
     checkDrillToDrillWebClearanceBool b 500 = true ∧
     checkSmemaFiducialsFromCachedBoxes b cache = true ∧
     checkZeroAcidTrapOrthogonalTracesBool b = true ∧
     checkFastTableDivisionFreeIrDropBudgetBool b = true ∧
     checkBoardPlacedBySkuKeyBool cat b = true) := by
  unfold checkArbitraryCamTailDiag
  dsimp only
  cases hC : extractBoardFeatureBoxes b with
  | mk p a t v c =>
    dsimp only
    cases h1 : checkKeepoutFromCachedBoxes b ⟨p, a, t, v, c⟩ 1000 with
    | false =>
      exact ⟨(fun h => nomatch h), (fun ⟨ht, _⟩ => nomatch ht)⟩
    | true =>
      cases h2 : checkDrillToDrillWebClearanceBool b 500 with
      | false =>
        exact ⟨(fun h => nomatch h), (fun ⟨_, ht, _⟩ => nomatch ht)⟩
      | true =>
        cases h3 : checkSmemaFiducialsFromCachedBoxes b ⟨p, a, t, v, c⟩ with
        | false =>
          exact ⟨(fun h => nomatch h), (fun ⟨_, _, ht, _⟩ => nomatch ht)⟩
        | true =>
          cases h4 : checkZeroAcidTrapOrthogonalTracesBool b with
          | false =>
            exact ⟨(fun h => nomatch h), (fun ⟨_, _, _, ht, _⟩ => nomatch ht)⟩
          | true =>
            cases h5 : checkFastTableDivisionFreeIrDropBudgetBool b with
            | false =>
              exact ⟨(fun h => nomatch h), (fun ⟨_, _, _, _, ht, _⟩ => nomatch ht)⟩
            | true =>
              cases h6 : checkBoardPlacedBySkuKeyBool cat b with
              | false =>
                exact ⟨(fun h => nomatch h), (fun ⟨_, _, _, _, _, ht⟩ => nomatch ht)⟩
              | true =>
                exact ⟨(fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), (fun _ => rfl)⟩

end ZeroAxiomHelpers

/-- **Theorem TKP-ARB1 (`quartic2CornerKharitonovOk_sound`)**:
    Universal `[OrderedField F]` 5D continuous-interval Hurwitz stability soundness (`0` axioms):
    Whenever `quartic2CornerKharitonovOk a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi = true`,
    EVERY quartic `c4 s⁴ + c3 s³ + c2 s² + c1 s + c0` in the 5D hypercube
    `[a4Lo, a4Hi] × [a3Lo, a3Hi] × [a2Lo, a2Hi] × [a1Lo, a1Hi] × [a0Lo, a0Hi]` satisfies BOTH
    Routh–Hurwitz determinants `Δ₂ > 0` AND `Δ₃ > 0` via `routhHurwitz_quartic_2corner_kharitonov_iff`! -/
theorem quartic2CornerKharitonovOk_sound {F : Type u} [OrderedField F]
    (a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi : Nat)
    (hOk : quartic2CornerKharitonovOk a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi = true) :
    let cast := fun n : Nat => smc_natCastField (F := F) n
    ∃ (I4 I3 I2 I1 I0 : PosInterval F),
      I4.lo = cast a4Lo ∧ I4.hi = cast a4Hi ∧
      I3.lo = cast a3Lo ∧ I3.hi = cast a3Hi ∧
      I2.lo = cast a2Lo ∧ I2.hi = cast a2Hi ∧
      I1.lo = cast a1Lo ∧ I1.hi = cast a1Hi ∧
      I0.lo = cast a0Lo ∧ I0.hi = cast a0Hi ∧
      ∀ c4 c3 c2 c1 c0 : F,
        I4.mem c4 → I3.mem c3 → I2.mem c2 → I1.mem c1 → I0.mem c0 →
        (0 : F) < routhHurwitzCubicDet c4 c3 c2 c1 ∧
        (0 : F) < routhHurwitzQuarticDet c4 c3 c2 c1 c0 := by
  have hBleLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ m0 ih =>
      intro n h; cases n with
      | zero => exact nomatch h
      | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hCastAdd : ∀ a b : Nat,
      smc_natCastField (F := F) (a + b) = smc_natCastField a + smc_natCastField b := by
    intro a b; induction b with
    | zero => rw [Nat.add_zero]; change _ = _ + (0 : F); rw [add_zero]
    | succ b0 ih =>
      rw [Nat.add_succ]; change smc_natCastField (a + b0) + 1 = _ + (_ + 1); rw [ih, add_assoc]
  have hCastMul : ∀ a b : Nat,
      smc_natCastField (F := F) (a * b) = smc_natCastField a * smc_natCastField b := by
    intro a b; induction b with
    | zero => rw [Nat.mul_zero]; change (0 : F) = _ * 0; rw [mul_zero]
    | succ b0 ih =>
      rw [Nat.mul_succ, hCastAdd, ih]; change _ = _ * (_ + 1); rw [mul_add, mul_one]
  have hCastPos : ∀ n : Nat, 1 ≤ n → (0 : F) < smc_natCastField n := by
    intro n hn; cases n with
    | zero => exact nomatch hn
    | succ k =>
      clear hn; induction k with
      | zero => change (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
      | succ k0 ih => change (0 : F) < smc_natCastField (k0 + 1) + 1; exact add_pos ih OrderedField.zero_lt_one
  have hCastLe : ∀ {m n : Nat}, m ≤ n → smc_natCastField (F := F) m ≤ smc_natCastField n := by
    intro m n h
    have hAdd : ∀ (a d : Nat), smc_natCastField (F := F) a ≤ smc_natCastField (a + d) := by
      intro a d; induction d with
      | zero => rw [Nat.add_zero]; exact le_refl _
      | succ d0 ih =>
        rw [Nat.add_succ]; change _ ≤ smc_natCastField (a + d0) + 1
        have hStep : smc_natCastField (F := F) (a + d0) + 0 ≤ smc_natCastField (a + d0) + 1 :=
          hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at hStep; exact hyst_le_trans ih hStep
    rw [← _root_.AxiomaticCircuits.nat_sub_add_cancel h, Nat.add_comm]
    exact hAdd m (n - m)
  have hCastLt : ∀ {m n : Nat}, m + 1 ≤ n → smc_natCastField (F := F) m < smc_natCastField n := by
    intro m n h
    have h1 : smc_natCastField (F := F) m < smc_natCastField (m + 1) := by
      change _ < smc_natCastField m + 1
      have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (smc_natCastField (F := F) m)
      change smc_natCastField m + (0 : F) < smc_natCastField m + 1 at h0
      rw [add_zero] at h0; exact h0
    exact _root_.AxiomaticCircuits.ord_lt_of_lt_of_le h1 (hCastLe h)
  unfold quartic2CornerKharitonovOk at hOk
  have ⟨h11, hK3B⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hOk
  have ⟨h10, hK2B⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h11
  have ⟨h9, h0Le⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h10
  have ⟨h8, h0Pos⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h9
  have ⟨h7, h1Le⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h8
  have ⟨h6, h1Pos⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h7
  have ⟨h5, h2Le⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h6
  have ⟨h4, h2Pos⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h5
  have ⟨h3, h3Le⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h4
  have ⟨h2, h3Pos⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
  have ⟨h4Pos, h4Le⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
  let I4 : PosInterval F := ⟨_, _, hCastPos a4Lo (hBleLe _ _ h4Pos), hCastLe (hBleLe _ _ h4Le)⟩
  let I3 : PosInterval F := ⟨_, _, hCastPos a3Lo (hBleLe _ _ h3Pos), hCastLe (hBleLe _ _ h3Le)⟩
  let I2 : PosInterval F := ⟨_, _, hCastPos a2Lo (hBleLe _ _ h2Pos), hCastLe (hBleLe _ _ h2Le)⟩
  let I1 : PosInterval F := ⟨_, _, hCastPos a1Lo (hBleLe _ _ h1Pos), hCastLe (hBleLe _ _ h1Le)⟩
  let I0 : PosInterval F := ⟨_, _, hCastPos a0Lo (hBleLe _ _ h0Pos), hCastLe (hBleLe _ _ h0Le)⟩
  have hDetPos : ∀ (p0 p1 p2 p3 p4 : Nat),
      Nat.ble (p0 * p3 * p3 + p1 * p1 * p4 + 1) (p1 * p2 * p3) = true →
      (0 : F) < routhHurwitzQuarticDet
        (smc_natCastField p0) (smc_natCastField p1) (smc_natCastField p2)
        (smc_natCastField p3) (smc_natCastField p4) := by
    intro p0 p1 p2 p3 p4 hB
    have hLt := hCastLt (hBleLe _ _ hB)
    rw [hCastAdd, hCastMul, hCastMul, hCastMul, hCastMul,
        hCastMul, hCastMul, mul_assoc (smc_natCastField (F := F) p0)] at hLt
    unfold routhHurwitzQuarticDet
    have hSub := OrderedField.add_lt_add_left hLt
      (-(smc_natCastField (F := F) p0 * (smc_natCastField p3 * smc_natCastField p3) +
         (smc_natCastField p1 * smc_natCastField p1) * smc_natCastField p4))
    rw [neg_add_cancel, _root_.AxiomaticCircuits.shared_631_foc_neg_add,
        add_comm (-_ + -_), ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg] at hSub
    exact hSub
  have hK2 : (0 : F) < routhHurwitzQuarticDet I4.hi I3.lo I2.lo I1.hi I0.hi :=
    hDetPos a4Hi a3Lo a2Lo a1Hi a0Hi hK2B
  have hK3 : (0 : F) < routhHurwitzQuarticDet I4.hi I3.hi I2.lo I1.lo I0.hi :=
    hDetPos a4Hi a3Hi a2Lo a1Lo a0Hi hK3B
  exact ⟨I4, I3, I2, I1, I0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         (routhHurwitz_quartic_2corner_kharitonov_iff I4 I3 I2 I1 I0).2 ⟨hK2, hK3⟩⟩

/-- **Theorem TKP-ARB2 (`cubicRouthOk_sound`)**:
    Universal `[OrderedField F]` 4D continuous-interval cubic Routh–Hurwitz soundness (`0` axioms):
    Whenever `cubicRouthOk a3Hi a2Lo a1Lo a0Hi = true`, for EVERY 4D positive coefficient hypercube
    `I3 × I2 × I1 × I0` bounded by `(a3Hi, a2Lo, a1Lo, a0Hi)`, EVERY cubic `c3 s³ + c2 s² + c1 s + c0`
    inside the hypercube satisfies `Δ₂ = c2 * c1 - c3 * c0 > 0`! -/
theorem cubicRouthOk_sound {F : Type u} [OrderedField F]
    (a3Hi a2Lo a1Lo a0Hi : Nat)
    (hOk : cubicRouthOk a3Hi a2Lo a1Lo a0Hi = true) :
    ∀ (I3 I2 I1 I0 : PosInterval F),
      I3.hi ≤ smc_natCastField a3Hi →
      smc_natCastField a2Lo ≤ I2.lo →
      smc_natCastField a1Lo ≤ I1.lo →
      I0.hi ≤ smc_natCastField a0Hi →
      ∀ c3 c2 c1 c0 : F,
        I3.mem c3 → I2.mem c2 → I1.mem c1 → I0.mem c0 →
        (0 : F) < routhHurwitzCubicDet c3 c2 c1 c0 := by
  have hBleLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ m0 ih =>
      intro n h; cases n with
      | zero => exact nomatch h
      | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hCastAdd : ∀ a b : Nat,
      smc_natCastField (F := F) (a + b) = smc_natCastField a + smc_natCastField b := by
    intro a b; induction b with
    | zero => rw [Nat.add_zero]; change _ = _ + (0 : F); rw [add_zero]
    | succ b0 ih =>
      rw [Nat.add_succ]; change smc_natCastField (a + b0) + 1 = _ + (_ + 1); rw [ih, add_assoc]
  have hCastMul : ∀ a b : Nat,
      smc_natCastField (F := F) (a * b) = smc_natCastField a * smc_natCastField b := by
    intro a b; induction b with
    | zero => rw [Nat.mul_zero]; change (0 : F) = _ * 0; rw [mul_zero]
    | succ b0 ih =>
      rw [Nat.mul_succ, hCastAdd, ih]; change _ = _ * (_ + 1); rw [mul_add, mul_one]
  have hCastPos : ∀ n : Nat, 1 ≤ n → (0 : F) < smc_natCastField n := by
    intro n hn; cases n with
    | zero => exact nomatch hn
    | succ k =>
      clear hn; induction k with
      | zero => change (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
      | succ k0 ih => change (0 : F) < smc_natCastField (k0 + 1) + 1; exact add_pos ih OrderedField.zero_lt_one
  have hCastLe : ∀ {m n : Nat}, m ≤ n → smc_natCastField (F := F) m ≤ smc_natCastField n := by
    intro m n h
    have hAdd : ∀ (a d : Nat), smc_natCastField (F := F) a ≤ smc_natCastField (a + d) := by
      intro a d; induction d with
      | zero => rw [Nat.add_zero]; exact le_refl _
      | succ d0 ih =>
        rw [Nat.add_succ]; change _ ≤ smc_natCastField (a + d0) + 1
        have hStep : smc_natCastField (F := F) (a + d0) + 0 ≤ smc_natCastField (a + d0) + 1 :=
          hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at hStep; exact hyst_le_trans ih hStep
    rw [← _root_.AxiomaticCircuits.nat_sub_add_cancel h, Nat.add_comm]
    exact hAdd m (n - m)
  have hCastLt : ∀ {m n : Nat}, m + 1 ≤ n → smc_natCastField (F := F) m < smc_natCastField n := by
    intro m n h
    have h1 : smc_natCastField (F := F) m < smc_natCastField (m + 1) := by
      change _ < smc_natCastField m + 1
      have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (smc_natCastField (F := F) m)
      change smc_natCastField m + (0 : F) < smc_natCastField m + 1 at h0
      rw [add_zero] at h0; exact h0
    exact _root_.AxiomaticCircuits.ord_lt_of_lt_of_le h1 (hCastLe h)
  have hMulLe : ∀ {p q r s : F}, (0 : F) ≤ q → (0 : F) ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s :=
    fun hq hr hpq hrs => hyst_le_trans (ord_mul_le_mul_of_nonneg_right hpq hr) (radSky_mul_le_mul_of_nonneg_left hq hrs)
  unfold cubicRouthOk at hOk
  have ⟨h4, hBle⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hOk
  have ⟨h3, _⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h4
  have ⟨h2, h1P⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
  have ⟨h3P, _⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
  intro I3 I2 I1 I0 hI3 hI2 hI1 hI0
  have hLt : smc_natCastField (F := F) a3Hi * smc_natCastField a0Hi <
      smc_natCastField a2Lo * smc_natCastField a1Lo := by
    rw [← hCastMul, ← hCastMul]
    exact hCastLt (hBleLe _ _ hBle)
  have hCornerPos : (0 : F) < smc_natCastField a2Lo * smc_natCastField a1Lo -
      smc_natCastField a3Hi * smc_natCastField a0Hi := by
    have hSub := OrderedField.add_lt_add_left hLt (-(smc_natCastField (F := F) a3Hi * smc_natCastField a0Hi))
    rw [neg_add_cancel, add_comm (-_), ← sub_eq_add_neg] at hSub
    exact hSub
  have hLe12 : smc_natCastField (F := F) a2Lo * smc_natCastField a1Lo ≤ I2.lo * I1.lo :=
    hMulLe (le_of_lt I2.hPos) (le_of_lt (hCastPos a1Lo (hBleLe _ _ h1P))) hI2 hI1
  have hLe30 : I3.hi * I0.hi ≤ smc_natCastField (F := F) a3Hi * smc_natCastField a0Hi :=
    hMulLe (le_of_lt (hCastPos a3Hi (hBleLe _ _ h3P))) (le_of_lt I0.hi_pos) hI3 hI0
  have hDetCorner : (0 : F) < routhHurwitzCubicDet I3.hi I2.lo I1.lo I0.hi := by
    unfold routhHurwitzCubicDet
    exact _root_.AxiomaticCircuits.ord_lt_of_lt_of_le hCornerPos (_root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le hLe12 hLe30)
  exact (routhHurwitz_cubic_1corner_and_quartic_4corner_interval_stability I3 I2 I1 I0 I0).1.2 hDetCorner

/-- **Theorem TKP-ARB3 (`dividerRatio_check_sound`)**:
    Universal `[OrderedField F]` exact 3D saddle-corner voltage divider soundness (`0` axioms):
    Whenever `.dividerRatio lbl rTopRef rBotRef vRefMinMv vRefMaxMv vOutMinMv vOutMaxMv` passes on
    `schem`, the resolved resistors `cTop`, `cBot` satisfy
    `vOutMinMv ≤ vRef * rBot / (rTop + rBot) ≤ vOutMaxMv` across the ENTIRE 3D continuous tolerance box! -/
theorem dividerRatio_check_sound {F : Type u} [OrderedField F]
    (schem : SynthesizedSchematic) (lbl rTopRef rBotRef : String)
    (vRefMinMv vRefMaxMv vOutMinMv vOutMaxMv : Nat)
    (hOk : checkSingleArbitraryElectricalBool schem
      (.dividerRatio lbl rTopRef rBotRef vRefMinMv vRefMaxMv vOutMinMv vOutMaxMv) = true) :
    ∃ cTop cBot,
      schem.components.find? (fun c => c.refDes == rTopRef) = some cTop ∧
      schem.components.find? (fun c => c.refDes == rBotRef) = some cBot ∧
      let rTopM := resistorMilliOhm cTop.part; let tTop := cTop.part.tolPermille
      let rBotM := resistorMilliOhm cBot.part; let tBot := cBot.part.tolPermille
      ∀ vRef rTop rBot : F,
        smc_natCastField vRefMinMv ≤ vRef → vRef ≤ smc_natCastField vRefMaxMv →
        smc_natCastField (rTopM * (1000 - tTop)) ≤ rTop → rTop ≤ smc_natCastField (rTopM * (1000 + tTop)) →
        smc_natCastField (rBotM * (1000 - tBot)) ≤ rBot → rBot ≤ smc_natCastField (rBotM * (1000 + tBot)) →
        smc_natCastField vOutMinMv ≤ vRef * (rBot / (rTop + rBot)) ∧
        vRef * (rBot / (rTop + rBot)) ≤ smc_natCastField vOutMaxMv := by
  unfold checkSingleArbitraryElectricalBool at hOk
  dsimp only at hOk
  cases hT : schem.components.find? (fun c => c.refDes == rTopRef) with
  | none => rw [hT] at hOk; exact nomatch hOk
  | some cTop =>
    cases hB : schem.components.find? (fun c => c.refDes == rBotRef) with
    | none => rw [hT, hB] at hOk; exact nomatch hOk
    | some cBot =>
      rw [hT, hB] at hOk
      dsimp only at hOk
      let rTopM := resistorMilliOhm cTop.part; let tTop := cTop.part.tolPermille
      let rBotM := resistorMilliOhm cBot.part; let tBot := cBot.part.tolPermille
      cases hG : (Nat.ble 1 rTopM && Nat.ble 1 rBotM &&
                  Nat.ble (tTop + 1) 1000 && Nat.ble (tBot + 1) 1000 &&
                  Nat.ble 1 vRefMinMv && Nat.ble vRefMinMv vRefMaxMv &&
                  Nat.ble vOutMinMv vOutMaxMv) with
      | false =>
        have hNT : (!false) = true := rfl
        rw [hG, hNT, if_pos rfl] at hOk; exact nomatch hOk
      | true =>
        have hNF : (!true) = false := rfl
        rw [hG, hNF, if_neg Bool.noConfusion] at hOk
        have hBleLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
          intro m; induction m with
          | zero => intro n _; exact Nat.zero_le n
          | succ m0 ih =>
            intro n h; cases n with
            | zero => exact nomatch h
            | succ n0 => exact Nat.succ_le_succ (ih n0 h)
        have hCastAdd : ∀ a b : Nat,
            smc_natCastField (F := F) (a + b) = smc_natCastField a + smc_natCastField b := by
          intro a b; induction b with
          | zero => rw [Nat.add_zero]; change _ = _ + (0 : F); rw [add_zero]
          | succ b0 ih =>
            rw [Nat.add_succ]; change smc_natCastField (a + b0) + 1 = _ + (_ + 1); rw [ih, add_assoc]
        have hCastMul : ∀ a b : Nat,
            smc_natCastField (F := F) (a * b) = smc_natCastField a * smc_natCastField b := by
          intro a b; induction b with
          | zero => rw [Nat.mul_zero]; change (0 : F) = _ * 0; rw [mul_zero]
          | succ b0 ih =>
            rw [Nat.mul_succ, hCastAdd, ih]; change _ = _ * (_ + 1); rw [mul_add, mul_one]
        have hCastPos : ∀ n : Nat, 1 ≤ n → (0 : F) < smc_natCastField n := by
          intro n hn; cases n with
          | zero => exact nomatch hn
          | succ k =>
            clear hn; induction k with
            | zero => change (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
            | succ k0 ih => change (0 : F) < smc_natCastField (k0 + 1) + 1; exact add_pos ih OrderedField.zero_lt_one
        have hCastLe : ∀ {m n : Nat}, m ≤ n → smc_natCastField (F := F) m ≤ smc_natCastField n := by
          intro m n h
          have hAdd : ∀ (a d : Nat), smc_natCastField (F := F) a ≤ smc_natCastField (a + d) := by
            intro a d; induction d with
            | zero => rw [Nat.add_zero]; exact le_refl _
            | succ d0 ih =>
              rw [Nat.add_succ]; change _ ≤ smc_natCastField (a + d0) + 1
              have hStep : smc_natCastField (F := F) (a + d0) + 0 ≤ smc_natCastField (a + d0) + 1 :=
                hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
              rw [add_zero] at hStep; exact hyst_le_trans ih hStep
          rw [← _root_.AxiomaticCircuits.nat_sub_add_cancel h, Nat.add_comm]
          exact hAdd m (n - m)
        have hMulLe : ∀ {p q r s : F}, (0 : F) ≤ q → (0 : F) ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s :=
          fun hq hr hpq hrs => hyst_le_trans (ord_mul_le_mul_of_nonneg_right hpq hr) (radSky_mul_le_mul_of_nonneg_left hq hrs)
        have ⟨hLoB, hHiB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hOk
        have ⟨hG6, _⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG
        have ⟨hG5, _⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG6
        have ⟨hG4, hVMinP⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG5
        have ⟨hG3, hTB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG4
        have ⟨hG2, hTT⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG3
        have ⟨hRT, hRB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG2
        have hSubPos : ∀ t : Nat, t + 1 ≤ 1000 → 1 ≤ 1000 - t := by
          intro t ht
          have hS : ∀ a b : Nat, b < a → 0 < a - b := by
            intro a; induction a with
            | zero => intro _ h; exact nomatch h
            | succ a0 iha =>
              intro b hb
              cases b with
              | zero => exact Nat.zero_lt_succ a0
              | succ b0 => rw [Nat.succ_sub_succ_eq_sub a0 b0]; exact iha b0 (Nat.lt_of_succ_lt_succ hb)
          exact hS 1000 t ht
        have hRTopLoP : 1 ≤ rTopM * (1000 - tTop) :=
          Nat.mul_pos (hBleLe _ _ hRT) (hSubPos tTop (hBleLe _ _ hTT))
        have hRBotLoP : 1 ≤ rBotM * (1000 - tBot) :=
          Nat.mul_pos (hBleLe _ _ hRB) (hSubPos tBot (hBleLe _ _ hTB))
        refine ⟨cTop, cBot, rfl, rfl, ?_⟩
        dsimp only
        intro vRef rTop rBot hVLo hVHi hTLo hTHi hBLo hBHi
        have hRTopPos : (0 : F) < rTop := _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (hCastPos _ hRTopLoP) hTLo
        have hRBotPos : (0 : F) < rBot := _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (hCastPos _ hRBotLoP) hBLo
        have hSumPos : (0 : F) < rTop + rBot := add_pos hRTopPos hRBotPos
        have hVRefPos : (0 : F) < vRef := _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (hCastPos _ (hBleLe _ _ hVMinP)) hVLo
        have hLoNat : smc_natCastField (F := F) vOutMinMv *
            (smc_natCastField (rTopM * (1000 + tTop)) + smc_natCastField (rBotM * (1000 - tBot))) ≤
            smc_natCastField vRefMinMv * smc_natCastField (rBotM * (1000 - tBot)) := by
          rw [← hCastAdd, ← hCastMul, ← hCastMul]
          exact hCastLe (hBleLe _ _ hLoB)
        have hHiNat : smc_natCastField (F := F) vRefMaxMv * smc_natCastField (rBotM * (1000 + tBot)) ≤
            smc_natCastField vOutMaxMv *
            (smc_natCastField (rTopM * (1000 - tTop)) + smc_natCastField (rBotM * (1000 + tBot))) := by
          rw [← hCastAdd, ← hCastMul, ← hCastMul]
          exact hCastLe (hBleLe _ _ hHiB)
        have hSaddleLo : smc_natCastField (F := F) (rBotM * (1000 - tBot)) * (rTop + rBot) ≤
            rBot * (smc_natCastField (rTopM * (1000 + tTop)) + smc_natCastField (rBotM * (1000 - tBot))) := by
          rw [mul_add, mul_add]
          have hCross : smc_natCastField (F := F) (rBotM * (1000 - tBot)) * rTop ≤
              rBot * smc_natCastField (rTopM * (1000 + tTop)) :=
            hMulLe (le_of_lt hRBotPos) (le_of_lt hRTopPos) hBLo hTHi
          rw [mul_comm (smc_natCastField (rBotM * (1000 - tBot))) rBot]
          exact hyst_add_le_add hCross (le_refl _)
        have hSaddleHi : rBot * (smc_natCastField (rTopM * (1000 - tTop)) + smc_natCastField (rBotM * (1000 + tBot))) ≤
            smc_natCastField (F := F) (rBotM * (1000 + tBot)) * (rTop + rBot) := by
          rw [mul_add, mul_add]
          have hCross : rBot * smc_natCastField (F := F) (rTopM * (1000 - tTop)) ≤
              smc_natCastField (rBotM * (1000 + tBot)) * rTop :=
            hMulLe (le_of_lt (hCastPos _ (Nat.le_trans hRBotLoP (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))))))
              (le_of_lt (hCastPos _ hRTopLoP)) hBHi hTLo
          rw [mul_comm rBot (smc_natCastField (rBotM * (1000 + tBot)))]
          exact hyst_add_le_add hCross (le_refl _)
        have hDLoPos : (0 : F) < smc_natCastField (rTopM * (1000 + tTop)) + smc_natCastField (rBotM * (1000 - tBot)) :=
          add_pos (hCastPos _ (Nat.le_trans hRTopLoP (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)))))
                  (hCastPos _ hRBotLoP)
        have hDHiPos : (0 : F) < smc_natCastField (rTopM * (1000 - tTop)) + smc_natCastField (rBotM * (1000 + tBot)) :=
          add_pos (hCastPos _ hRTopLoP)
                  (hCastPos _ (Nat.le_trans hRBotLoP (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)))))
        have hFracLo : smc_natCastField (F := F) (rBotM * (1000 - tBot)) /
            (smc_natCastField (rTopM * (1000 + tTop)) + smc_natCastField (rBotM * (1000 - tBot))) ≤
            rBot / (rTop + rBot) := by
          have hM1 := ord_mul_le_mul_of_nonneg_right hSaddleLo (le_of_lt (inv_pos hSumPos))
          rw [mul_assoc, mul_inv_cancel (ne_of_gt hSumPos), mul_one] at hM1
          have hM2 := ord_mul_le_mul_of_nonneg_right hM1 (le_of_lt (inv_pos hDLoPos))
          rw [← div_eq_mul_inv, mul_assoc rBot, mul_comm (_ + _) (inv (rTop + rBot)),
              ← mul_assoc rBot (inv (rTop + rBot)), mul_assoc (rBot * inv (rTop + rBot)),
              mul_inv_cancel (ne_of_gt hDLoPos), mul_one, ← div_eq_mul_inv] at hM2
          exact hM2
        have hFracHi : rBot / (rTop + rBot) ≤
            smc_natCastField (F := F) (rBotM * (1000 + tBot)) /
            (smc_natCastField (rTopM * (1000 - tTop)) + smc_natCastField (rBotM * (1000 + tBot))) := by
          have hM1 := ord_mul_le_mul_of_nonneg_right hSaddleHi (le_of_lt (inv_pos hDHiPos))
          rw [mul_assoc rBot, mul_inv_cancel (ne_of_gt hDHiPos), mul_one] at hM1
          have hM2 := ord_mul_le_mul_of_nonneg_right hM1 (le_of_lt (inv_pos hSumPos))
          rw [← div_eq_mul_inv, mul_assoc (smc_natCastField (rBotM * (1000 + tBot))),
              mul_comm (rTop + rBot) (inv _),
              ← mul_assoc (smc_natCastField (rBotM * (1000 + tBot))) (inv _),
              mul_assoc (smc_natCastField (rBotM * (1000 + tBot)) * inv _),
              mul_inv_cancel (ne_of_gt hSumPos), mul_one, ← div_eq_mul_inv] at hM2
          exact hM2
        constructor
        · have h1 := ord_mul_le_mul_of_nonneg_right hLoNat (le_of_lt (inv_pos hDLoPos))
          rw [mul_assoc, mul_inv_cancel (ne_of_gt hDLoPos), mul_one, mul_assoc, ← div_eq_mul_inv] at h1
          have hPosFracLo : (0 : F) ≤ smc_natCastField (F := F) (rBotM * (1000 - tBot)) /
              (smc_natCastField (rTopM * (1000 + tTop)) + smc_natCastField (rBotM * (1000 - tBot))) := by
            rw [div_eq_mul_inv]
            exact le_of_lt (OrderedField.mul_pos (hCastPos _ hRBotLoP) (inv_pos hDLoPos))
          have h2 := hMulLe (le_of_lt hVRefPos) hPosFracLo hVLo hFracLo
          exact hyst_le_trans h1 h2
        · have h1 := ord_mul_le_mul_of_nonneg_right hHiNat (le_of_lt (inv_pos hDHiPos))
          rw [mul_assoc (smc_natCastField vOutMaxMv), mul_inv_cancel (ne_of_gt hDHiPos), mul_one,
              mul_assoc (smc_natCastField vRefMaxMv), ← div_eq_mul_inv] at h1
          have hPosFrac : (0 : F) ≤ rBot / (rTop + rBot) := by
            rw [div_eq_mul_inv]
            exact le_of_lt (OrderedField.mul_pos hRBotPos (inv_pos hSumPos))
          have h2 := hMulLe (le_of_lt (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le hVRefPos hVHi)) hPosFrac hVHi hFracHi
          exact hyst_le_trans h2 h1

/-- **Theorem TKP-ARB4 (`rcCutoffBand_check_sound`)**:
    Universal `[OrderedField F]` exact interval `1/(2πRC)` cutoff band soundness (`0` axioms):
    Whenever `.rcCutoffBand lbl rRef cRef fMinHz fMaxHz` passes on `schem`, for EVERY continuous
    `twoPi ∈ [6283/1000, 6284/1000]`, EVERY resistor `R` in `[rLo, rHi]` (scaled `10⁻⁶ Ω`), and
    EVERY DC-bias-derated capacitor `C` in `[cLo, cHi]` (scaled `10⁻¹⁵ F`), the physical cutoff
    frequency `f_c = 10²⁴ / (twoPi1000 * R_scaled * C_scaled)` lies inside `[fMinHz, fMaxHz]`! -/
theorem rcCutoffBand_check_sound {F : Type u} [OrderedField F]
    (schem : SynthesizedSchematic) (lbl rRef cRef : String) (fMinHz fMaxHz : Nat)
    (hOk : checkSingleArbitraryElectricalBool schem (.rcCutoffBand lbl rRef cRef fMinHz fMaxHz) = true) :
    ∃ cR cC,
      schem.components.find? (fun c => c.refDes == rRef) = some cR ∧
      schem.components.find? (fun c => c.refDes == cRef) = some cC ∧
      let rM := resistorMilliOhm cR.part; let tolR := cR.part.tolPermille
      let cPf := effectiveCapacitancePf cC.part cC.vOpPeakMv; let tolC := cC.part.tolPermille
      ∀ twoPi1000 rS cS : F,
        smc_natCastField 6283 ≤ twoPi1000 → twoPi1000 ≤ smc_natCastField 6284 →
        smc_natCastField (rM * (1000 - tolR)) ≤ rS → rS ≤ smc_natCastField (rM * (1000 + tolR)) →
        smc_natCastField (cPf * (1000 - tolC)) ≤ cS → cS ≤ smc_natCastField (cPf * (1000 + tolC)) →
        smc_natCastField fMinHz * (twoPi1000 * rS * cS) ≤ smc_natCastField 1000000000000000000000000 ∧
        smc_natCastField 1000000000000000000000000 ≤ smc_natCastField fMaxHz * (twoPi1000 * rS * cS) := by
  unfold checkSingleArbitraryElectricalBool at hOk
  dsimp only at hOk
  cases hR : schem.components.find? (fun c => c.refDes == rRef) with
  | none => rw [hR] at hOk; exact nomatch hOk
  | some cR =>
    cases hC : schem.components.find? (fun c => c.refDes == cRef) with
    | none => rw [hR, hC] at hOk; exact nomatch hOk
    | some cC =>
      rw [hR, hC] at hOk
      dsimp only at hOk
      let rM := resistorMilliOhm cR.part; let tolR := cR.part.tolPermille
      let cPf := effectiveCapacitancePf cC.part cC.vOpPeakMv; let tolC := cC.part.tolPermille
      cases hG : (Nat.ble 1 rM && Nat.ble 1 cPf &&
                  Nat.ble (tolR + 1) 1000 && Nat.ble (tolC + 1) 1000 &&
                  Nat.ble 1 fMinHz && Nat.ble fMinHz fMaxHz) with
      | false =>
        have hNT : (!false) = true := rfl
        rw [hG, hNT, if_pos rfl] at hOk; exact nomatch hOk
      | true =>
        have hNF : (!true) = false := rfl
        rw [hG, hNF, if_neg Bool.noConfusion] at hOk
        have hBleLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
          intro m; induction m with
          | zero => intro n _; exact Nat.zero_le n
          | succ m0 ih =>
            intro n h; cases n with
            | zero => exact nomatch h
            | succ n0 => exact Nat.succ_le_succ (ih n0 h)
        have hCastAdd : ∀ a b : Nat,
            smc_natCastField (F := F) (a + b) = smc_natCastField a + smc_natCastField b := by
          intro a b; induction b with
          | zero => rw [Nat.add_zero]; change _ = _ + (0 : F); rw [add_zero]
          | succ b0 ih =>
            rw [Nat.add_succ]; change smc_natCastField (a + b0) + 1 = _ + (_ + 1); rw [ih, add_assoc]
        have hCastMul : ∀ a b : Nat,
            smc_natCastField (F := F) (a * b) = smc_natCastField a * smc_natCastField b := by
          intro a b; induction b with
          | zero => rw [Nat.mul_zero]; change (0 : F) = _ * 0; rw [mul_zero]
          | succ b0 ih =>
            rw [Nat.mul_succ, hCastAdd, ih]; change _ = _ * (_ + 1); rw [mul_add, mul_one]
        have hCastPos : ∀ n : Nat, 1 ≤ n → (0 : F) < smc_natCastField n := by
          intro n hn; cases n with
          | zero => exact nomatch hn
          | succ k =>
            clear hn; induction k with
            | zero => change (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
            | succ k0 ih => change (0 : F) < smc_natCastField (k0 + 1) + 1; exact add_pos ih OrderedField.zero_lt_one
        have hCastLe : ∀ {m n : Nat}, m ≤ n → smc_natCastField (F := F) m ≤ smc_natCastField n := by
          intro m n h
          have hAdd : ∀ (a d : Nat), smc_natCastField (F := F) a ≤ smc_natCastField (a + d) := by
            intro a d; induction d with
            | zero => rw [Nat.add_zero]; exact le_refl _
            | succ d0 ih =>
              rw [Nat.add_succ]; change _ ≤ smc_natCastField (a + d0) + 1
              have hStep : smc_natCastField (F := F) (a + d0) + 0 ≤ smc_natCastField (a + d0) + 1 :=
                hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
              rw [add_zero] at hStep; exact hyst_le_trans ih hStep
          rw [← _root_.AxiomaticCircuits.nat_sub_add_cancel h, Nat.add_comm]
          exact hAdd m (n - m)
        have hMulLe : ∀ {p q r s : F}, (0 : F) ≤ q → (0 : F) ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s :=
          fun hq hr hpq hrs => hyst_le_trans (ord_mul_le_mul_of_nonneg_right hpq hr) (radSky_mul_le_mul_of_nonneg_left hq hrs)
        have ⟨hLoB, hHiB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hOk
        have ⟨hG5, hFLe⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG
        have ⟨hG4, hFMinP⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG5
        have ⟨hG3, hTC⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG4
        have ⟨hG2, hTR⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG3
        have ⟨hRM, hCPf⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hG2
        have hSubPos : ∀ t : Nat, t + 1 ≤ 1000 → 1 ≤ 1000 - t := by
          intro t ht
          have hS : ∀ a b : Nat, b < a → 0 < a - b := by
            intro a; induction a with
            | zero => intro _ h; exact nomatch h
            | succ a0 iha => intro b hb; cases b with | zero => exact Nat.zero_lt_succ a0 | succ b0 => rw [Nat.succ_sub_succ_eq_sub a0 b0]; exact iha b0 (Nat.lt_of_succ_lt_succ hb)
          exact hS 1000 t ht
        have hRLoP : 1 ≤ rM * (1000 - tolR) := Nat.mul_pos (hBleLe _ _ hRM) (hSubPos tolR (hBleLe _ _ hTR))
        have hCLoP : 1 ≤ cPf * (1000 - tolC) := Nat.mul_pos (hBleLe _ _ hCPf) (hSubPos tolC (hBleLe _ _ hTC))
        refine ⟨cR, cC, rfl, rfl, ?_⟩
        dsimp only
        intro twoPi1000 rS cS hPiLo hPiHi hRLo hRHi hCLo hCHi
        have hPiPos : (0 : F) < twoPi1000 := _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (hCastPos 6283 (by decide)) hPiLo
        have hRPos : (0 : F) < rS := _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (hCastPos _ hRLoP) hRLo
        have hCPos : (0 : F) < cS := _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (hCastPos _ hCLoP) hCLo
        have hPiRHi : twoPi1000 * rS ≤ smc_natCastField 6284 * smc_natCastField (rM * (1000 + tolR)) :=
          hMulLe (le_of_lt (hCastPos 6284 (by decide))) (le_of_lt hRPos) hPiHi hRHi
        have hPiRCHi : twoPi1000 * rS * cS ≤
            smc_natCastField 6284 * smc_natCastField (rM * (1000 + tolR)) * smc_natCastField (cPf * (1000 + tolC)) :=
          hMulLe
            (le_of_lt (OrderedField.mul_pos (hCastPos 6284 (by decide))
              (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le hRPos hRHi)))
            (le_of_lt hCPos) hPiRHi hCHi
        have hPiRLo : smc_natCastField (F := F) 6283 * smc_natCastField (rM * (1000 - tolR)) ≤ twoPi1000 * rS :=
          hMulLe (le_of_lt hPiPos) (le_of_lt (hCastPos _ hRLoP)) hPiLo hRLo
        have hPiRCLo : smc_natCastField (F := F) 6283 * smc_natCastField (rM * (1000 - tolR)) *
            smc_natCastField (cPf * (1000 - tolC)) ≤ twoPi1000 * rS * cS :=
          hMulLe (le_of_lt (OrderedField.mul_pos hPiPos hRPos))
            (le_of_lt (hCastPos _ hCLoP)) hPiRLo hCLo
        have hLoF : smc_natCastField (F := F) fMinHz *
            (smc_natCastField 6284 * smc_natCastField (rM * (1000 + tolR)) * smc_natCastField (cPf * (1000 + tolC))) ≤
            smc_natCastField 1000000000000000000000000 := by
          rw [← mul_assoc, ← mul_assoc, ← hCastMul, ← hCastMul, ← hCastMul]
          exact hCastLe (hBleLe _ _ hLoB)
        have hHiF : smc_natCastField (F := F) 1000000000000000000000000 ≤
            smc_natCastField fMaxHz *
            (smc_natCastField 6283 * smc_natCastField (rM * (1000 - tolR)) * smc_natCastField (cPf * (1000 - tolC))) := by
          rw [← mul_assoc, ← mul_assoc, ← hCastMul, ← hCastMul, ← hCastMul]
          exact hCastLe (hBleLe _ _ hHiB)
        have hFMaxP : 1 ≤ fMaxHz := Nat.le_trans (hBleLe _ _ hFMinP) (hBleLe _ _ hFLe)
        exact ⟨hyst_le_trans (radSky_mul_le_mul_of_nonneg_left (le_of_lt (hCastPos _ (hBleLe _ _ hFMinP))) hPiRCHi) hLoF,
               hyst_le_trans hHiF (radSky_mul_le_mul_of_nonneg_left (le_of_lt (hCastPos _ hFMaxP)) hPiRCLo)⟩

/-- **Theorem TKP-ARB5 (`emitArbitraryCircuitFoundryBundle_coherence`)**:
    13-stream PCB–BOM–CPL–SPICE AST pushout bijection + Ucamco `%`-free Gerber X2 `G04` headers +
    universal `%FSLAX46Y46*%` coordinate round-trip for `emitArbitraryCircuitFoundryBundle` (`0` axioms). -/
theorem emitArbitraryCircuitFoundryBundle_coherence (b : RoutedPcbaBoard) :
    let bundle := emitArbitraryCircuitFoundryBundle b
    bundle.routedBoard = b ∧
    bundle.bomDesignatorList = b.placedComps.map (·.compInst.refDes) ∧
    bundle.spiceElementRefList = bundle.bomDesignatorList ∧
    bundle.cplDesignatorList =
      (b.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
    bundle.allOutputFiles.length = 13 ∧
    allGerberLayerComments.all (fun c =>
      strHasNoPercent ("G04 " ++ c ++ " (Generated by FieldLean Zero-Axiom Turnkey PCBA Compiler)*")) = true ∧
    (∀ x : Int, parseGerberFs46Coord (emitGerberFs46Coord x) = some x) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   gerber_x2_all_g04_headers_ucamco_percent_free,
   parseGerberFs46Coord_emitGerberFs46Coord_roundtrip⟩

/-- **Theorem TKP-ARB6 (`diagnoseArbitraryCircuit_iff_compile`)**:
    Exact logical equivalence between structured diagnostic acceptance and executable compilation
    for EVERY catalog `cat`, EVERY arbitrary circuit `spec`, and EVERY bundle `b` (`0` axioms). -/
theorem diagnoseArbitraryCircuit_iff_compile
    (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) (b : TurnkeyFoundryBundle) :
    (diagnoseArbitraryCircuit cat spec = .pass b) ↔
    (compileArbitraryCircuitWithCatalog cat spec = some b) := by
  unfold compileArbitraryCircuitWithCatalog
  cases diagnoseArbitraryCircuit cat spec with
  | pass b0 =>
    exact ⟨fun h => congrArg Option.some (DiagnosticVerdict.pass.inj h),
           fun h => congrArg DiagnosticVerdict.pass (Option.some.inj h)⟩
  | fail _ _ =>
    exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

/-- **Master Theorem TKP-ARB7 (`compileArbitraryCircuitWithCatalog_sound`)**:
    Zero-Axiom End-to-End Soundness of the General Arbitrary-Circuit Turnkey PCBA Compiler (`0` axioms):
    For **EVERY** dynamic catalog `cat`, **EVERY** arbitrary circuit `spec`, **EVERY** emitted
    `bundle`, and **EVERY** `[OrderedField F]`, whenever
    `compileArbitraryCircuitWithCatalog cat spec = some bundle`:
    1. **Structural Catalog Provenance:** Every placed component's `part ∈ cat` (and every schematic
       component's `part ∈ cat`),
    2. **Electrical & Electro-Thermal SOA:** Every component satisfies `vOp ≤ vMax ∧ iOp ≤ iMax ∧
       pOp ≤ pMax ∧ tAmbMaxC * 1000 + rThetaJa * pOp < tJMax * 1000`,
    3. **Multi-Layer `O(M log M)` IPC DRC + 7-Gate Industry Signoff:**
       `checkMultiLayerCopperDrcBool bundle.routedBoard = true ∧ checkIndustryAboveAndBeyondSignoffBool bundle.routedBoard = true`,
    4. **Tag-Blind 3D Excised-Pour Quotient-LVS + Pin-Partition LVS:**
       `checkBoardBlindLvsColoringBool = true ∧ checkBoardBlindLvsSpanningBool = true ∧
        checkBlindPinPartitionLvsBool = true` (via `certifiedBoardBlindLvsSplit_implies_pinPartitionLvs`),
    5. **Low-`Z` Excised-Pour Ground Corridor Connectivity:**
       `checkExcisedGndPourConnectivityBool bundle.routedBoard = true`,
    6. **Universal `[OrderedField F]` Stability Certificates:**
       Every `.quarticKharitonov` check implies universal 5D continuous-interval Hurwitz stability
       (`Δ₂ > 0 ∧ Δ₃ > 0` via `routhHurwitz_quartic_2corner_kharitonov_iff`) AND every `.cubicRouth`
       check implies universal 4D continuous-interval cubic Routh stability (`Δ₂ > 0`),
    7. **Foundry CAM Fidelity:** Exact `%`-free Gerber X2 `G04` headers, universal `%FSLAX46Y46*%`
       coordinate round-trip on all of `Int`, SMD-only CPL bijection, and 13-stream AST coherence! -/
theorem compileArbitraryCircuitWithCatalog_sound {F : Type u} [OrderedField F]
    (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) (bundle : TurnkeyFoundryBundle)
    (hCompile : compileArbitraryCircuitWithCatalog cat spec = some bundle) :
    (∀ pc, pc ∈ bundle.routedBoard.placedComps → pc.compInst.part ∈ cat) ∧
    (∀ inst, inst ∈ bundle.routedBoard.schem.components →
      inst.part ∈ cat ∧
      inst.vOpPeakMv ≤ inst.part.vMaxMv ∧
      inst.iOpPeakMa ≤ inst.part.iMaxMa ∧
      inst.pOpPeakMw ≤ inst.part.pMaxMw ∧
      spec.tAmbMaxC * 1000 + inst.part.rThetaJaCPerW * inst.pOpPeakMw < inst.part.tJMaxC * 1000) ∧
    (checkMultiLayerCopperDrcBool bundle.routedBoard = true ∧
     checkIndustryAboveAndBeyondSignoffBool bundle.routedBoard = true) ∧
    (checkBoardBlindLvsColoringBool bundle.routedBoard = true ∧
     checkBoardBlindLvsSpanningBool bundle.routedBoard = true ∧
     checkBlindPinPartitionLvsBool (boardBlindCuPrims bundle.routedBoard)
       (bundle.routedBoard.schem.nets.map (·.netId)) (boardPinNetPairs bundle.routedBoard) = true) ∧
    (checkExcisedGndPourConnectivityBool bundle.routedBoard = true) ∧
    ((∀ lbl a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi,
        ArbitraryElectricalCheck.quarticKharitonov lbl a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi
          ∈ spec.electricalChecks →
        let cast := fun n : Nat => smc_natCastField (F := F) n
        ∃ (I4 I3 I2 I1 I0 : PosInterval F),
          I4.lo = cast a4Lo ∧ I4.hi = cast a4Hi ∧
          I3.lo = cast a3Lo ∧ I3.hi = cast a3Hi ∧
          I2.lo = cast a2Lo ∧ I2.hi = cast a2Hi ∧
          I1.lo = cast a1Lo ∧ I1.hi = cast a1Hi ∧
          I0.lo = cast a0Lo ∧ I0.hi = cast a0Hi ∧
          ∀ c4 c3 c2 c1 c0 : F,
            I4.mem c4 → I3.mem c3 → I2.mem c2 → I1.mem c1 → I0.mem c0 →
            (0 : F) < routhHurwitzCubicDet c4 c3 c2 c1 ∧
            (0 : F) < routhHurwitzQuarticDet c4 c3 c2 c1 c0) ∧
     (∀ lbl a3Hi a2Lo a1Lo a0Hi,
        ArbitraryElectricalCheck.cubicRouth lbl a3Hi a2Lo a1Lo a0Hi ∈ spec.electricalChecks →
        ∀ (I3 I2 I1 I0 : PosInterval F),
          I3.hi ≤ smc_natCastField a3Hi →
          smc_natCastField a2Lo ≤ I2.lo →
          smc_natCastField a1Lo ≤ I1.lo →
          I0.hi ≤ smc_natCastField a0Hi →
          ∀ c3 c2 c1 c0 : F,
            I3.mem c3 → I2.mem c2 → I1.mem c1 → I0.mem c0 →
            (0 : F) < routhHurwitzCubicDet c3 c2 c1 c0)) ∧
    (allGerberLayerComments.all (fun c =>
        strHasNoPercent ("G04 " ++ c ++ " (Generated by FieldLean Zero-Axiom Turnkey PCBA Compiler)*")) = true ∧
     (∀ x : Int, parseGerberFs46Coord (emitGerberFs46Coord x) = some x) ∧
     bundle.bomDesignatorList = bundle.routedBoard.placedComps.map (·.compInst.refDes) ∧
     bundle.spiceElementRefList = bundle.bomDesignatorList ∧
     bundle.cplDesignatorList =
       (bundle.routedBoard.placedComps.filter
         (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
     bundle.allOutputFiles.length = 13) := by
  have hDiag : diagnoseArbitraryCircuit cat spec = .pass bundle :=
    (diagnoseArbitraryCircuit_iff_compile cat spec bundle).2 hCompile
  unfold diagnoseArbitraryCircuit at hDiag
  cases hRes : resolveArbitrarySchematic cat spec with
  | fail g d => rw [hRes] at hDiag; exact nomatch hDiag
  | ok schem =>
    rw [hRes] at hDiag
    dsimp only at hDiag
    cases hElecFail : findFirstFailingElectricalCheck schem spec.electricalChecks with
    | some bad => rw [hElecFail] at hDiag; exact nomatch hDiag
    | none =>
      rw [hElecFail] at hDiag
      dsimp only at hDiag
      rw [shallowBoardK_eq] at hDiag
      let board := placeAndRoutePcbaBoard schem
      change (if !(checkBoardOnlyDrcBool board) then _
              else if !(checkBoardOnlyLvsColoringBool board) then _
              else if !(checkBoardOnlyLvsSpanningBool board) then _
              else if !(checkExcisedGndPourConnectivityBool board) then _
              else match checkArbitraryCamTailDiag cat board with
                   | some _ => _
                   | none   => DiagnosticVerdict.pass (emitArbitraryCircuitFoundryBundle board)) =
        DiagnosticVerdict.pass bundle at hDiag
      cases hDrc : checkBoardOnlyDrcBool board with
      | false =>
        have hT : (!false) = true := rfl
        rw [hDrc, hT, if_pos rfl] at hDiag; exact nomatch hDiag
      | true =>
        have hF : (!true) = false := rfl
        rw [hDrc, hF, if_neg Bool.noConfusion] at hDiag
        cases hCol : checkBoardOnlyLvsColoringBool board with
        | false =>
          have hT : (!false) = true := rfl
          rw [hCol, hT, if_pos rfl] at hDiag; exact nomatch hDiag
        | true =>
          rw [hCol, hF, if_neg Bool.noConfusion] at hDiag
          cases hSpan : checkBoardOnlyLvsSpanningBool board with
          | false =>
            have hT : (!false) = true := rfl
            rw [hSpan, hT, if_pos rfl] at hDiag; exact nomatch hDiag
          | true =>
            rw [hSpan, hF, if_neg Bool.noConfusion] at hDiag
            cases hGnd : checkExcisedGndPourConnectivityBool board with
            | false =>
              have hT : (!false) = true := rfl
              rw [hGnd, hT, if_pos rfl] at hDiag; exact nomatch hDiag
            | true =>
              rw [hGnd, hF, if_neg Bool.noConfusion] at hDiag
              cases hTail : checkArbitraryCamTailDiag cat board with
              | some detail => rw [hTail] at hDiag; exact nomatch hDiag
              | none =>
                rw [hTail] at hDiag
                have hBundleEq : emitArbitraryCircuitFoundryBundle board = bundle :=
                  DiagnosticVerdict.pass.inj hDiag
                rw [← hBundleEq]
                have hCoh := emitArbitraryCircuitFoundryBundle_coherence board
                have hBoardEq : (emitArbitraryCircuitFoundryBundle board).routedBoard = board := rfl
                rw [hBoardEq]
                have ⟨_, hSchemComps⟩ := resolveArbitrarySchematic_sound cat spec schem hRes
                have ⟨hKeepC, hDrill, hFidC, hAcid, hIrC, hSku⟩ :=
                  (checkArbitraryCamTailDiag_none_iff cat board).1 hTail
                have hLvsPin := certifiedBoardBlindLvsSplit_implies_pinPartitionLvs board hCol hSpan
                have hKeep : checkBoardEdgeCopperKeepoutBool board 1000 = true := by
                  rw [← cachedBoardFeatureBoxes_keepout_eq board 1000]; exact hKeepC
                have hFid : checkSmemaOpticalFiducialsBool board = true := by
                  rw [← cachedBoardFeatureBoxes_smemaFiducials_eq board]; exact hFidC
                have hIr := fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget board hIrC
                have hSignoff : checkIndustryAboveAndBeyondSignoffBool board = true := by
                  unfold checkBoardOnlyDrcBool at hDrc
                  unfold checkIndustryAboveAndBeyondSignoffBool
                  rw [strictRoutedBoardK_eq, hDrc, hLvsPin, hKeep, hDrill, hFid, hAcid, hIr]
                  rfl
                have hElecAll : checkAllArbitraryElectricalBool schem spec.electricalChecks = true :=
                  (findFirstFailingElectricalCheck_none_iff schem spec.electricalChecks).1 hElecFail
                have hAllChk : ∀ (xs : List ArbitraryElectricalCheck),
                    xs.all (checkSingleArbitraryElectricalBool schem) = true →
                    ∀ x, x ∈ xs → checkSingleArbitraryElectricalBool schem x = true := by
                  intro xs; induction xs with
                  | nil => intro _ _ h; exact nomatch h
                  | cons a rest ih =>
                    intro hA x hx
                    have ⟨ha, hr⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hA
                    cases hx with | head => exact ha | tail _ ht => exact ih hr x ht
                refine ⟨checkBoardPlacedBySkuKeyBool_mem_cat cat board hSku, ?_, ⟨hDrc, hSignoff⟩,
                        ⟨hCol, hSpan, hLvsPin⟩, hGnd, ⟨?_, ?_⟩,
                        ⟨hCoh.2.2.2.2.2.1, hCoh.2.2.2.2.2.2, hCoh.2.1, hCoh.2.2.1, hCoh.2.2.2.1, hCoh.2.2.2.2.1⟩⟩
                · intro inst hInstMem
                  rw [placeAndRoutePcbaBoard_schem schem] at hInstMem
                  have ⟨hPartCat, hSoaB⟩ := hSchemComps inst hInstMem
                  have ⟨hV, hI, hP, hTj⟩ := checkArbitraryCompSoaBool_spec spec.tAmbMaxC inst hSoaB
                  exact ⟨hPartCat, hV, hI, hP, hTj⟩
                · intro lbl a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi hChkMem
                  have hChkOk := hAllChk spec.electricalChecks hElecAll _ hChkMem
                  exact quartic2CornerKharitonovOk_sound a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi hChkOk
                · intro lbl a3Hi a2Lo a1Lo a0Hi hChkMem
                  have hChkOk := hAllChk spec.electricalChecks hElecAll _ hChkMem
                  exact cubicRouthOk_sound a3Hi a2Lo a1Lo a0Hi hChkOk

/-- **Split Four-Way Ultra-Low-Heartbeat Arbitrary-Circuit Certification Theorem (`0` axioms)**:
    Combines `resolveArbitrarySchematic`, `checkAllArbitraryElectricalBool`, and 4 independent
    low-heartbeat board certificates (`checkSplitDrcOnlyBool`, `checkSplitLvsColoringBool`,
    `checkSplitLvsSpanningBool`, `checkArbitrarySplitTailBool`) to certify end-to-end compilation
    and EVERY physical gate without exceeding default kernel heartbeats (`0 maxHeartbeats`). -/
theorem arbitraryCircuit_fourWay_certifies_compile
    (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) (schem : SynthesizedSchematic)
    (hRes : resolveArbitrarySchematic cat spec = .ok schem)
    (hElec : checkAllArbitraryElectricalBool schem spec.electricalChecks = true)
    (hDrc : checkSplitDrcOnlyBool schem = true)
    (hLvsCol : checkSplitLvsColoringBool schem = true)
    (hLvsSpan : checkSplitLvsSpanningBool schem = true)
    (hTail : checkArbitrarySplitTailBool cat schem = true) :
    (compileArbitraryCircuitWithCatalog cat spec).isSome = true ∧
    checkBoardOnlyDrcBool (placeAndRoutePcbaBoard schem) = true ∧
    checkBoardOnlyLvsColoringBool (placeAndRoutePcbaBoard schem) = true ∧
    checkBoardOnlyLvsSpanningBool (placeAndRoutePcbaBoard schem) = true ∧
    checkExcisedGndPourConnectivityBool (placeAndRoutePcbaBoard schem) = true := by
  unfold checkSplitDrcOnlyBool at hDrc; rw [strictSchemK_eq, shallowBoardK_eq] at hDrc
  unfold checkSplitLvsColoringBool at hLvsCol; rw [strictSchemK_eq, shallowBoardK_eq] at hLvsCol
  unfold checkSplitLvsSpanningBool at hLvsSpan; rw [strictSchemK_eq, shallowBoardK_eq] at hLvsSpan
  unfold checkArbitrarySplitTailBool checkArbitraryBoardTailBool at hTail
  rw [strictSchemK_eq, shallowBoardK_eq, shallowBoardK_eq] at hTail
  let board := placeAndRoutePcbaBoard schem
  have ⟨hGnd, hCam⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hTail
  have hCamFlat :
      (checkKeepoutFromCachedBoxes board (extractBoardFeatureBoxes board) 1000 &&
       checkDrillToDrillWebClearanceBool board 500 &&
       checkSmemaFiducialsFromCachedBoxes board (extractBoardFeatureBoxes board) &&
       checkZeroAcidTrapOrthogonalTracesBool board &&
       checkFastTableDivisionFreeIrDropBudgetBool board &&
       checkBoardPlacedBySkuKeyBool cat board) = true := by
    cases hC : extractBoardFeatureBoxes board with
    | mk p a t v c => rw [hC] at hCam; exact hCam
  have ⟨h5, hSku⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hCamFlat
  have ⟨h4, hIr⟩   := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h5
  have ⟨h3, hAcid⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h4
  have ⟨h2, hFid⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
  have ⟨hKeep, hDrill⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
  have hDiagTail : checkArbitraryCamTailDiag cat board = none :=
    (checkArbitraryCamTailDiag_none_iff cat board).2 ⟨hKeep, hDrill, hFid, hAcid, hIr, hSku⟩
  have hNoBadElec : findFirstFailingElectricalCheck schem spec.electricalChecks = none :=
    (findFirstFailingElectricalCheck_none_iff schem spec.electricalChecks).2 hElec
  have hDiagPass : diagnoseArbitraryCircuit cat spec = .pass (emitArbitraryCircuitFoundryBundle board) := by
    unfold diagnoseArbitraryCircuit
    rw [hRes]
    dsimp only
    rw [hNoBadElec]
    dsimp only
    rw [shallowBoardK_eq]
    have hDrcB : checkBoardOnlyDrcBool board = true := hDrc
    have hColB : checkBoardOnlyLvsColoringBool board = true := hLvsCol
    have hSpanB : checkBoardOnlyLvsSpanningBool board = true := hLvsSpan
    change (if !(checkBoardOnlyDrcBool board) then _
            else if !(checkBoardOnlyLvsColoringBool board) then _
            else if !(checkBoardOnlyLvsSpanningBool board) then _
            else if !(checkExcisedGndPourConnectivityBool board) then _
            else match checkArbitraryCamTailDiag cat board with
                 | some _ => _
                 | none   => DiagnosticVerdict.pass (emitArbitraryCircuitFoundryBundle board)) =
      DiagnosticVerdict.pass (emitArbitraryCircuitFoundryBundle board)
    rw [hDrcB, hColB, hSpanB, hGnd, hDiagTail]
    rfl
  have hComp : compileArbitraryCircuitWithCatalog cat spec = some (emitArbitraryCircuitFoundryBundle board) :=
    (diagnoseArbitraryCircuit_iff_compile cat spec _).1 hDiagPass
  rw [hComp]
  exact ⟨rfl, hDrc, hLvsCol, hLvsSpan, hGnd⟩

/-- Single-routing unified arbitrary-circuit board signoff predicate evaluating
    `placeAndRoutePcbaBoard schem` **once** (`shallowBoardK`) across DRC, LVS Coloring, LVS Spanning,
    excised GND pour connectivity, and all CAM/DFM/IR-drop/SKU tail gates. -/
def checkArbitrarySinglePassBool (cat : List OrderableCotsPart) (schem : SynthesizedSchematic) : Bool :=
  strictSchemK schem fun fs =>
  shallowBoardK (placeAndRoutePcbaBoard fs) fun fb =>
    checkBoardOnlyDrcBool fb &&
    checkBoardOnlyLvsColoringBool fb &&
    checkBoardOnlyLvsSpanningBool fb &&
    checkArbitraryBoardTailBool cat fb

/-- **Single-Routing Arbitrary-Circuit Signoff Theorem (`0` axioms)**:
    Evaluates `placeAndRoutePcbaBoard schem` **once** to certify compilation + DRC + LVS Coloring +
    LVS Spanning + Excised GND Pour Connectivity (4× faster kernel replay on 10–20 comp boards!). -/
theorem arbitraryCircuit_singlePass_certifies_compile
    (cat : List OrderableCotsPart) (spec : ArbitraryCircuitSpec) (schem : SynthesizedSchematic)
    (hRes : resolveArbitrarySchematic cat spec = .ok schem)
    (hElec : checkAllArbitraryElectricalBool schem spec.electricalChecks = true)
    (hAll : checkArbitrarySinglePassBool cat schem = true) :
    (compileArbitraryCircuitWithCatalog cat spec).isSome = true ∧
    checkBoardOnlyDrcBool (placeAndRoutePcbaBoard schem) = true ∧
    checkBoardOnlyLvsColoringBool (placeAndRoutePcbaBoard schem) = true ∧
    checkBoardOnlyLvsSpanningBool (placeAndRoutePcbaBoard schem) = true ∧
    checkExcisedGndPourConnectivityBool (placeAndRoutePcbaBoard schem) = true := by
  unfold checkArbitrarySinglePassBool at hAll
  rw [strictSchemK_eq, shallowBoardK_eq] at hAll
  have ⟨h3, hTailB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hAll
  have ⟨h2, hSpanB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
  have ⟨hDrcB, hColB⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
  have hDrcS : checkSplitDrcOnlyBool schem = true := by
    unfold checkSplitDrcOnlyBool; rw [strictSchemK_eq, shallowBoardK_eq]; exact hDrcB
  have hColS : checkSplitLvsColoringBool schem = true := by
    unfold checkSplitLvsColoringBool; rw [strictSchemK_eq, shallowBoardK_eq]; exact hColB
  have hSpanS : checkSplitLvsSpanningBool schem = true := by
    unfold checkSplitLvsSpanningBool; rw [strictSchemK_eq, shallowBoardK_eq]; exact hSpanB
  have hTailS : checkArbitrarySplitTailBool cat schem = true := by
    unfold checkArbitrarySplitTailBool; rw [strictSchemK_eq, shallowBoardK_eq]; exact hTailB
  exact arbitraryCircuit_fourWay_certifies_compile cat spec schem hRes hElec hDrcS hColS hSpanS hTailS

/-! ## Part 5: 4 Real-World Diverse Arbitrary Circuits (Outside the 4 Fixed Families!) -/

/-- **Arbitrary Circuit 1 (`arbSpecWheatstoneInstAmp`, 15 components):**
    4-resistor 0.1% precision Wheatstone sensor bridge (`4× C107381`, showcasing `$9.00` Extended
    feeder consolidation across 4 placements!) + `MCP6002` dual op-amp instrumentation/differential
    front-end (`U1`: Amp A reference buffer + Amp B 10× differential amplifier) + `1.59 kHz` C0G
    output anti-aliasing RC filter + bulk/HF decoupling + 2-pin power & output terminals. -/
def arbSpecWheatstoneInstAmp : ArbitraryCircuitSpec where
  boardTitle := "Arbitrary Circuit 1: Precision Wheatstone Bridge & Instrumentation Amp Front-End"
  tAmbMaxC   := 45
  nets :=
    [ { netId := 0, netName := "GND",       vPeakMv := 0,    iPeakMa := 40 }
    , { netId := 1, netName := "VDD_5V",    vPeakMv := 5000, iPeakMa := 40 }
    , { netId := 2, netName := "BRG_P",     vPeakMv := 2600, iPeakMa := 2 }
    , { netId := 3, netName := "BRG_N",     vPeakMv := 2600, iPeakMa := 2 }
    , { netId := 4, netName := "AMP_A_OUT", vPeakMv := 3500, iPeakMa := 5 }
    , { netId := 5, netName := "DIFF_N",    vPeakMv := 2600, iPeakMa := 2 }
    , { netId := 6, netName := "DIFF_P",    vPeakMv := 2600, iPeakMa := 2 }
    , { netId := 7, netName := "VOUT_RAW",  vPeakMv := 4800, iPeakMa := 10 }
    , { netId := 8, netName := "VOUT_FILT", vPeakMv := 4800, iPeakMa := 10 } ]
  components :=
    [ { refDes := "J_PWR",  lcscPart := "C8465",   pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 40, pOpPeakMw := 5 }
    , { refDes := "C_BULK", lcscPart := "C15850",  pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 20, pOpPeakMw := 2 }
    , { refDes := "C_DEC",  lcscPart := "C1525",   pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 10, pOpPeakMw := 1 }
    , { refDes := "R_B1",   lcscPart := "C107381", pinNets := [(1, 1), (2, 2)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_B2",   lcscPart := "C107381", pinNets := [(1, 2), (2, 0)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_B3",   lcscPart := "C107381", pinNets := [(1, 1), (2, 3)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_B4",   lcscPart := "C107381", pinNets := [(1, 3), (2, 0)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "U1",     lcscPart := "C7377",
        pinNets := [(1, 4), (2, 4), (3, 3), (4, 0), (5, 6), (6, 5), (7, 7), (8, 1)],
        vOpPeakMv := 5100, iOpPeakMa := 15, pOpPeakMw := 50 }
    , { refDes := "R_G1",   lcscPart := "C25804",  pinNets := [(1, 4), (2, 5)], vOpPeakMv := 3500, iOpPeakMa := 1,  pOpPeakMw := 2 }
    , { refDes := "R_G2",   lcscPart := "C25803",  pinNets := [(1, 5), (2, 7)], vOpPeakMv := 4800, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_G3",   lcscPart := "C25804",  pinNets := [(1, 2), (2, 6)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_G4",   lcscPart := "C25803",  pinNets := [(1, 6), (2, 0)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_AAF",  lcscPart := "C25804",  pinNets := [(1, 7), (2, 8)], vOpPeakMv := 4800, iOpPeakMa := 2,  pOpPeakMw := 3 }
    , { refDes := "C_AAF",  lcscPart := "C57112",  pinNets := [(1, 8), (2, 0)], vOpPeakMv := 4800, iOpPeakMa := 5,  pOpPeakMw := 1 }
    , { refDes := "J_OUT",  lcscPart := "C8465",   pinNets := [(1, 8), (2, 0)], vOpPeakMv := 4800, iOpPeakMa := 10, pOpPeakMw := 2 } ]
  electricalChecks :=
    [ .dividerRatio "wheatstone_ref_arm_midbias" "R_B3" "R_B4" 4900 5100 2440 2560
    , .rcCutoffBand "inst_amp_aaf_1k6_band" "R_AAF" "C_AAF" 1450 1750 ]

/-- **Arbitrary Circuit 2 (`arbSpecSpiI2cProtectedBus`, 14 components):**
    Dual 4-pin Host/Field I2C/SPI bus headers + 4× 4.7 kΩ pull-up resistors + 2× 100 Ω series ESD
    damping resistors + 2× `BAV99` dual rail-clamp ESD diodes + `SMBJ16A` supply surge TVS +
    100 nF HF decoupling + power-good green LED indicator (100% Basic `$0`-feeder SMD BOM!). -/
def arbSpecSpiI2cProtectedBus : ArbitraryCircuitSpec where
  boardTitle := "Arbitrary Circuit 2: ESD & Surge Protected Dual-Header I2C/SPI Bus Interface"
  tAmbMaxC   := 45
  nets :=
    [ { netId := 0, netName := "GND",       vPeakMv := 0,    iPeakMa := 80 }
    , { netId := 1, netName := "VDD_3V3",   vPeakMv := 3300, iPeakMa := 80 }
    , { netId := 2, netName := "BUS_SCL_A", vPeakMv := 3300, iPeakMa := 15 }
    , { netId := 3, netName := "BUS_SDA_A", vPeakMv := 3300, iPeakMa := 15 }
    , { netId := 4, netName := "BUS_SCL_B", vPeakMv := 3300, iPeakMa := 15 }
    , { netId := 5, netName := "BUS_SDA_B", vPeakMv := 3300, iPeakMa := 15 }
    , { netId := 6, netName := "LED_ANODE", vPeakMv := 2200, iPeakMa := 5 } ]
  components :=
    [ { refDes := "J_HOST",  lcscPart := "C124378", pinNets := [(1, 1), (2, 2), (3, 3), (4, 0)], vOpPeakMv := 3400, iOpPeakMa := 80, pOpPeakMw := 5 }
    , { refDes := "J_FIELD", lcscPart := "C124378", pinNets := [(1, 1), (2, 4), (3, 5), (4, 0)], vOpPeakMv := 3400, iOpPeakMa := 80, pOpPeakMw := 5 }
    , { refDes := "R_PU1",   lcscPart := "C23162",  pinNets := [(1, 1), (2, 2)], vOpPeakMv := 3400, iOpPeakMa := 2,  pOpPeakMw := 3 }
    , { refDes := "R_PU2",   lcscPart := "C23162",  pinNets := [(1, 1), (2, 3)], vOpPeakMv := 3400, iOpPeakMa := 2,  pOpPeakMw := 3 }
    , { refDes := "R_PU3",   lcscPart := "C23162",  pinNets := [(1, 1), (2, 4)], vOpPeakMv := 3400, iOpPeakMa := 2,  pOpPeakMw := 3 }
    , { refDes := "R_PU4",   lcscPart := "C23162",  pinNets := [(1, 1), (2, 5)], vOpPeakMv := 3400, iOpPeakMa := 2,  pOpPeakMw := 3 }
    , { refDes := "R_SER1",  lcscPart := "C22775",  pinNets := [(1, 2), (2, 4)], vOpPeakMv := 3400, iOpPeakMa := 15, pOpPeakMw := 25 }
    , { refDes := "R_SER2",  lcscPart := "C22775",  pinNets := [(1, 3), (2, 5)], vOpPeakMv := 3400, iOpPeakMa := 15, pOpPeakMw := 25 }
    , { refDes := "D_ESD1",  lcscPart := "C2128",   pinNets := [(1, 0), (2, 1), (3, 4)], vOpPeakMv := 3400, iOpPeakMa := 15, pOpPeakMw := 15 }
    , { refDes := "D_ESD2",  lcscPart := "C2128",   pinNets := [(1, 0), (2, 1), (3, 5)], vOpPeakMv := 3400, iOpPeakMa := 15, pOpPeakMw := 15 }
    , { refDes := "D_TVS",   lcscPart := "C123829", pinNets := [(1, 1), (2, 0)], vOpPeakMv := 3400, iOpPeakMa := 5,  pOpPeakMw := 10 }
    , { refDes := "C_DEC",   lcscPart := "C1525",   pinNets := [(1, 1), (2, 0)], vOpPeakMv := 3400, iOpPeakMa := 15, pOpPeakMw := 2 }
    , { refDes := "R_LED",   lcscPart := "C21190",  pinNets := [(1, 1), (2, 6)], vOpPeakMv := 3400, iOpPeakMa := 3,  pOpPeakMw := 5 }
    , { refDes := "D_LED",   lcscPart := "C72043",  pinNets := [(1, 0), (2, 6)], vOpPeakMv := 2200, iOpPeakMa := 3,  pOpPeakMw := 6 } ]
  electricalChecks := []

/-- **Arbitrary Circuit 3 (`arbSpecPiLcLowPassFilter`, 12 components):**
    3rd-order `100 Ω` terminated Pi-topology LC low-pass filter (`10 µH` shielded `IND-4040` +
    dual `10 nF` C0G shunt capacitors) + cascaded `MCP6002` dual unity-gain output buffer +
    output capacitive-load isolation + decoupling + power/input/output terminals.
    Carries BOTH `.cubicRouth` (3rd-order Pi-tank Hurwitz stability across ±20% L / ±5% C / ±1% R)
    AND `.quarticKharitonov` (coupled 4th-order Pi-tank + 1-pole op-amp buffer Hurwitz stability)! -/
def arbSpecPiLcLowPassFilter : ArbitraryCircuitSpec where
  boardTitle := "Arbitrary Circuit 3: 3rd-Order Pi-Topology LC Low-Pass Filter & Buffered Output"
  tAmbMaxC   := 45
  nets :=
    [ { netId := 0, netName := "GND",       vPeakMv := 0,    iPeakMa := 60 }
    , { netId := 1, netName := "VDD_5V",    vPeakMv := 5000, iPeakMa := 40 }
    , { netId := 2, netName := "VIN_SIG",   vPeakMv := 3300, iPeakMa := 35 }
    , { netId := 3, netName := "PI_IN",     vPeakMv := 3300, iPeakMa := 35 }
    , { netId := 4, netName := "PI_OUT",    vPeakMv := 3300, iPeakMa := 20 }
    , { netId := 5, netName := "BUF_A",     vPeakMv := 3300, iPeakMa := 15 }
    , { netId := 6, netName := "BUF_OUT",   vPeakMv := 3300, iPeakMa := 15 }
    , { netId := 7, netName := "VOUT_TERM", vPeakMv := 3300, iPeakMa := 15 } ]
  components :=
    [ { refDes := "J_PWR",  lcscPart := "C8465",  pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 40, pOpPeakMw := 5 }
    , { refDes := "J_IN",   lcscPart := "C8465",  pinNets := [(1, 2), (2, 0)], vOpPeakMv := 3400, iOpPeakMa := 35, pOpPeakMw := 5 }
    , { refDes := "J_OUT",  lcscPart := "C8465",  pinNets := [(1, 7), (2, 0)], vOpPeakMv := 3400, iOpPeakMa := 15, pOpPeakMw := 2 }
    , { refDes := "R_SRC",  lcscPart := "C22775", pinNets := [(1, 2), (2, 3)], vOpPeakMv := 3400, iOpPeakMa := 20, pOpPeakMw := 40 }
    , { refDes := "C_PI1",  lcscPart := "C57112", pinNets := [(1, 3), (2, 0)], vOpPeakMv := 3400, iOpPeakMa := 25, pOpPeakMw := 5 }
    , { refDes := "L_PI",   lcscPart := "C38118", pinNets := [(1, 3), (2, 4)], vOpPeakMv := 3400, iOpPeakMa := 35, pOpPeakMw := 10 }
    , { refDes := "C_PI2",  lcscPart := "C57112", pinNets := [(1, 4), (2, 0)], vOpPeakMv := 3400, iOpPeakMa := 25, pOpPeakMw := 5 }
    , { refDes := "R_LOAD", lcscPart := "C22775", pinNets := [(1, 4), (2, 0)], vOpPeakMv := 3400, iOpPeakMa := 20, pOpPeakMw := 40 }
    , { refDes := "U1",     lcscPart := "C7377",
        pinNets := [(1, 5), (2, 5), (3, 4), (4, 0), (5, 5), (6, 6), (7, 6), (8, 1)],
        vOpPeakMv := 5100, iOpPeakMa := 15, pOpPeakMw := 45 }
    , { refDes := "R_ISO",  lcscPart := "C22775", pinNets := [(1, 6), (2, 7)], vOpPeakMv := 3400, iOpPeakMa := 15, pOpPeakMw := 25 }
    , { refDes := "C_BULK", lcscPart := "C15850", pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 20, pOpPeakMw := 2 }
    , { refDes := "C_DEC",  lcscPart := "C1525",  pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 10, pOpPeakMw := 1 } ]
  electricalChecks :=
    [ .cubicRouth "pi_lc_tank_3rd_order_routh" 136 150 1961 2022
    , .quarticKharitonov "pi_lc_plus_buffer_4th_order_kharitonov" 95 105 760 840 3135 3465 13870 15330 11400 12600 ]

/-- **Arbitrary Circuit 4 (`arbSpecDualWindowComparator`, 15 components):**
    3-resistor precision reference ladder (`R_L1`, `R_L2`, `R_L3` = `10 kΩ 0.1%`, establishing
    `V_HI = 2/3 VDD`, `V_LO = 1/3 VDD`) + precision `1:2` input divider (`R_IN1`, `R_IN2`, checked
    by `.dividerRatio`) + `MCP6002` dual window comparator (Over-Voltage & Under-Voltage channels) +
    output pull-up + dual green status LEDs + decoupling + power/sensor/status terminals. -/
def arbSpecDualWindowComparator : ArbitraryCircuitSpec where
  boardTitle := "Arbitrary Circuit 4: Precision 3-Resistor Ladder Dual Window Comparator"
  tAmbMaxC   := 45
  nets :=
    [ { netId := 0, netName := "GND",       vPeakMv := 0,    iPeakMa := 50 }
    , { netId := 1, netName := "VDD_5V",    vPeakMv := 5000, iPeakMa := 50 }
    , { netId := 2, netName := "SENS_IN",   vPeakMv := 5000, iPeakMa := 5 }
    , { netId := 3, netName := "V_REF_HI",  vPeakMv := 3500, iPeakMa := 2 }
    , { netId := 4, netName := "V_REF_LO",  vPeakMv := 1800, iPeakMa := 2 }
    , { netId := 5, netName := "SENS_DIV",  vPeakMv := 2600, iPeakMa := 2 }
    , { netId := 6, netName := "OV_OUT",    vPeakMv := 5000, iPeakMa := 10 }
    , { netId := 7, netName := "UV_OUT",    vPeakMv := 5000, iPeakMa := 10 }
    , { netId := 8, netName := "OV_LED_A",  vPeakMv := 2200, iPeakMa := 5 }
    , { netId := 9, netName := "UV_LED_A",  vPeakMv := 2200, iPeakMa := 5 } ]
  components :=
    [ { refDes := "J_PWR",  lcscPart := "C8465",   pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 50, pOpPeakMw := 5 }
    , { refDes := "J_SENS", lcscPart := "C8465",   pinNets := [(1, 2), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 5,  pOpPeakMw := 2 }
    , { refDes := "J_STAT", lcscPart := "C124378", pinNets := [(1, 1), (2, 6), (3, 7), (4, 0)], vOpPeakMv := 5100, iOpPeakMa := 20, pOpPeakMw := 5 }
    , { refDes := "C_DEC",  lcscPart := "C1525",   pinNets := [(1, 1), (2, 0)], vOpPeakMv := 5100, iOpPeakMa := 10, pOpPeakMw := 1 }
    , { refDes := "R_L1",   lcscPart := "C107381", pinNets := [(1, 1), (2, 3)], vOpPeakMv := 1800, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_L2",   lcscPart := "C107381", pinNets := [(1, 3), (2, 4)], vOpPeakMv := 1800, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_L3",   lcscPart := "C107381", pinNets := [(1, 4), (2, 0)], vOpPeakMv := 1800, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_IN1",  lcscPart := "C107381", pinNets := [(1, 2), (2, 5)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "R_IN2",  lcscPart := "C107381", pinNets := [(1, 5), (2, 0)], vOpPeakMv := 2600, iOpPeakMa := 1,  pOpPeakMw := 1 }
    , { refDes := "U1",     lcscPart := "C7377",
        pinNets := [(1, 6), (2, 3), (3, 5), (4, 0), (5, 4), (6, 5), (7, 7), (8, 1)],
        vOpPeakMv := 5100, iOpPeakMa := 15, pOpPeakMw := 55 }
    , { refDes := "R_PU1",  lcscPart := "C25804",  pinNets := [(1, 1), (2, 6)], vOpPeakMv := 5100, iOpPeakMa := 1,  pOpPeakMw := 3 }
    , { refDes := "R_LED1", lcscPart := "C21190",  pinNets := [(1, 6), (2, 8)], vOpPeakMv := 5100, iOpPeakMa := 4,  pOpPeakMw := 16 }
    , { refDes := "D_OV",   lcscPart := "C72043",  pinNets := [(1, 0), (2, 8)], vOpPeakMv := 2200, iOpPeakMa := 4,  pOpPeakMw := 9 }
    , { refDes := "R_LED2", lcscPart := "C21190",  pinNets := [(1, 7), (2, 9)], vOpPeakMv := 5100, iOpPeakMa := 4,  pOpPeakMw := 16 }
    , { refDes := "D_UV",   lcscPart := "C72043",  pinNets := [(1, 0), (2, 9)], vOpPeakMv := 2200, iOpPeakMa := 4,  pOpPeakMw := 9 } ]
  electricalChecks :=
    [ .dividerRatio "window_input_half_divider" "R_IN1" "R_IN2" 4900 5100 2440 2560 ]

/-- All 4 real-world diverse arbitrary circuits outside the 4 fixed Turnkey PCBA families. -/
def allFourArbitraryCircuitSpecs : List (String × ArbitraryCircuitSpec) :=
  [ ("arb_wheatstone_inst_amp", arbSpecWheatstoneInstAmp)
  , ("arb_spi_i2c_bus",         arbSpecSpiI2cProtectedBus)
  , ("arb_pi_lc_filter",        arbSpecPiLcLowPassFilter)
  , ("arb_window_comparator",   arbSpecDualWindowComparator) ]

/-! ## Part 6: Zero-Axiom Signoff Proofs for All 4 Diverse Arbitrary Circuits (`0 maxHeartbeats`!) -/

section ArbitraryCircuitSignoffCertificates
set_option maxRecDepth 65536

private theorem verifiedJlcpcbCatalog_valid_input :
    validCatalogInputBool verifiedJlcpcbCatalog = true := (@Eq.refl Bool true)

private def mkArbInst (ref : String) (skuIdx : Nat) (pins : List (Nat × Nat))
    (vOp iOp pOp : Nat) : SynthesizedCompInst :=
  { refDes := ref, part := tkpSku skuIdx, vOpPeakMv := vOp, iOpPeakMa := iOp
    pOpPeakMw := pOp, pinNets := pins }

private def mkResolvedArbSchem (spec : ArbitraryCircuitSpec)
    (comps : List SynthesizedCompInst) (maxVNet maxTjMc : Nat) : SynthesizedSchematic :=
  { boardTitle        := spec.boardTitle
    archKind          := .archMultiStageSystem
    nets              := spec.nets
    components        := comps
    vOutWorstMinMv    := 0
    vOutWorstMaxMv    := maxVNet
    rippleWorstMv     := 0
    fCharWorstMinHz   := 0
    fCharWorstMaxHz   := 0
    maxJunctionTempMc := maxTjMc
    costVal           := partsListTurnkeyCost (comps.map (·.part)) }

-- Circuit 1: Wheatstone Bridge + Instrumentation Amplifier Front-End (15 components)
def resolvedWheatstoneSchem : SynthesizedSchematic :=
  mkResolvedArbSchem arbSpecWheatstoneInstAmp
    [ mkArbInst "J_PWR"  37 [(1, 1), (2, 0)] 5100 40 5
    , mkArbInst "C_BULK" 22 [(1, 1), (2, 0)] 5100 20 2
    , mkArbInst "C_DEC"  21 [(1, 1), (2, 0)] 5100 10 1
    , mkArbInst "R_B1"   15 [(1, 1), (2, 2)] 2600 1  1
    , mkArbInst "R_B2"   15 [(1, 2), (2, 0)] 2600 1  1
    , mkArbInst "R_B3"   15 [(1, 1), (2, 3)] 2600 1  1
    , mkArbInst "R_B4"   15 [(1, 3), (2, 0)] 2600 1  1
    , mkArbInst "U1"     34 [(1, 4), (2, 4), (3, 3), (4, 0), (5, 6), (6, 5), (7, 7), (8, 1)] 5100 15 50
    , mkArbInst "R_G1"   5  [(1, 4), (2, 5)] 3500 1  2
    , mkArbInst "R_G2"   12 [(1, 5), (2, 7)] 4800 1  1
    , mkArbInst "R_G3"   5  [(1, 2), (2, 6)] 2600 1  1
    , mkArbInst "R_G4"   12 [(1, 6), (2, 0)] 2600 1  1
    , mkArbInst "R_AAF"  5  [(1, 7), (2, 8)] 4800 2  3
    , mkArbInst "C_AAF"  19 [(1, 8), (2, 0)] 4800 5  1
    , mkArbInst "J_OUT"  37 [(1, 8), (2, 0)] 4800 10 2 ]
    5000 52500

private theorem arbWheatstoneInstAmp_resolved :
    resolveArbitrarySchematic verifiedJlcpcbCatalog arbSpecWheatstoneInstAmp = .ok resolvedWheatstoneSchem := by
  unfold resolveArbitrarySchematic
  rw [verifiedJlcpcbCatalog_valid_input]
  exact (@Eq.refl _ _)
private theorem arbWheatstoneInstAmp_electrical_ok :
    checkAllArbitraryElectricalBool resolvedWheatstoneSchem arbSpecWheatstoneInstAmp.electricalChecks = true :=
  (@Eq.refl Bool true)
private theorem arbWheatstoneInstAmp_all_gates_ok :
    checkArbitrarySinglePassBool verifiedJlcpcbCatalog resolvedWheatstoneSchem = true := (@Eq.refl Bool true)

/-- **Theorem TKP-ARB8 (`arbWheatstoneInstAmp_verified`)**:
    Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 15-component Wheatstone
    Bridge + Instrumentation Amp Front-End (`compile`, DRC, LVS Coloring, LVS Spanning, Excised GND). -/
theorem arbWheatstoneInstAmp_verified :
    (compileArbitraryCircuitWithCatalog verifiedJlcpcbCatalog arbSpecWheatstoneInstAmp).isSome = true ∧
    checkBoardOnlyDrcBool (placeAndRoutePcbaBoard resolvedWheatstoneSchem) = true ∧
    checkBoardOnlyLvsColoringBool (placeAndRoutePcbaBoard resolvedWheatstoneSchem) = true ∧
    checkBoardOnlyLvsSpanningBool (placeAndRoutePcbaBoard resolvedWheatstoneSchem) = true ∧
    checkExcisedGndPourConnectivityBool (placeAndRoutePcbaBoard resolvedWheatstoneSchem) = true :=
  arbitraryCircuit_singlePass_certifies_compile verifiedJlcpcbCatalog arbSpecWheatstoneInstAmp
    resolvedWheatstoneSchem arbWheatstoneInstAmp_resolved arbWheatstoneInstAmp_electrical_ok arbWheatstoneInstAmp_all_gates_ok

-- Circuit 2: ESD/TVS-Protected Dual 4-Pin I2C/SPI Bus Breakout (14 components)
def resolvedSpiI2cSchem : SynthesizedSchematic :=
  mkResolvedArbSchem arbSpecSpiI2cProtectedBus
    [ mkArbInst "J_HOST"  38 [(1, 1), (2, 2), (3, 3), (4, 0)] 3400 80 5
    , mkArbInst "J_FIELD" 38 [(1, 1), (2, 4), (3, 5), (4, 0)] 3400 80 5
    , mkArbInst "R_PU1"   4  [(1, 1), (2, 2)] 3400 2  3
    , mkArbInst "R_PU2"   4  [(1, 1), (2, 3)] 3400 2  3
    , mkArbInst "R_PU3"   4  [(1, 1), (2, 4)] 3400 2  3
    , mkArbInst "R_PU4"   4  [(1, 1), (2, 5)] 3400 2  3
    , mkArbInst "R_SER1"  1  [(1, 2), (2, 4)] 3400 15 25
    , mkArbInst "R_SER2"  1  [(1, 3), (2, 5)] 3400 15 25
    , mkArbInst "D_ESD1"  30 [(1, 0), (2, 1), (3, 4)] 3400 15 15
    , mkArbInst "D_ESD2"  30 [(1, 0), (2, 1), (3, 5)] 3400 15 15
    , mkArbInst "D_TVS"   28 [(1, 1), (2, 0)] 3400 5  10
    , mkArbInst "C_DEC"   21 [(1, 1), (2, 0)] 3400 15 2
    , mkArbInst "R_LED"   2  [(1, 1), (2, 6)] 3400 3  5
    , mkArbInst "D_LED"   36 [(1, 0), (2, 6)] 2200 3  6 ]
    3300 55000

private theorem arbSpiI2cProtectedBus_resolved :
    resolveArbitrarySchematic verifiedJlcpcbCatalog arbSpecSpiI2cProtectedBus = .ok resolvedSpiI2cSchem := by
  unfold resolveArbitrarySchematic
  rw [verifiedJlcpcbCatalog_valid_input]
  exact (@Eq.refl _ _)
private theorem arbSpiI2cProtectedBus_electrical_ok :
    checkAllArbitraryElectricalBool resolvedSpiI2cSchem arbSpecSpiI2cProtectedBus.electricalChecks = true :=
  (@Eq.refl Bool true)
private theorem arbSpiI2cProtectedBus_all_gates_ok :
    checkArbitrarySinglePassBool verifiedJlcpcbCatalog resolvedSpiI2cSchem = true := (@Eq.refl Bool true)

/-- **Theorem TKP-ARB9 (`arbSpiI2cProtectedBus_verified`)**:
    Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 14-component ESD/TVS-Protected
    Dual 4-Pin I2C/SPI Bus Breakout (`compile`, DRC, LVS Coloring, LVS Spanning, Excised GND). -/
theorem arbSpiI2cProtectedBus_verified :
    (compileArbitraryCircuitWithCatalog verifiedJlcpcbCatalog arbSpecSpiI2cProtectedBus).isSome = true ∧
    checkBoardOnlyDrcBool (placeAndRoutePcbaBoard resolvedSpiI2cSchem) = true ∧
    checkBoardOnlyLvsColoringBool (placeAndRoutePcbaBoard resolvedSpiI2cSchem) = true ∧
    checkBoardOnlyLvsSpanningBool (placeAndRoutePcbaBoard resolvedSpiI2cSchem) = true ∧
    checkExcisedGndPourConnectivityBool (placeAndRoutePcbaBoard resolvedSpiI2cSchem) = true :=
  arbitraryCircuit_singlePass_certifies_compile verifiedJlcpcbCatalog arbSpecSpiI2cProtectedBus
    resolvedSpiI2cSchem arbSpiI2cProtectedBus_resolved arbSpiI2cProtectedBus_electrical_ok arbSpiI2cProtectedBus_all_gates_ok

-- Circuit 3: Pi-Topology LC Low-Pass Filter + Buffered Output (12 components)
def resolvedPiLcSchem : SynthesizedSchematic :=
  mkResolvedArbSchem arbSpecPiLcLowPassFilter
    [ mkArbInst "J_PWR"  37 [(1, 1), (2, 0)] 5100 40 5
    , mkArbInst "J_IN"   37 [(1, 2), (2, 0)] 3400 35 5
    , mkArbInst "J_OUT"  37 [(1, 7), (2, 0)] 3400 15 2
    , mkArbInst "R_SRC"  1  [(1, 2), (2, 3)] 3400 20 40
    , mkArbInst "C_PI1"  19 [(1, 3), (2, 0)] 3400 25 5
    , mkArbInst "L_PI"   25 [(1, 3), (2, 4)] 3400 35 10
    , mkArbInst "C_PI2"  19 [(1, 4), (2, 0)] 3400 25 5
    , mkArbInst "R_LOAD" 1  [(1, 4), (2, 0)] 3400 20 40
    , mkArbInst "U1"     34 [(1, 5), (2, 5), (3, 4), (4, 0), (5, 5), (6, 6), (7, 6), (8, 1)] 5100 15 45
    , mkArbInst "R_ISO"  1  [(1, 6), (2, 7)] 3400 15 25
    , mkArbInst "C_BULK" 22 [(1, 1), (2, 0)] 5100 20 2
    , mkArbInst "C_DEC"  21 [(1, 1), (2, 0)] 5100 10 1 ]
    5000 61000

private theorem arbPiLcLowPassFilter_resolved :
    resolveArbitrarySchematic verifiedJlcpcbCatalog arbSpecPiLcLowPassFilter = .ok resolvedPiLcSchem := by
  unfold resolveArbitrarySchematic
  rw [verifiedJlcpcbCatalog_valid_input]
  exact (@Eq.refl _ _)
private theorem arbPiLcLowPassFilter_electrical_ok :
    checkAllArbitraryElectricalBool resolvedPiLcSchem arbSpecPiLcLowPassFilter.electricalChecks = true :=
  (@Eq.refl Bool true)
private theorem arbPiLcLowPassFilter_all_gates_ok :
    checkArbitrarySinglePassBool verifiedJlcpcbCatalog resolvedPiLcSchem = true := (@Eq.refl Bool true)

/-- **Theorem TKP-ARB10 (`arbPiLcLowPassFilter_verified`)**:
    Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 12-component 3rd-Order Pi LC
    Low-Pass Filter + Buffered Output (`compile`, DRC, LVS Coloring, LVS Spanning, Excised GND). -/
theorem arbPiLcLowPassFilter_verified :
    (compileArbitraryCircuitWithCatalog verifiedJlcpcbCatalog arbSpecPiLcLowPassFilter).isSome = true ∧
    checkBoardOnlyDrcBool (placeAndRoutePcbaBoard resolvedPiLcSchem) = true ∧
    checkBoardOnlyLvsColoringBool (placeAndRoutePcbaBoard resolvedPiLcSchem) = true ∧
    checkBoardOnlyLvsSpanningBool (placeAndRoutePcbaBoard resolvedPiLcSchem) = true ∧
    checkExcisedGndPourConnectivityBool (placeAndRoutePcbaBoard resolvedPiLcSchem) = true :=
  arbitraryCircuit_singlePass_certifies_compile verifiedJlcpcbCatalog arbSpecPiLcLowPassFilter
    resolvedPiLcSchem arbPiLcLowPassFilter_resolved arbPiLcLowPassFilter_electrical_ok arbPiLcLowPassFilter_all_gates_ok

-- Circuit 4: Dual Window Comparator with 3-Resistor Precision Ladder (15 components)
def resolvedWindowCompSchem : SynthesizedSchematic :=
  mkResolvedArbSchem arbSpecDualWindowComparator
    [ mkArbInst "J_PWR"  37 [(1, 1), (2, 0)] 5100 50 5
    , mkArbInst "J_SENS" 37 [(1, 2), (2, 0)] 5100 5  2
    , mkArbInst "J_STAT" 38 [(1, 1), (2, 6), (3, 7), (4, 0)] 5100 20 5
    , mkArbInst "C_DEC"  21 [(1, 1), (2, 0)] 5100 10 1
    , mkArbInst "R_L1"   15 [(1, 1), (2, 3)] 1800 1  1
    , mkArbInst "R_L2"   15 [(1, 3), (2, 4)] 1800 1  1
    , mkArbInst "R_L3"   15 [(1, 4), (2, 0)] 1800 1  1
    , mkArbInst "R_IN1"  15 [(1, 2), (2, 5)] 2600 1  1
    , mkArbInst "R_IN2"  15 [(1, 5), (2, 0)] 2600 1  1
    , mkArbInst "U1"     34 [(1, 6), (2, 3), (3, 5), (4, 0), (5, 4), (6, 5), (7, 7), (8, 1)] 5100 15 55
    , mkArbInst "R_PU1"  5  [(1, 1), (2, 6)] 5100 1  3
    , mkArbInst "R_LED1" 2  [(1, 6), (2, 8)] 5100 4  16
    , mkArbInst "D_OV"   36 [(1, 0), (2, 8)] 2200 4  9
    , mkArbInst "R_LED2" 2  [(1, 7), (2, 9)] 5100 4  16
    , mkArbInst "D_UV"   36 [(1, 0), (2, 9)] 2200 4  9 ]
    5000 53250

private theorem arbDualWindowComparator_resolved :
    resolveArbitrarySchematic verifiedJlcpcbCatalog arbSpecDualWindowComparator = .ok resolvedWindowCompSchem := by
  unfold resolveArbitrarySchematic
  rw [verifiedJlcpcbCatalog_valid_input]
  exact (@Eq.refl _ _)
private theorem arbDualWindowComparator_electrical_ok :
    checkAllArbitraryElectricalBool resolvedWindowCompSchem arbSpecDualWindowComparator.electricalChecks = true :=
  (@Eq.refl Bool true)
private theorem arbDualWindowComparator_all_gates_ok :
    checkArbitrarySinglePassBool verifiedJlcpcbCatalog resolvedWindowCompSchem = true := (@Eq.refl Bool true)

/-- **Theorem TKP-ARB11 (`arbDualWindowComparator_verified`)**:
    Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 15-component Precision
    3-Resistor Ladder Dual Window Comparator (`compile`, DRC, LVS Coloring, LVS Spanning, Excised GND). -/
theorem arbDualWindowComparator_verified :
    (compileArbitraryCircuitWithCatalog verifiedJlcpcbCatalog arbSpecDualWindowComparator).isSome = true ∧
    checkBoardOnlyDrcBool (placeAndRoutePcbaBoard resolvedWindowCompSchem) = true ∧
    checkBoardOnlyLvsColoringBool (placeAndRoutePcbaBoard resolvedWindowCompSchem) = true ∧
    checkBoardOnlyLvsSpanningBool (placeAndRoutePcbaBoard resolvedWindowCompSchem) = true ∧
    checkExcisedGndPourConnectivityBool (placeAndRoutePcbaBoard resolvedWindowCompSchem) = true :=
  arbitraryCircuit_singlePass_certifies_compile verifiedJlcpcbCatalog arbSpecDualWindowComparator
    resolvedWindowCompSchem arbDualWindowComparator_resolved arbDualWindowComparator_electrical_ok arbDualWindowComparator_all_gates_ok

/-- **Theorem TKP-ARB12 (`allFourArbitraryCircuits_verified`)**:
    Unified zero-axiom signoff proof that ALL 4 diverse arbitrary circuits completely outside the
    4 fixed Turnkey PCBA board families compile end-to-end against `verifiedJlcpcbCatalog` (`0` axioms). -/
theorem allFourArbitraryCircuits_verified :
    ∀ entry, entry ∈ allFourArbitraryCircuitSpecs →
      (compileArbitraryCircuitWithCatalog verifiedJlcpcbCatalog entry.2).isSome = true := by
  intro entry hMem
  unfold allFourArbitraryCircuitSpecs at hMem
  cases hMem with
  | head => exact arbWheatstoneInstAmp_verified.1
  | tail _ h1 =>
    cases h1 with
    | head => exact arbSpiI2cProtectedBus_verified.1
    | tail _ h2 =>
      cases h2 with
      | head => exact arbPiLcLowPassFilter_verified.1
      | tail _ h3 =>
        cases h3 with
        | head => exact arbDualWindowComparator_verified.1
        | tail _ h4 => exact nomatch h4

/-- Extract the diagnostic gate name on failure (`"PASS"` on `.pass`). -/
def diagnosticGateName : DiagnosticVerdict → String
  | .pass _      => "PASS"
  | .fail gate _ => gate

/-- **Theorem TKP-ARB13 (`diagnostic_rejection_counterexamples_verified`)**:
    Kernel-verified (`0` axioms) negative-test counterexamples proving `diagnoseArbitraryCircuit`
    pinpoints the exact failing gate on invalid catalog, unknown LCSC SKU, electro-thermal SOA breach,
    and unstable electrical check! -/
theorem diagnostic_rejection_counterexamples_verified :
    diagnosticGateName (diagnoseArbitraryCircuit [] arbSpecPiLcLowPassFilter) = "CATALOG_INVALID" ∧
    diagnosticGateName (diagnoseArbitraryCircuit verifiedJlcpcbCatalog
      { boardTitle := "Unknown SKU Test", tAmbMaxC := 45
        nets := [{ netId := 0, netName := "GND", vPeakMv := 0, iPeakMa := 10 }
                ,{ netId := 1, netName := "VDD", vPeakMv := 3300, iPeakMa := 10 }]
        components := [{ refDes := "R_BAD", lcscPart := "C9999999", pinNets := [(1, 1), (2, 0)]
                         vOpPeakMv := 3300, iOpPeakMa := 1, pOpPeakMw := 1 }]
        electricalChecks := [] }) = "SKU_NOT_FOUND: C9999999" ∧
    diagnosticGateName (diagnoseArbitraryCircuit verifiedJlcpcbCatalog
      { boardTitle := "Thermal Breach Test", tAmbMaxC := 85
        nets := [{ netId := 0, netName := "GND", vPeakMv := 0, iPeakMa := 50 }
                ,{ netId := 1, netName := "VDD", vPeakMv := 3300, iPeakMa := 50 }]
        components := [{ refDes := "R_HOT", lcscPart := "C25804", pinNets := [(1, 1), (2, 0)]
                         vOpPeakMv := 3300, iOpPeakMa := 50, pOpPeakMw := 200 }]
        electricalChecks := [] }) = "SOA_THERMAL_BREACH: R_HOT" ∧
    diagnosticGateName (diagnoseArbitraryCircuit verifiedJlcpcbCatalog
      { arbSpecPiLcLowPassFilter with
        electricalChecks := [.cubicRouth "unstable_cubic_test" 500 100 100 500] }) =
      "ELECTRICAL_CHECK_FAILED: unstable_cubic_test" := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold diagnoseArbitraryCircuit resolveArbitrarySchematic
    rw [verifiedJlcpcbCatalog_valid_input]; rfl
  · unfold diagnoseArbitraryCircuit resolveArbitrarySchematic
    rw [verifiedJlcpcbCatalog_valid_input]; rfl
  · unfold diagnoseArbitraryCircuit resolveArbitrarySchematic
    rw [verifiedJlcpcbCatalog_valid_input]; rfl

end ArbitraryCircuitSignoffCertificates

end TurnkeyPcba

end AxiomaticCircuits
