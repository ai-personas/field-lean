import FieldLean.Hardware.TurnkeyPcbaComplexSystems
import FieldLean.Hardware.TurnkeyPcbaArbitraryNetlist
import FieldLean.Hardware.TurnkeyPcbaUniversalBoardEngine

set_option autoImplicit false

/-!
# `field_lean_pcba_fab`: Zero-Axiom Parametric Requirement, Arbitrary-Netlist & Input-Catalog Turnkey PCBA CLI

Executable Lean 4 CLI (`lake exe field_lean_pcba_fab`) supporting:
1. All 10 verified canonical & complex multi-stage practical industrial presets (`--all` or `--preset <name>`),
2. All 4 verified arbitrary-circuit netlist presets outside the 4 fixed families (`--all-arbitrary` or `--preset <name>`:
   `arb_wheatstone_inst_amp`, `arb_spi_i2c_bus`, `arb_pi_lc_filter`, `arb_window_comparator`),
3. Dynamic input component & cost catalog overrides (`--catalog-override-sku-cost <lcsc> <unit_uusd> <feeder_uusd>`),
4. **Zero-code-execution structured JSON specifications (`--spec-json <spec.json>`)** — safe for untrusted /
   automated inputs (pure data parsing of presets, power specs, arbitrary `"netlist"` circuits with
   `electrical_checks`, and `catalog_overrides`; zero subprocesses; exact structured failure diagnostics),
5. **Trusted local Lean specifications (`--lean-spec <user_file.lean>`)** defining
   `userInputCatalog : List OrderableCotsPart` and `userTurnkeySpec : SystemGraphSpec`, guarded by a
   defense-in-depth lexical token & import-allowlist filter and namespace isolation.
   **Security Note:** `--lean-spec` invokes `lake env lean --run` locally and is intended strictly for
   trusted local developer specifications (not an OS-level untrusted-code sandbox); use `--spec-json`
   for untrusted inputs!
6. Ready-to-upload JLCPCB Gerber X2 + Excellon archive packaging (`--zip-jlcpcb` -> `JLCPCB_GERBER_DRILL.zip`),
7. Ad-hoc CLI power specifications (`--power-req <vinMin> <vinMax> <vout> <tolPm> <iload> <rip>`).

Writes all 13 output artifacts (`F_Cu.gtl`, `B_Cu.gbl`, `F_Mask.gts`, `B_Mask.gbs`, `F_Paste.gtp`,
`B_Paste.gbp`, `F_SilkS.gto`, `B_SilkS.gbo`, `Edge_Cuts.gko`, `drill.drl`, `BOM_JLCPCB.csv`,
`CPL_JLCPCB.csv`, `board_post_layout.cir`), `signoff_certificate.json`, and optional
`JLCPCB_GERBER_DRILL.zip` directly to `--out-dir`!
-/

namespace AxiomaticCircuits.TurnkeyPcbaCli

open AxiomaticCircuits.TurnkeyPcba

/-- All 10 verified canonical presets (7 base families + 3 complex multi-stage industrial systems). -/
def allCanonicalPresets : List (String × SystemGraphSpec) :=
  [ ("ldo_3v3",                    .baseBoard specLdo5vTo3v3_250ma)
  , ("buck_5v",                    .baseBoard specBuck12vTo5v1a0)
  , ("buck_5v_tight",              .baseBoard specBuck12vTo5v1a0Tight)
  , ("twin_t_notch",               .baseBoard specTwinTNotch15k9Hz)
  , ("bridged_t_rf",               .baseBoard specBridgedT100Ohm6dB)
  , ("powered_sallen_key",         .baseBoard specPoweredSallenKey1k6Hz)
  , ("digital_timer_io",           .baseBoard specDigitalTimer1kHzIo)
  , ("complex_dual_rail_daq",      sysDualRailMixedSignalDaq)
  , ("complex_cascaded_notch_afe", sysCascadedNotchAndSallenKeyAfe)
  , ("complex_dual_channel_pwm",   sysDualChannelMultiFreqPwm) ]

/-- All 4 verified arbitrary-circuit presets outside the 4 fixed Turnkey PCBA board families. -/
def allArbitraryPresets : List (String × ArbitraryCircuitSpec) :=
  allFourArbitraryCircuitSpecs

/-- Single-source-of-truth architecture label delegating to `TurnkeyPcba.archKindToJsonString`. -/
def archKindToString (k : SynthesizedArchKind) : String :=
  archKindToJsonString k

/-- Single-source-of-truth RFC 8259 escaped `signoff_certificate.json` renderer (`escapeJsonString`). -/
def renderSignoffJson (presetName : String) (bundle : TurnkeyFoundryBundle) : String :=
  renderTurnkeySignoffJson presetName bundle

/-- Compute standard IEEE 802.3 CRC-32 (`0xEDB88320`) in pure Lean 4 (`0` external shells). -/
private def crc32ByteStep (crc : UInt32) : Nat → UInt32
  | 0 => crc
  | k + 1 =>
    let next := if (crc &&& 1) != 0 then (crc >>> 1) ^^^ 0xEDB88320 else crc >>> 1
    crc32ByteStep next k

private def crc32Bytes (bs : ByteArray) : UInt32 :=
  let rec go (i : Nat) (crc : UInt32) : UInt32 :=
    if h : i < bs.size then
      let b : UInt32 := (bs[i]'h).toUInt32
      go (i + 1) (crc32ByteStep (crc ^^^ b) 8)
    else crc ^^^ 0xFFFFFFFF
  termination_by bs.size - i
  go 0 0xFFFFFFFF

private def pushU16LE (a : ByteArray) (v : UInt32) : ByteArray :=
  (a.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8

private def pushU32LE (a : ByteArray) (v : UInt32) : ByteArray :=
  pushU16LE (pushU16LE a (v &&& 0xFFFF)) (v >>> 16)

/-- Encode a list of `(filename, payloadBytes)` entries into a valid Stored-mode PKZIP archive
    with UTF-8 filename flag (`0x0800`) in pure Lean 4 (`0` `python3` / shell subprocesses!). -/
def buildStoredZipArchive (entries : List (String × ByteArray)) : ByteArray :=
  let (localBuf, cdRev) :=
    entries.foldl (fun (buf, cdAcc) (name, data) =>
      let off : UInt32 := buf.size.toUInt32
      let nameBs := name.toUTF8
      let crc := crc32Bytes data
      let sz : UInt32 := data.size.toUInt32
      let nLen : UInt32 := nameBs.size.toUInt32
      let hdr0 := pushU32LE buf 0x04034b50
      let hdr1 := pushU16LE (pushU16LE (pushU16LE hdr0 20) 0x0800) 0
      let hdr2 := pushU16LE (pushU16LE hdr1 0) 0x5421
      let hdr3 := pushU32LE (pushU32LE (pushU32LE hdr2 crc) sz) sz
      let hdr4 := pushU16LE (pushU16LE hdr3 nLen) 0
      let buf' := (hdr4 ++ nameBs) ++ data
      (buf', (off, nameBs, crc, sz, nLen) :: cdAcc))
      (ByteArray.empty, [])
  let cdOffset : UInt32 := localBuf.size.toUInt32
  let cdBuf :=
    cdRev.reverse.foldl (fun acc (off, nameBs, crc, sz, nLen) =>
      let c0 := pushU32LE acc 0x02014b50
      let c1 := pushU16LE (pushU16LE (pushU16LE (pushU16LE c0 20) 20) 0x0800) 0
      let c2 := pushU16LE (pushU16LE c1 0) 0x5421
      let c3 := pushU32LE (pushU32LE (pushU32LE c2 crc) sz) sz
      let c4 := pushU16LE (pushU16LE (pushU16LE c3 nLen) 0) 0
      let c5 := pushU32LE (pushU16LE (pushU16LE c4 0) 0) 0
      let c6 := pushU32LE c5 off
      c6 ++ nameBs) ByteArray.empty
  let cdSize : UInt32 := cdBuf.size.toUInt32
  let cnt : UInt32 := entries.length.toUInt32
  let e0 := pushU32LE (localBuf ++ cdBuf) 0x06054b50
  let e1 := pushU16LE (pushU16LE (pushU16LE (pushU16LE e0 0) 0) cnt) cnt
  let e2 := pushU16LE (pushU32LE (pushU32LE e1 cdSize) cdOffset) 0
  e2

/-- Package the 9 RS-274X Gerber X2 files + `drill.drl` into `<dirPath>/JLCPCB_GERBER_DRILL.zip`
    in pure Lean 4 (`0` external Python / shell calls!), verifying every file is non-empty and `< 4 GiB`. -/
def packageJlcpcbGerberDrillZip (dirPath : System.FilePath) : IO Bool := do
  let files : List String :=
    [ "F_Cu.gtl", "B_Cu.gbl", "F_Mask.gts", "B_Mask.gbs"
    , "F_Paste.gtp", "B_Paste.gbp", "F_SilkS.gto", "B_SilkS.gbo"
    , "Edge_Cuts.gko", "drill.drl" ]
  let mut entries : List (String × ByteArray) := []
  let mut totalSz : Nat := 0
  for fn in files do
    let fPath := dirPath / fn
    if !(← fPath.pathExists) then
      IO.eprintln s!"ERROR: Missing foundry artifact '{fPath}' for JLCPCB ZIP packaging."
      return false
    let data ← IO.FS.readBinFile fPath
    if data.size == 0 then
      IO.eprintln s!"ERROR: Empty foundry artifact '{fPath}' cannot be packaged into JLCPCB ZIP."
      return false
    totalSz := totalSz + data.size
    if totalSz ≥ 4294967295 then
      IO.eprintln "ERROR: ZIP archive exceeds 32-bit PKZIP 4 GiB limit."
      return false
    entries := entries ++ [(fn, data)]
  let zipBytes := buildStoredZipArchive entries
  IO.FS.writeBinFile (dirPath / "JLCPCB_GERBER_DRILL.zip") zipBytes
  return true

/-- Compile `(catalog, sys)` via `compileComplexSystemWithCatalog` and write all foundry + SPICE files. -/
def emitComplexSystemWithCatalogToDir (presetName : String) (catalog : List OrderableCotsPart)
    (sys : SystemGraphSpec) (dirPath : System.FilePath) (makeZip : Bool) : IO Bool := do
  match compileComplexSystemWithCatalog catalog sys with
  | none =>
    IO.eprintln s!"ERROR: Turnkey synthesis / 7-gate industry signoff rejected specification for '{presetName}'."
    return false
  | some bundle =>
    IO.FS.createDirAll dirPath
    for (fname, content) in bundle.allOutputFiles do
      IO.FS.writeFile (dirPath / fname) content
    let certJson := renderSignoffJson presetName bundle
    IO.FS.writeFile (dirPath / "signoff_certificate.json") certJson
    if makeZip then
      let zOk ← packageJlcpcbGerberDrillZip dirPath
      if !zOk then return false
    let b := bundle.routedBoard
    let costUusd := schemDynamicTurnkeyCostMicroUsd b.schem
    IO.println s!"[OK] {presetName} -> {dirPath} | arch={archKindToString b.schem.archKind} | comps={b.placedComps.length} (SMD={bundle.cplDesignatorList.length}) | size={fastUmToMmString b.boardWUm}x{fastUmToMmString b.boardHUm}mm | turnkey_cost=${fastUmToMmString (costUusd / 1000)}"
    return true

/-- Compile an arbitrary circuit `(catalog, spec)` via `diagnoseArbitraryCircuit`, printing exact
    structured gate diagnostics on rejection or writing all 13 foundry + SPICE files on pass. -/
def emitArbitraryCircuitWithCatalogToDir (presetName : String) (catalog : List OrderableCotsPart)
    (spec : ArbitraryCircuitSpec) (dirPath : System.FilePath) (makeZip : Bool) : IO Bool := do
  match diagnoseArbitraryCircuit catalog spec with
  | .fail gate details =>
    IO.eprintln s!"ERROR [{gate}] '{presetName}': {details}"
    return false
  | .pass bundle =>
    IO.FS.createDirAll dirPath
    for (fname, content) in bundle.allOutputFiles do
      IO.FS.writeFile (dirPath / fname) content
    let certJson := renderSignoffJson presetName bundle
    IO.FS.writeFile (dirPath / "signoff_certificate.json") certJson
    if makeZip then
      let zOk ← packageJlcpcbGerberDrillZip dirPath
      if !zOk then return false
    let b := bundle.routedBoard
    let costUusd := schemDynamicTurnkeyCostMicroUsd b.schem
    IO.println s!"[OK] {presetName} -> {dirPath} | arch=ArbitraryNetlist | comps={b.placedComps.length} (SMD={bundle.cplDesignatorList.length}) | size={fastUmToMmString b.boardWUm}x{fastUmToMmString b.boardHUm}mm | turnkey_cost=${fastUmToMmString (costUusd / 1000)}"
    return true

/-- Validate and emit a universal multi-layer Gerber X2 + Excellon + Manifest bundle to `dirPath`. -/
def emitUniversalMultiLayerSpecToDir (label : String) (spec : UniversalMultiLayerSpec)
    (dirPath : System.FilePath) (makeZip : Bool) : IO Bool := do
  match compileUniversalMultiLayerSpec spec with
  | .error msg =>
    IO.eprintln s!"ERROR [UniversalSpec] '{label}': {msg}"
    return false
  | .ok files =>
    IO.FS.createDirAll dirPath
    let mut zipEntries : List (String × ByteArray) := []
    for (fname, content) in files do
      IO.FS.writeFile (dirPath / fname) content
      if fname != "universal_manifest.json" then
        zipEntries := zipEntries ++ [(fname, content.toUTF8)]
    if makeZip then
      let zipBytes := buildStoredZipArchive zipEntries
      IO.FS.writeBinFile (dirPath / "JLCPCB_GERBER_DRILL.zip") zipBytes
    IO.println s!"[OK] {label} -> {dirPath} | layers={spec.numLayers} (sig={spec.signalLayerMap.length}, planes={spec.planeLayers.length}) | BGA={spec.bgaRows}x{spec.bgaCols} ({spec.bgaBallCount} balls, {spec.bgaPairCount} pairs O(1)) | channels={spec.channelCount} | comps={spec.totalComponentCount} | pads={spec.totalPadCount} | size={fastUmToMmString spec.boardWidthUm}x{fastUmToMmString spec.boardHeightUm}mm | files={files.length}"
    return true

/-- Validate and apply `(lcscPart, newUnitMicroUsd, newFeederMicroUsd)` pricing overrides strictly:
    rejects unknown / misspelled LCSC SKUs instead of silently leaving catalog pricing unchanged! -/
def applyCatalogCostOverridesStrict (baseCat : List OrderableCotsPart)
    (overrides : List (String × Nat × Nat)) : Except String (List OrderableCotsPart) :=
  overrides.foldlM (fun cat (lcsc, newUnit, newFeeder) =>
    if !(cat.any (fun p => p.lcscPart == lcsc)) then
      .error s!"Unknown LCSC SKU '{lcsc}' in catalog override (not present in active catalog)."
    else
      .ok (cat.map fun p =>
        if p.lcscPart == lcsc then
          { p with
            unitMicroUsd   := newUnit
            feederMicroUsd := newFeeder
            isBasicJlcpcb  := (newFeeder == 0) }
        else p)) baseCat

/-- Backwards-compatible non-throwing wrapper for verified in-memory tests. -/
def applyCatalogCostOverrides (baseCat : List OrderableCotsPart)
    (overrides : List (String × Nat × Nat)) : List OrderableCotsPart :=
  match applyCatalogCostOverridesStrict baseCat overrides with
  | .ok cat => cat
  | .error _ => baseCat

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '#'

/-- Strip Lean `--` line comments, nested `/- ... -/` block comments, character literals (`'"'`, `'\''`, `'\xHH'`, `'\uHHHH'`, `'a'`),
    and double-quoted string literals so the lexical token validator inspects strictly executable Lean code.
    Returns `(codeOnly, hasRawOrInterpStr, hasUnclosed)` — rejecting raw strings (`r#"..."#`, `r##"..."##`),
    interpolated strings (`s!"..."`, `m!"..."`, `f!"..."`), and unclosed strings/block comments outright! -/
private def stripLeanCommentsAndStringsGo :
    Nat → Nat → Bool → Bool → Bool → Bool → List Char → List Char → (List Char × Bool × Bool)
  | 0, blockDepth, _, inStr, _, hasInterp, _, acc =>
    (acc.reverse, hasInterp, inStr || blockDepth > 0)
  | _ + 1, blockDepth, _, inStr, _, hasInterp, [], acc =>
    (acc.reverse, hasInterp, inStr || blockDepth > 0)
  | fuel + 1, blockDepth, inLine, inStr, prevIdent, hasInterp, c :: rest, acc =>
    if inLine then
      if c == '\n' then
        stripLeanCommentsAndStringsGo fuel blockDepth false false false hasInterp rest ('\n' :: acc)
      else
        stripLeanCommentsAndStringsGo fuel blockDepth true false false hasInterp rest acc
    else if inStr then
      if c == '\\' then
        match rest with
        | [] => (acc.reverse, hasInterp, true)
        | _ :: rest2 => stripLeanCommentsAndStringsGo fuel blockDepth false true false hasInterp rest2 acc
      else if c == '"' then
        stripLeanCommentsAndStringsGo fuel blockDepth false false false hasInterp rest (' ' :: acc)
      else
        stripLeanCommentsAndStringsGo fuel blockDepth false true false hasInterp rest acc
    else if blockDepth > 0 then
      match c, rest with
      | '/', '-' :: rest2 => stripLeanCommentsAndStringsGo fuel (blockDepth + 1) false false false hasInterp rest2 acc
      | '-', '/' :: rest2 => stripLeanCommentsAndStringsGo fuel (blockDepth - 1) false false false hasInterp rest2 (' ' :: acc)
      | '\n', _ => stripLeanCommentsAndStringsGo fuel blockDepth false false false hasInterp rest ('\n' :: acc)
      | _, _ => stripLeanCommentsAndStringsGo fuel blockDepth false false false hasInterp rest acc
    else
      match c, rest with
      | '-', '-' :: rest2 => stripLeanCommentsAndStringsGo fuel 0 true false false hasInterp rest2 (' ' :: acc)
      | '/', '-' :: rest2 => stripLeanCommentsAndStringsGo fuel 1 false false false hasInterp rest2 (' ' :: acc)
      | '!', '"' :: rest2 => stripLeanCommentsAndStringsGo fuel 0 false true false true rest2 (' ' :: acc)
      | '#', '"' :: rest2 => stripLeanCommentsAndStringsGo fuel 0 false true false true rest2 (' ' :: acc)
      | '"', _ => stripLeanCommentsAndStringsGo fuel 0 false true false hasInterp rest (' ' :: acc)
      | '\'', '\\' :: 'u' :: _ :: _ :: _ :: _ :: '\'' :: rest6 =>
        if !prevIdent then
          stripLeanCommentsAndStringsGo fuel 0 false false false hasInterp rest6 (' ' :: acc)
        else
          stripLeanCommentsAndStringsGo fuel 0 false false true hasInterp rest (c :: acc)
      | '\'', '\\' :: 'x' :: _ :: _ :: '\'' :: rest4 =>
        if !prevIdent then
          stripLeanCommentsAndStringsGo fuel 0 false false false hasInterp rest4 (' ' :: acc)
        else
          stripLeanCommentsAndStringsGo fuel 0 false false true hasInterp rest (c :: acc)
      | '\'', '\\' :: _ :: '\'' :: rest3 =>
        if !prevIdent then
          stripLeanCommentsAndStringsGo fuel 0 false false false hasInterp rest3 (' ' :: acc)
        else
          stripLeanCommentsAndStringsGo fuel 0 false false true hasInterp rest (c :: acc)
      | '\'', ch :: '\'' :: rest2 =>
        if !prevIdent && ch != '\'' && ch != '\n' && ch != '\\' then
          stripLeanCommentsAndStringsGo fuel 0 false false false hasInterp rest2 (' ' :: acc)
        else
          stripLeanCommentsAndStringsGo fuel 0 false false true hasInterp rest (c :: acc)
      | _, _ =>
        stripLeanCommentsAndStringsGo fuel 0 false false (isIdentChar c) hasInterp rest (c :: acc)

private def stripLeanCommentsAndStrings (src : String) : (String × Bool × Bool) :=
  let cs := src.data
  let (out, hasInterp, hasUnclosed) :=
    stripLeanCommentsAndStringsGo (cs.length + 1) 0 false false false false cs []
  (String.mk out, hasInterp, hasUnclosed)

/-- Strip Lean `--` line comments and nested `/- ... -/` block comments while preserving
    string and character literals verbatim (so `import` lines inside comments are never hoisted!). -/
private def stripLeanCommentsKeepStringsGo :
    Nat → Nat → Bool → Bool → Bool → List Char → List Char → List Char
  | 0, _, _, _, _, _, acc => acc.reverse
  | _ + 1, _, _, _, _, [], acc => acc.reverse
  | fuel + 1, blockDepth, inLine, inStr, prevIdent, c :: rest, acc =>
    if inLine then
      if c == '\n' then stripLeanCommentsKeepStringsGo fuel blockDepth false false false rest ('\n' :: acc)
      else stripLeanCommentsKeepStringsGo fuel blockDepth true false false rest acc
    else if inStr then
      if c == '\\' then
        match rest with
        | [] => (c :: acc).reverse
        | esc :: rest2 => stripLeanCommentsKeepStringsGo fuel blockDepth false true false rest2 (esc :: c :: acc)
      else if c == '"' then
        stripLeanCommentsKeepStringsGo fuel blockDepth false false false rest (c :: acc)
      else
        stripLeanCommentsKeepStringsGo fuel blockDepth false true false rest (c :: acc)
    else if blockDepth > 0 then
      match c, rest with
      | '/', '-' :: rest2 => stripLeanCommentsKeepStringsGo fuel (blockDepth + 1) false false false rest2 acc
      | '-', '/' :: rest2 => stripLeanCommentsKeepStringsGo fuel (blockDepth - 1) false false false rest2 (' ' :: acc)
      | '\n', _ => stripLeanCommentsKeepStringsGo fuel blockDepth false false false rest ('\n' :: acc)
      | _, _ => stripLeanCommentsKeepStringsGo fuel blockDepth false false false rest acc
    else
      match c, rest with
      | '-', '-' :: rest2 => stripLeanCommentsKeepStringsGo fuel 0 true false false rest2 (' ' :: acc)
      | '/', '-' :: rest2 => stripLeanCommentsKeepStringsGo fuel 1 false false false rest2 (' ' :: acc)
      | '"', _ => stripLeanCommentsKeepStringsGo fuel 0 false true false rest (c :: acc)
      | '\'', '\\' :: 'u' :: h1 :: h2 :: h3 :: h4 :: '\'' :: rest6 =>
        if !prevIdent then
          stripLeanCommentsKeepStringsGo fuel 0 false false false rest6 ('\'' :: h4 :: h3 :: h2 :: h1 :: 'u' :: '\\' :: '\'' :: acc)
        else
          stripLeanCommentsKeepStringsGo fuel 0 false false true rest (c :: acc)
      | '\'', '\\' :: 'x' :: h1 :: h2 :: '\'' :: rest4 =>
        if !prevIdent then
          stripLeanCommentsKeepStringsGo fuel 0 false false false rest4 ('\'' :: h2 :: h1 :: 'x' :: '\\' :: '\'' :: acc)
        else
          stripLeanCommentsKeepStringsGo fuel 0 false false true rest (c :: acc)
      | '\'', '\\' :: esc :: '\'' :: rest3 =>
        if !prevIdent then
          stripLeanCommentsKeepStringsGo fuel 0 false false false rest3 ('\'' :: esc :: '\\' :: '\'' :: acc)
        else
          stripLeanCommentsKeepStringsGo fuel 0 false false true rest (c :: acc)
      | '\'', ch :: '\'' :: rest2 =>
        if !prevIdent && ch != '\'' && ch != '\n' && ch != '\\' then
          stripLeanCommentsKeepStringsGo fuel 0 false false false rest2 ('\'' :: ch :: '\'' :: acc)
        else
          stripLeanCommentsKeepStringsGo fuel 0 false false true rest (c :: acc)
      | _, _ =>
        stripLeanCommentsKeepStringsGo fuel 0 false false (isIdentChar c) rest (c :: acc)

private def stripLeanCommentsKeepStrings (src : String) : String :=
  let cs := src.data
  String.mk (stripLeanCommentsKeepStringsGo (cs.length + 1) 0 false false false cs [])

private def tokenizeLeanIdentsGo : List Char → List Char → List String → List String
  | [], cur, acc =>
    let acc' := if cur.isEmpty then acc else String.mk cur.reverse :: acc
    acc'.reverse
  | c :: rest, cur, acc =>
    if isIdentChar c then
      tokenizeLeanIdentsGo rest (c :: cur) acc
    else
      let acc' := if cur.isEmpty then acc else String.mk cur.reverse :: acc
      tokenizeLeanIdentsGo rest [] acc'

private def tokenizeLeanIdents (code : String) : List String :=
  tokenizeLeanIdentsGo code.data [] []

private def isAllowedSpecImportLine (line : String) : Bool :=
  let trimmed := line.trim
  if !trimmed.startsWith "import " then true
  else
    let target := (trimmed.drop 7).trim
    target.startsWith "FieldLean.Hardware.TurnkeyPcba" &&
    !(containsSubstr target " ") && !(containsSubstr target "\t")

/-- Defense-in-depth lexical token & import-allowlist filter for `--lean-spec` files:
    1. Rejects unclosed strings/block comments, interpolated strings (`s!"..."`, `m!"..."`, `f!"..."`),
       guillemet identifier obfuscation (`«`, `»`), and arbitrary attributes (`@[`),
    2. Handles character literals (`'"'`, `'\''`) properly so `'"'` can never disguise trailing code as a string,
    3. Enforces strict `import` allowlisting (`FieldLean.Hardware.TurnkeyPcba*` only — blocks `import Lean`, `Std`, `Init`),
    4. Tokenizes code outside comments/strings and rejects all `IO`, `BaseIO`, `EIO`, `EST`, `ST`, `RealWorld`,
       `Task`, `System`, `Process`, `FS`, `FilePath`, `unsafe`, `extern`, `implemented_by`, `axiom`, `opaque`,
       `sorry`, `native_decide`, `elab`, `macro`, `syntax`, `initialize`, `run_cmd`, `run_meta`, `set_option`,
       `namespace`, `section`, `end`, `dbg_trace`, `dbgTrace`, `panic`, `#eval`, `#guard`, and Lean metaprogramming
       tokens regardless of whitespace or newlines!
    Note: `--lean-spec` executes local Lean code and is for trusted developer specs; use `--spec-json`
    for untrusted inputs! -/
def validatePureUserLeanSpecSource (src : String) : Option String :=
  let (codeOnly, hasInterpStr, hasUnclosed) := stripLeanCommentsAndStrings src
  if hasUnclosed then
    some "unclosed string literal or block comment"
  else if hasInterpStr then
    some "raw or interpolated string literal (#\" / !\")"
  else
    let rawForbidden : List String := [ "«", "»", "@[", "#\"" ]
    match rawForbidden.find? (fun tok => containsSubstr codeOnly tok) with
    | some bad => some bad
    | none =>
      match (codeOnly.splitOn "\n").find? (fun ln => !(isAllowedSpecImportLine ln)) with
      | some badImp => some s!"disallowed import '{badImp.trim}'"
      | none =>
        let forbiddenTokens : List String :=
          [ "IO", "BaseIO", "EIO", "EST", "ST", "RealWorld", "Task",
            "System", "Process", "FS", "FilePath", "unsafe", "extern", "implemented_by",
            "export", "axiom", "opaque", "sorry", "admit", "native_decide", "main",
            "elab", "elab_rules", "macro", "macro_rules", "syntax", "declare_syntax_cat",
            "initialize", "builtin_initialize", "init", "run_cmd", "run_meta", "set_option",
            "attribute", "local", "scoped", "Lean", "Meta", "Elab", "Command", "Term", "Tactic",
            "runIO", "unsafeIO", "dbg_trace", "dbgTrace", "dbgTraceIfShared",
            "panic", "panicWithPos", "unreachable", "lcProof", "namespace", "section", "end",
            "open_locale", "partial", "noncomputable",
            "#eval", "#guard", "#guard_msgs", "#check", "#print", "#reduce", "#synth", "#align", "#exit" ]
        let toks := tokenizeLeanIdents codeOnly
        toks.find? (fun t => forbiddenTokens.contains t)

private def splitImportAndBodyLines (src : String) : List String × List String :=
  let cleanSrc := stripLeanCommentsKeepStrings src
  let lines := cleanSrc.splitOn "\n"
  let (imps, body) :=
    lines.foldl (fun (ia, ba) ln =>
      if ln.trim.startsWith "import " then (ia ++ [ln], ba) else (ia, ba ++ [ln])) ([], [])
  (imps, body)

/-- Execute a trusted local user `.lean` file defining `userInputCatalog : List OrderableCotsPart`
    and `userTurnkeySpec : SystemGraphSpec`, isolated in a private sandbox namespace, emitting
    ready-to-order manufacturing files into `dirPath` via the shared `renderTurnkeySignoffJson`. -/
def compileLiteralUserLeanSpecFile (leanSpecPath : System.FilePath)
    (dirPath : System.FilePath) (makeZip : Bool) : IO Bool := do
  let userSrc ← IO.FS.readFile leanSpecPath
  match validatePureUserLeanSpecSource userSrc with
  | some badTok =>
    IO.eprintln s!"ERROR: Rejected unsafe token '{badTok}' in --lean-spec '{leanSpecPath}' (pure specification only; use --spec-json for untrusted data)."
    return false
  | none =>
  IO.FS.createDirAll dirPath
  let stamp ← IO.monoNanosNow
  let runnerPath := dirPath / s!"_turnkey_user_spec_runner_{stamp}.lean"
  let (impLines, bodyLines) := splitImportAndBodyLines userSrc
  let hasComplexImp := impLines.any (fun ln => ln.trim == "import FieldLean.Hardware.TurnkeyPcbaComplexSystems")
  let finalImports :=
    if hasComplexImp then impLines
    else "import FieldLean.Hardware.TurnkeyPcbaComplexSystems" :: impLines
  let driverCode :=
    String.intercalate "\n" finalImports ++ "\n\n" ++
    "namespace _FieldLeanUserSpecSandbox\n" ++
    String.intercalate "\n" bodyLines ++ "\n" ++
    "end _FieldLeanUserSpecSandbox\n\n" ++
    "def main (args : List String) : IO UInt32 := do\n" ++
    "  let outDir := System.FilePath.mk (match args with | d :: _ => d | [] => \".\")\n" ++
    "  match AxiomaticCircuits.TurnkeyPcba.compileComplexSystemWithCatalog _FieldLeanUserSpecSandbox.userInputCatalog _FieldLeanUserSpecSandbox.userTurnkeySpec with\n" ++
    "  | none =>\n" ++
    "    IO.eprintln \"ERROR: Turnkey synthesis / 7-gate industry signoff rejected user .lean specification.\"\n" ++
    "    return 1\n" ++
    "  | some bundle =>\n" ++
    "    IO.FS.createDirAll outDir\n" ++
    "    for (fname, content) in bundle.allOutputFiles do\n" ++
    "      IO.FS.writeFile (outDir / fname) content\n" ++
    "    IO.FS.writeFile (outDir / \"signoff_certificate.json\") (AxiomaticCircuits.TurnkeyPcba.renderTurnkeySignoffJson \"user_custom_lean\" bundle)\n" ++
    "    let b := bundle.routedBoard\n" ++
    "    let costUusd := AxiomaticCircuits.TurnkeyPcba.schemDynamicTurnkeyCostMicroUsd b.schem\n" ++
    "    let fmt := AxiomaticCircuits.TurnkeyPcba.fastUmToMmString\n" ++
    "    let arch := AxiomaticCircuits.TurnkeyPcba.archKindToJsonString b.schem.archKind\n" ++
    "    IO.println s!\"[OK] user_custom_lean -> {outDir} | arch={arch} | comps={b.placedComps.length} (SMD={bundle.cplDesignatorList.length}) | size={fmt b.boardWUm}x{fmt b.boardHUm}mm | turnkey_cost=${fmt (costUusd / 1000)}\"\n" ++
    "    return 0\n"
  IO.FS.writeFile runnerPath driverCode
  let out ←
    try
      IO.Process.output {
        cmd  := "lake"
        args := #["env", "lean", "--tstack=131072", "--run", runnerPath.toString, dirPath.toString]
      }
    finally
      try IO.FS.removeFile runnerPath catch _ => pure ()
  if !out.stdout.isEmpty then
    IO.print out.stdout
  if out.exitCode != 0 then
    IO.eprintln s!"ERROR executing --lean-spec '{leanSpecPath}':\n{out.stderr}"
    return false
  if makeZip then
    let zOk ← packageJlcpcbGerberDrillZip dirPath
    if !zOk then return false
  return true

/-- Pure-Lean structurally recursive RFC 8259 JSON AST & parser (`0` `partial def`, `0` shells)
    for `--spec-json <file>`: strictly validates syntax, string escapes (`\"`, `\\`, `\n`, `\t`, `\uXXXX`),
    non-negative integers, nested objects/arrays, and rejects malformed JSON or trailing garbage! -/
inductive SpecJsonVal where
  | jNull
  | jBool (b : Bool)
  | jNat  (n : Nat)
  | jStr  (s : String)
  | jArr  (xs : List SpecJsonVal)
  | jObj  (kvs : List (String × SpecJsonVal))
deriving Repr

private def jsonSkipWs : List Char → List Char
  | ' ' :: cs  => jsonSkipWs cs
  | '\t' :: cs => jsonSkipWs cs
  | '\n' :: cs => jsonSkipWs cs
  | '\r' :: cs => jsonSkipWs cs
  | cs         => cs

private def jsonHexDigitVal (c : Char) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v && v ≤ 57 then some (v - 48)
  else if 65 ≤ v && v ≤ 70 then some (v - 55)
  else if 97 ≤ v && v ≤ 102 then some (v - 87)
  else none

private def jsonParseStringGo : List Char → List Char → Except String (String × List Char)
  | [], _ => .error "Unterminated JSON string literal."
  | '"' :: rest, acc => .ok (String.mk acc.reverse, rest)
  | '\\' :: esc :: rest, acc =>
    match esc with
    | '"'  => jsonParseStringGo rest ('"' :: acc)
    | '\\' => jsonParseStringGo rest ('\\' :: acc)
    | '/'  => jsonParseStringGo rest ('/' :: acc)
    | 'b'  => jsonParseStringGo rest ('\x08' :: acc)
    | 'f'  => jsonParseStringGo rest ('\x0c' :: acc)
    | 'n'  => jsonParseStringGo rest ('\n' :: acc)
    | 'r'  => jsonParseStringGo rest ('\r' :: acc)
    | 't'  => jsonParseStringGo rest ('\t' :: acc)
    | 'u'  =>
      match rest with
      | h1 :: h2 :: h3 :: h4 :: rest4 =>
        match jsonHexDigitVal h1, jsonHexDigitVal h2, jsonHexDigitVal h3, jsonHexDigitVal h4 with
        | some d1, some d2, some d3, some d4 =>
          let code := ((d1 * 16 + d2) * 16 + d3) * 16 + d4
          if 0xD800 ≤ code && code ≤ 0xDFFF then
            .error "Invalid UTF-16 surrogate code point in JSON string."
          else
            jsonParseStringGo rest4 (Char.ofNat code :: acc)
        | _, _, _, _ => .error "Invalid \\uXXXX hex escape in JSON string."
      | _ => .error "Truncated \\uXXXX escape in JSON string."
    | other => .error s!"Unsupported escape sequence '\\{other}' in JSON string."
  | ['\\'], _ => .error "Trailing backslash in JSON string."
  | c :: rest, acc =>
    if c.toNat < 32 then .error "Unescaped control character in JSON string."
    else jsonParseStringGo rest (c :: acc)

private def jsonParseNatGo : List Char → Nat → (Nat × List Char)
  | c :: rest, acc =>
    if c.isDigit then jsonParseNatGo rest (acc * 10 + (c.toNat - 48))
    else (acc, c :: rest)
  | [], acc => (acc, [])

private def jsonParseValGo : Nat → List Char → Except String (SpecJsonVal × List Char)
  | 0, _ => .error "JSON nesting/input depth exceeded."
  | fuel + 1, cs =>
    match jsonSkipWs cs with
    | [] => .error "Unexpected end of JSON input."
    | '"' :: rest => do
      let (s, rest') ← jsonParseStringGo rest []
      .ok (.jStr s, rest')
    | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.jBool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.jBool false, rest)
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.jNull, rest)
    | '[' :: rest =>
      let rest0 := jsonSkipWs rest
      match rest0 with
      | ']' :: rest1 => .ok (.jArr [], rest1)
      | _ => jsonParseArrElems fuel rest0 []
    | '{' :: rest =>
      let rest0 := jsonSkipWs rest
      match rest0 with
      | '}' :: rest1 => .ok (.jObj [], rest1)
      | _ => jsonParseObjPairs fuel rest0 []
    | c :: rest =>
      if c.isDigit then
        let leadZeroErr :=
          if c == '0' then
            match rest with
            | d :: _ => d.isDigit
            | [] => false
          else false
        if leadZeroErr then
          .error "Leading zeros are not permitted in RFC 8259 JSON integers."
        else
          let (n, rest') := jsonParseNatGo rest (c.toNat - 48)
          match rest' with
          | '.' :: _ => .error "Floating-point numbers are not supported in integer PCBA JSON specs."
          | 'e' :: _ | 'E' :: _ => .error "Scientific notation is not supported in integer PCBA JSON specs."
          | _ => .ok (.jNat n, rest')
      else
        .error s!"Unexpected JSON token starting with '{c}'."
where
  jsonParseArrElems : Nat → List Char → List SpecJsonVal → Except String (SpecJsonVal × List Char)
    | 0, _, _ => .error "JSON array length/depth limit exceeded."
    | fuel + 1, cs, acc => do
      let (v, rest1) ← jsonParseValGo fuel cs
      match jsonSkipWs rest1 with
      | ',' :: rest2 => jsonParseArrElems fuel rest2 (v :: acc)
      | ']' :: rest2 => .ok (.jArr (v :: acc).reverse, rest2)
      | _ => .error "Expected ',' or ']' in JSON array."
  jsonParseObjPairs : Nat → List Char → List (String × SpecJsonVal) → Except String (SpecJsonVal × List Char)
    | 0, _, _ => .error "JSON object field limit exceeded."
    | fuel + 1, cs, acc =>
      match jsonSkipWs cs with
      | '"' :: rest0 => do
        let (key, rest1) ← jsonParseStringGo rest0 []
        if acc.any (fun kv => kv.1 == key) then
          .error s!"Duplicate JSON key '{key}'."
        else
          match jsonSkipWs rest1 with
          | ':' :: rest2 => do
            let (v, rest3) ← jsonParseValGo fuel rest2
            match jsonSkipWs rest3 with
            | ',' :: rest4 => jsonParseObjPairs fuel rest4 ((key, v) :: acc)
            | '}' :: rest4 => .ok (.jObj ((key, v) :: acc).reverse, rest4)
            | _ => .error s!"Expected ',' or '}}' after JSON field '{key}'."
          | _ => .error s!"Expected ':' after JSON key '{key}'."
      | _ => .error "Expected quoted string key in JSON object."

def parseStrictSpecJson (txt : String) : Except String SpecJsonVal := do
  let cs := txt.data
  let (v, rest) ← jsonParseValGo (cs.length + 16) cs
  match jsonSkipWs rest with
  | [] => .ok v
  | c :: _ => .error s!"Unexpected trailing character '{c}' after JSON document."

private def jsonObjLookup (kvs : List (String × SpecJsonVal)) (key : String) : Option SpecJsonVal :=
  match kvs.find? (fun kv => kv.1 == key) with
  | some (_, v) => some v
  | none => none

private def jsonObjGetStr (kvs : List (String × SpecJsonVal)) (key : String) : Except String (Option String) :=
  match jsonObjLookup kvs key with
  | none => .ok none
  | some (.jStr s) => .ok (some s)
  | some _ => .error s!"JSON field '{key}' must be a string."

private def jsonObjGetNat (kvs : List (String × SpecJsonVal)) (key : String) : Except String (Option Nat) :=
  match jsonObjLookup kvs key with
  | none => .ok none
  | some (.jNat n) => .ok (some n)
  | some _ => .error s!"JSON field '{key}' must be a non-negative integer."

private def jsonRejectUnknownKeys (ctx : String) (allowed : List String)
    (kvs : List (String × SpecJsonVal)) : Except String Unit :=
  match kvs.find? (fun kv => !(allowed.contains kv.1)) with
  | some (badKey, _) => .error s!"Unknown JSON field '{badKey}' in {ctx}."
  | none => .ok ()

private def powerReqJsonKeys : List String :=
  [ "vInMinMv", "vInMaxMv", "vOutTargetMv", "vOutTolPermille", "iLoadMaxMa", "vRippleMaxMv", "tAmbMaxC" ]

private def netlistJsonKeys : List String :=
  [ "name", "boardTitle", "tAmbMaxC", "nets", "components", "electrical_checks" ]

private def universalJsonKeys : List String :=
  [ "name", "boardTitle", "numLayers", "boardWidthUm", "boardHeightUm"
  , "bgaRows", "bgaCols", "bgaPitchUm", "bgaBallUm", "bgaClearUm"
  , "bgaOriginX", "bgaOriginY"
  , "channelCount", "channelStrideUm", "channelProtoWidthUm"
  , "channelOriginX", "channelOriginY", "channelCompsPerCopy"
  , "signalLayerMap", "planeLayers" ]

private def jsonParseNatList : List SpecJsonVal → Except String (List Nat)
  | [] => .ok []
  | (.jNat n) :: rest => do
    let tl ← jsonParseNatList rest
    .ok (n :: tl)
  | _ :: _ => .error "Expected array of non-negative integers."

private def jsonObjGetNatList (kvs : List (String × SpecJsonVal)) (key : String) :
    Except String (Option (List Nat)) :=
  match jsonObjLookup kvs key with
  | none => .ok none
  | some (.jArr xs) => do
    let ns ← jsonParseNatList xs
    .ok (some ns)
  | some _ => .error s!"JSON field '{key}' must be an array of non-negative integers."

private def jsonParseUniversalSpecObj (topName : Option String)
    (uKvs : List (String × SpecJsonVal)) : Except String (String × UniversalMultiLayerSpec) := do
  let base := specBga1024EightLayer64Ch
  let label := (← jsonObjGetStr uKvs "name").getD (topName.getD "json_universal_board")
  let title := (← jsonObjGetStr uKvs "boardTitle").getD base.boardTitle
  let numLayers := (← jsonObjGetNat uKvs "numLayers").getD base.numLayers
  let boardW := (← jsonObjGetNat uKvs "boardWidthUm").getD base.boardWidthUm
  let boardH := (← jsonObjGetNat uKvs "boardHeightUm").getD base.boardHeightUm
  let bgaRows := (← jsonObjGetNat uKvs "bgaRows").getD base.bgaRows
  let bgaCols := (← jsonObjGetNat uKvs "bgaCols").getD base.bgaCols
  let bgaPitch : Int := match ← jsonObjGetNat uKvs "bgaPitchUm" with
    | some n => Int.ofNat n
    | none => base.bgaPitchUm
  let bgaBall : Int := match ← jsonObjGetNat uKvs "bgaBallUm" with
    | some n => Int.ofNat n
    | none => base.bgaBallUm
  let bgaClear : Int := match ← jsonObjGetNat uKvs "bgaClearUm" with
    | some n => Int.ofNat n
    | none => base.bgaClearUm
  let bgaOx : Int := match ← jsonObjGetNat uKvs "bgaOriginX" with
    | some n => Int.ofNat n
    | none => base.bgaOriginX
  let bgaOy : Int := match ← jsonObjGetNat uKvs "bgaOriginY" with
    | some n => Int.ofNat n
    | none => base.bgaOriginY
  let chCnt := (← jsonObjGetNat uKvs "channelCount").getD base.channelCount
  let chStride : Int := match ← jsonObjGetNat uKvs "channelStrideUm" with
    | some n => Int.ofNat n
    | none => base.channelStrideUm
  let chProtoW : Int := match ← jsonObjGetNat uKvs "channelProtoWidthUm" with
    | some n => Int.ofNat n
    | none => base.channelProtoWidthUm
  let chOx : Int := match ← jsonObjGetNat uKvs "channelOriginX" with
    | some n => Int.ofNat n
    | none => base.channelOriginX
  let chOy : Int := match ← jsonObjGetNat uKvs "channelOriginY" with
    | some n => Int.ofNat n
    | none => base.channelOriginY
  let chComps := (← jsonObjGetNat uKvs "channelCompsPerCopy").getD base.channelCompsPerCopy
  let sigLayers := (← jsonObjGetNatList uKvs "signalLayerMap").getD (defaultUniversalSignalLayers numLayers)
  let plnLayers := (← jsonObjGetNatList uKvs "planeLayers").getD (defaultUniversalPlaneLayers numLayers)
  .ok (label,
    { boardTitle          := title
      numLayers           := numLayers
      boardWidthUm        := boardW
      boardHeightUm       := boardH
      bgaRows             := bgaRows
      bgaCols             := bgaCols
      bgaPitchUm          := bgaPitch
      bgaBallUm           := bgaBall
      bgaClearUm          := bgaClear
      bgaOriginX          := bgaOx
      bgaOriginY          := bgaOy
      channelCount        := chCnt
      channelStrideUm     := chStride
      channelProtoWidthUm := chProtoW
      channelOriginX      := chOx
      channelOriginY      := chOy
      channelCompsPerCopy := chComps
      signalLayerMap      := sigLayers
      planeLayers         := plnLayers
      physicsBlock        := base.physicsBlock })

private def jsonReqStr (ctx : String) (kvs : List (String × SpecJsonVal)) (key : String) :
    Except String String := do
  match ← jsonObjGetStr kvs key with
  | some s => .ok s
  | none   => .error s!"Missing required string field '{key}' in {ctx}."

private def jsonReqNat (ctx : String) (kvs : List (String × SpecJsonVal)) (key : String) :
    Except String Nat := do
  match ← jsonObjGetNat kvs key with
  | some n => .ok n
  | none   => .error s!"Missing required integer field '{key}' in {ctx}."

private def jsonParseSchemNets : List SpecJsonVal → Except String (List SchemNet)
  | [] => .ok []
  | (.jObj kvs) :: rest => do
    jsonRejectUnknownKeys "nets entry" ["netId", "netName", "vPeakMv", "iPeakMa"] kvs
    let netId   ← jsonReqNat "nets entry" kvs "netId"
    let netName ← jsonReqStr "nets entry" kvs "netName"
    let vPeakMv := (← jsonObjGetNat kvs "vPeakMv").getD 0
    let iPeakMa := (← jsonObjGetNat kvs "iPeakMa").getD 0
    let tail    ← jsonParseSchemNets rest
    .ok ({ netId := netId, netName := netName, vPeakMv := vPeakMv, iPeakMa := iPeakMa } :: tail)
  | _ :: _ => .error "Each entry of 'nets' must be a JSON object."

private def jsonParsePinNets : List SpecJsonVal → Except String (List (Nat × Nat))
  | [] => .ok []
  | (.jArr [.jNat pin, .jNat nid]) :: rest => do
    let tail ← jsonParsePinNets rest
    .ok ((pin, nid) :: tail)
  | (.jObj kvs) :: rest => do
    jsonRejectUnknownKeys "pinNets entry" ["pin", "netId"] kvs
    let pin  ← jsonReqNat "pinNets entry" kvs "pin"
    let nid  ← jsonReqNat "pinNets entry" kvs "netId"
    let tail ← jsonParsePinNets rest
    .ok ((pin, nid) :: tail)
  | _ :: _ =>
    .error "Each entry of 'pinNets' must be a 2-integer array [pin, netId] or object {\"pin\": p, \"netId\": n}."

private def jsonParseArbitraryComps : List SpecJsonVal → Except String (List ArbitraryCompSpec)
  | [] => .ok []
  | (.jObj kvs) :: rest => do
    jsonRejectUnknownKeys "components entry"
      ["refDes", "lcscPart", "pinNets", "vOpPeakMv", "iOpPeakMa", "pOpPeakMw"] kvs
    let refDes    ← jsonReqStr "components entry" kvs "refDes"
    let lcscPart  ← jsonReqStr s!"component '{refDes}'" kvs "lcscPart"
    let pinNets ← match jsonObjLookup kvs "pinNets" with
      | some (.jArr xs) => jsonParsePinNets xs
      | some _ => .error s!"Field 'pinNets' in component '{refDes}' must be a JSON array."
      | none   => .error s!"Component '{refDes}' is missing required array field 'pinNets'."
    let vOpPeakMv ← jsonReqNat s!"component '{refDes}'" kvs "vOpPeakMv"
    let iOpPeakMa ← jsonReqNat s!"component '{refDes}'" kvs "iOpPeakMa"
    let pOpPeakMw ← jsonReqNat s!"component '{refDes}'" kvs "pOpPeakMw"
    let tail      ← jsonParseArbitraryComps rest
    .ok ({ refDes := refDes, lcscPart := lcscPart, pinNets := pinNets
           vOpPeakMv := vOpPeakMv, iOpPeakMa := iOpPeakMa, pOpPeakMw := pOpPeakMw } :: tail)
  | _ :: _ => .error "Each entry of 'components' must be a JSON object."

private def jsonParseElectricalChecks : List SpecJsonVal → Except String (List ArbitraryElectricalCheck)
  | [] => .ok []
  | (.jObj kvs) :: rest => do
    let kind ← jsonReqStr "electrical_checks entry" kvs "kind"
    let lbl  ← jsonReqStr s!"electrical_checks ({kind})" kvs "label"
    let chk ←
      if kind == "quarticKharitonov" then do
        jsonRejectUnknownKeys "quarticKharitonov check"
          ["kind", "label", "a4Lo", "a4Hi", "a3Lo", "a3Hi", "a2Lo", "a2Hi", "a1Lo", "a1Hi", "a0Lo", "a0Hi"] kvs
        let a4Lo ← jsonReqNat "quarticKharitonov" kvs "a4Lo"
        let a4Hi ← jsonReqNat "quarticKharitonov" kvs "a4Hi"
        let a3Lo ← jsonReqNat "quarticKharitonov" kvs "a3Lo"
        let a3Hi ← jsonReqNat "quarticKharitonov" kvs "a3Hi"
        let a2Lo ← jsonReqNat "quarticKharitonov" kvs "a2Lo"
        let a2Hi ← jsonReqNat "quarticKharitonov" kvs "a2Hi"
        let a1Lo ← jsonReqNat "quarticKharitonov" kvs "a1Lo"
        let a1Hi ← jsonReqNat "quarticKharitonov" kvs "a1Hi"
        let a0Lo ← jsonReqNat "quarticKharitonov" kvs "a0Lo"
        let a0Hi ← jsonReqNat "quarticKharitonov" kvs "a0Hi"
        .ok (.quarticKharitonov lbl a4Lo a4Hi a3Lo a3Hi a2Lo a2Hi a1Lo a1Hi a0Lo a0Hi)
      else if kind == "cubicRouth" then do
        jsonRejectUnknownKeys "cubicRouth check" ["kind", "label", "a3Hi", "a2Lo", "a1Lo", "a0Hi"] kvs
        let a3Hi ← jsonReqNat "cubicRouth" kvs "a3Hi"
        let a2Lo ← jsonReqNat "cubicRouth" kvs "a2Lo"
        let a1Lo ← jsonReqNat "cubicRouth" kvs "a1Lo"
        let a0Hi ← jsonReqNat "cubicRouth" kvs "a0Hi"
        .ok (.cubicRouth lbl a3Hi a2Lo a1Lo a0Hi)
      else if kind == "dividerRatio" then do
        jsonRejectUnknownKeys "dividerRatio check"
          ["kind", "label", "rTopRef", "rBotRef", "vRefMinMv", "vRefMaxMv", "vOutMinMv", "vOutMaxMv"] kvs
        let rTopRef   ← jsonReqStr "dividerRatio" kvs "rTopRef"
        let rBotRef   ← jsonReqStr "dividerRatio" kvs "rBotRef"
        let vRefMinMv ← jsonReqNat "dividerRatio" kvs "vRefMinMv"
        let vRefMaxMv ← jsonReqNat "dividerRatio" kvs "vRefMaxMv"
        let vOutMinMv ← jsonReqNat "dividerRatio" kvs "vOutMinMv"
        let vOutMaxMv ← jsonReqNat "dividerRatio" kvs "vOutMaxMv"
        .ok (.dividerRatio lbl rTopRef rBotRef vRefMinMv vRefMaxMv vOutMinMv vOutMaxMv)
      else if kind == "rcCutoffBand" then do
        jsonRejectUnknownKeys "rcCutoffBand check"
          ["kind", "label", "rRef", "cRef", "fMinHz", "fMaxHz"] kvs
        let rRef   ← jsonReqStr "rcCutoffBand" kvs "rRef"
        let cRef   ← jsonReqStr "rcCutoffBand" kvs "cRef"
        let fMinHz ← jsonReqNat "rcCutoffBand" kvs "fMinHz"
        let fMaxHz ← jsonReqNat "rcCutoffBand" kvs "fMaxHz"
        .ok (.rcCutoffBand lbl rRef cRef fMinHz fMaxHz)
      else
        .error s!"Unknown electrical_checks kind '{kind}' (expected quarticKharitonov, cubicRouth, dividerRatio, or rcCutoffBand)."
    let tail ← jsonParseElectricalChecks rest
    .ok (chk :: tail)
  | _ :: _ => .error "Each entry of 'electrical_checks' must be a JSON object."

private def jsonParseArbitraryNetlistObj (topName : Option String)
    (nlKvs : List (String × SpecJsonVal)) : Except String (String × ArbitraryCircuitSpec) := do
  let name := (← jsonObjGetStr nlKvs "name").getD (topName.getD "json_custom_netlist")
  let title := (← jsonObjGetStr nlKvs "boardTitle").getD name
  let tAmb := (← jsonObjGetNat nlKvs "tAmbMaxC").getD 45
  let nets ← match jsonObjLookup nlKvs "nets" with
    | some (.jArr xs) => jsonParseSchemNets xs
    | some _ => .error "Field 'nets' in netlist JSON must be an array."
    | none   => .error "Netlist JSON is missing required array field 'nets'."
  let comps ← match jsonObjLookup nlKvs "components" with
    | some (.jArr xs) => jsonParseArbitraryComps xs
    | some _ => .error "Field 'components' in netlist JSON must be an array."
    | none   => .error "Netlist JSON is missing required array field 'components'."
  let chks ← match jsonObjLookup nlKvs "electrical_checks" with
    | none => .ok []
    | some (.jArr xs) => jsonParseElectricalChecks xs
    | some _ => .error "Field 'electrical_checks' in netlist JSON must be an array."
  .ok (name, { boardTitle := title, tAmbMaxC := tAmb, nets := nets
               components := comps, electricalChecks := chks })

private def jsonParseCatalogOverrides : List SpecJsonVal → Except String (List (String × Nat × Nat))
  | [] => .ok []
  | (.jObj kvs) :: rest => do
    jsonRejectUnknownKeys "catalog_overrides entry" ["lcsc", "unit_micro_usd", "feeder_micro_usd"] kvs
    let lcsc ← match ← jsonObjGetStr kvs "lcsc" with
      | some s => .ok s
      | none => .error "Each catalog_overrides object requires string field 'lcsc'."
    let u ← match ← jsonObjGetNat kvs "unit_micro_usd" with
      | some n => .ok n
      | none => .error s!"catalog_overrides entry '{lcsc}' is missing integer field 'unit_micro_usd'."
    let f ← match ← jsonObjGetNat kvs "feeder_micro_usd" with
      | some n => .ok n
      | none => .error s!"catalog_overrides entry '{lcsc}' is missing integer field 'feeder_micro_usd'."
    let tail ← jsonParseCatalogOverrides rest
    .ok ((lcsc, u, f) :: tail)
  | _ :: _ => .error "Each entry of 'catalog_overrides' must be a JSON object."

/-- Compile a pure-data `--spec-json` file directly in-process with ZERO code execution and strict RFC 8259 parsing.
    Supports presets (10 canonical + 4 arbitrary), custom `power_req`, and general `"netlist"` mode! -/
def compilePureJsonSpecFile (specJsonPath : System.FilePath) (baseCatalog : List OrderableCotsPart)
    (dirPath : System.FilePath) (makeZip : Bool) : IO Bool := do
  let txt ← IO.FS.readFile specJsonPath
  match parseStrictSpecJson txt with
  | .error err =>
    IO.eprintln s!"ERROR: Malformed --spec-json '{specJsonPath}': {err}"
    return false
  | .ok (.jObj kvs) =>
    let topAllowed :=
      ["preset", "power_req", "netlist", "universal", "mode", "catalog_overrides", "name"] ++
      powerReqJsonKeys ++ netlistJsonKeys ++ universalJsonKeys
    match jsonRejectUnknownKeys "top-level --spec-json object" topAllowed kvs with
    | .error e =>
      IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
      return false
    | .ok () =>
    let ovs ← match jsonObjLookup kvs "catalog_overrides" with
      | none => pure []
      | some (.jArr items) =>
        match jsonParseCatalogOverrides items with
        | .ok xs => pure xs
        | .error e =>
          IO.eprintln s!"ERROR: Invalid 'catalog_overrides' in --spec-json '{specJsonPath}': {e}"
          return false
      | some _ =>
        IO.eprintln s!"ERROR: Field 'catalog_overrides' in --spec-json '{specJsonPath}' must be a JSON array."
        return false
    let cat ← match applyCatalogCostOverridesStrict baseCatalog ovs with
      | .ok c => pure c
      | .error e =>
        IO.eprintln s!"ERROR: Invalid 'catalog_overrides' in --spec-json '{specJsonPath}': {e}"
        return false
    let flatPowerOnlyKeys : List String :=
      [ "vInMinMv", "vInMaxMv", "vOutTargetMv", "vOutTolPermille", "iLoadMaxMa", "vRippleMaxMv" ]
    let flatNetlistOnlyKeys : List String :=
      [ "nets", "components", "electrical_checks" ]
    let flatUniversalOnlyKeys : List String :=
      [ "numLayers", "boardWidthUm", "boardHeightUm", "bgaRows", "bgaCols", "bgaPitchUm", "bgaBallUm",
        "bgaClearUm", "bgaOriginX", "bgaOriginY", "channelCount", "channelStrideUm", "channelProtoWidthUm",
        "channelOriginX", "channelOriginY", "channelCompsPerCopy", "signalLayerMap", "planeLayers" ]
    let hasFlatPower := kvs.any (fun kv => flatPowerOnlyKeys.contains kv.1)
    let hasNestedPower := (jsonObjLookup kvs "power_req").isSome
    let hasFlatNetlist := kvs.any (fun kv => flatNetlistOnlyKeys.contains kv.1)
    let hasNestedNetlist := (jsonObjLookup kvs "netlist").isSome
    let hasFlatUniversal := kvs.any (fun kv => flatUniversalOnlyKeys.contains kv.1)
    let hasNestedUniversal := (jsonObjLookup kvs "universal").isSome
    let modeOpt ← match jsonObjGetStr kvs "mode" with
      | .ok m => pure m
      | .error e =>
        IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
        return false
    let modeIsNetlist := match modeOpt with | some "netlist" => true | _ => false
    let modeIsUniversal := match modeOpt with | some "universal" => true | _ => false
    if modeOpt.isSome && !modeIsNetlist && !modeIsUniversal then
      IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': unsupported 'mode' value (expected \"netlist\" or \"universal\")."
      return false
    let topName ← match jsonObjGetStr kvs "name" with
      | .ok nm => pure nm
      | .error e =>
        IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
        return false
    match jsonObjGetStr kvs "preset" with
    | .error e =>
      IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
      return false
    | .ok (some presetName) =>
      if hasNestedPower || hasFlatPower || hasNestedNetlist || hasFlatNetlist || modeIsNetlist ||
         hasNestedUniversal || hasFlatUniversal || modeIsUniversal then
        IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': cannot combine '\"preset\"' with 'power_req', 'netlist', or 'universal' fields."
        return false
      match allCanonicalPresets.find? (fun p => p.1 == presetName) with
      | some (name, sys) => emitComplexSystemWithCatalogToDir name cat sys dirPath makeZip
      | none =>
        match allArbitraryPresets.find? (fun p => p.1 == presetName) with
        | some (name, spec) => emitArbitraryCircuitWithCatalogToDir name cat spec dirPath makeZip
        | none =>
          IO.eprintln s!"ERROR: Unknown preset '{presetName}' in --spec-json '{specJsonPath}'."
          return false
    | .ok none =>
      if hasNestedUniversal || hasFlatUniversal || modeIsUniversal then
        if hasNestedPower || hasFlatPower || hasNestedNetlist || hasFlatNetlist || modeIsNetlist then
          IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': cannot combine 'universal' mode with 'power_req' or 'netlist' fields."
          return false
        let uKvs ← match jsonObjLookup kvs "universal" with
          | some (.jObj uk) =>
            if hasFlatUniversal then
              IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': cannot mix nested 'universal' with top-level universal fields."
              return false
            match jsonRejectUnknownKeys "'universal' object" universalJsonKeys uk with
            | .ok () => pure uk
            | .error e =>
              IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
              return false
          | some _ =>
            IO.eprintln s!"ERROR: Field 'universal' in --spec-json '{specJsonPath}' must be a JSON object."
            return false
          | none => pure kvs
        match jsonParseUniversalSpecObj topName uKvs with
        | .error e =>
          IO.eprintln s!"ERROR: Invalid universal --spec-json '{specJsonPath}': {e}"
          return false
        | .ok (label, uSpec) =>
          emitUniversalMultiLayerSpecToDir label uSpec dirPath makeZip
      else if hasNestedNetlist || hasFlatNetlist || modeIsNetlist then
        if hasNestedPower || hasFlatPower then
          IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': cannot combine 'netlist' mode with 'power_req' fields."
          return false
        let nlKvs ← match jsonObjLookup kvs "netlist" with
          | some (.jObj nk) =>
            if hasFlatNetlist then
              IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': cannot mix nested 'netlist' with top-level 'nets'/'components' fields."
              return false
            match jsonRejectUnknownKeys "'netlist' object" netlistJsonKeys nk with
            | .ok () => pure nk
            | .error e =>
              IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
              return false
          | some _ =>
            IO.eprintln s!"ERROR: Field 'netlist' in --spec-json '{specJsonPath}' must be a JSON object."
            return false
          | none => pure kvs
        match jsonParseArbitraryNetlistObj topName nlKvs with
        | .error e =>
          IO.eprintln s!"ERROR: Invalid netlist --spec-json '{specJsonPath}': {e}"
          return false
        | .ok (label, arbSpec) =>
          emitArbitraryCircuitWithCatalogToDir label cat arbSpec dirPath makeZip
      else
        let pwrKvs ← match jsonObjLookup kvs "power_req" with
          | some (.jObj pk) =>
            if hasFlatPower || (jsonObjLookup kvs "tAmbMaxC").isSome then
              IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': cannot mix nested 'power_req' with top-level power fields."
              return false
            match jsonRejectUnknownKeys "'power_req' object" powerReqJsonKeys pk with
            | .ok () => pure pk
            | .error e =>
              IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
              return false
          | some _ =>
            IO.eprintln s!"ERROR: Field 'power_req' in --spec-json '{specJsonPath}' must be a JSON object."
            return false
          | none => pure kvs
        let parseReq : Except String (Option PowerRegulatorReq × String) := do
          let vMin ← jsonObjGetNat pwrKvs "vInMinMv"
          let vMax ← jsonObjGetNat pwrKvs "vInMaxMv"
          let vOut ← jsonObjGetNat pwrKvs "vOutTargetMv"
          let tol  ← jsonObjGetNat pwrKvs "vOutTolPermille"
          let iLd  ← jsonObjGetNat pwrKvs "iLoadMaxMa"
          let rMax ← jsonObjGetNat pwrKvs "vRippleMaxMv"
          let tAmb := (← jsonObjGetNat pwrKvs "tAmbMaxC").getD 45
          let label := topName.getD "json_custom_power"
          match vMin, vMax, vOut, tol, iLd, rMax with
          | some a, some b, some c, some d, some e, some f =>
            .ok (some { vInMinMv := a, vInMaxMv := b, vOutTargetMv := c
                        vOutTolPermille := d, iLoadMaxMa := e, vRippleMaxMv := f, tAmbMaxC := tAmb }, label)
          | _, _, _, _, _, _ => .ok (none, label)
        match parseReq with
        | .error e =>
          IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': {e}"
          return false
        | .ok (some req, label) =>
          emitComplexSystemWithCatalogToDir label cat (.baseBoard (.dcPowerBoard req)) dirPath makeZip
        | .ok (none, _) =>
          IO.eprintln s!"ERROR: Invalid --spec-json '{specJsonPath}': provide '\"preset\"', '\"netlist\"' (with nets/components), or all 6 power_req integer fields."
          return false
  | .ok _ =>
    IO.eprintln s!"ERROR: Top-level value of --spec-json '{specJsonPath}' must be a JSON object."
    return false

/-- Structurally recursive strict CLI argument parser (`0` `partial def`, fails fast on unknown flags/bad numbers!). -/
structure CliOptions where
  presetName         : String
  presetExplicit     : Bool
  runAll             : Bool
  runAllArb          : Bool
  runUniversalBga8L  : Bool
  makeZip            : Bool
  showHelp           : Bool
  outDir             : String
  leanSpecFile       : Option String
  specJsonFile       : Option String
  costOverrides      : List (String × Nat × Nat)
  customPwr          : Option PowerRegulatorReq

private def parseNatStrict (flagName arg : String) : Except String Nat :=
  match arg.toNat? with
  | some n => .ok n
  | none   => .error s!"Invalid unsigned integer '{arg}' for {flagName}."

private def parseCliArgs : List String → CliOptions → Except String CliOptions
  | [], opts => .ok opts
  | "--help" :: _, opts => .ok { opts with showHelp := true }
  | "-h" :: _, opts => .ok { opts with showHelp := true }
  | "--all" :: rest, opts =>
    parseCliArgs rest { opts with runAll := true }
  | "--all-arbitrary" :: rest, opts =>
    parseCliArgs rest { opts with runAllArb := true }
  | "--universal-bga-8layer" :: rest, opts =>
    parseCliArgs rest { opts with runUniversalBga8L := true }
  | "--zip-jlcpcb" :: rest, opts =>
    parseCliArgs rest { opts with makeZip := true }
  | "--preset" :: p :: rest, opts =>
    parseCliArgs rest { opts with presetName := p, presetExplicit := true }
  | ["--preset"], _ =>
    .error "Missing preset name after --preset."
  | "--out-dir" :: d :: rest, opts =>
    parseCliArgs rest { opts with outDir := d }
  | ["--out-dir"], _ =>
    .error "Missing directory path after --out-dir."
  | "--lean-spec" :: f :: rest, opts =>
    parseCliArgs rest { opts with leanSpecFile := some f }
  | ["--lean-spec"], _ =>
    .error "Missing file path after --lean-spec."
  | "--spec-json" :: f :: rest, opts =>
    parseCliArgs rest { opts with specJsonFile := some f }
  | ["--spec-json"], _ =>
    .error "Missing file path after --spec-json."
  | "--catalog-override-sku-cost" :: lcsc :: uStr :: fStr :: rest, opts => do
    let u ← parseNatStrict "--catalog-override-sku-cost (unit_uusd)" uStr
    let f ← parseNatStrict "--catalog-override-sku-cost (feeder_uusd)" fStr
    parseCliArgs rest { opts with costOverrides := opts.costOverrides ++ [(lcsc, u, f)] }
  | "--catalog-override-sku-cost" :: _, _ =>
    .error "Expected 3 arguments after --catalog-override-sku-cost: <lcsc> <unit_uusd> <feeder_uusd>."
  | "--power-req" :: vinMin :: vinMax :: vout :: tolPm :: iload :: rip :: rest, opts => do
    let vMin ← parseNatStrict "--power-req (vinMin)" vinMin
    let vMax ← parseNatStrict "--power-req (vinMax)" vinMax
    let vOut ← parseNatStrict "--power-req (vout)" vout
    let tol  ← parseNatStrict "--power-req (tolPm)" tolPm
    let iLd  ← parseNatStrict "--power-req (iload)" iload
    let rMax ← parseNatStrict "--power-req (rip)" rip
    let req : PowerRegulatorReq :=
      { vInMinMv        := vMin
        vInMaxMv        := vMax
        vOutTargetMv    := vOut
        vOutTolPermille := tol
        iLoadMaxMa      := iLd
        vRippleMaxMv    := rMax
        tAmbMaxC        := 45 }
    parseCliArgs rest { opts with customPwr := some req }
  | "--power-req" :: _, _ =>
    .error "Expected 6 integer arguments after --power-req: <vinMin> <vinMax> <vout> <tolPm> <iload> <rip>."
  | bad :: _, _ =>
    .error s!"Unknown CLI argument '{bad}'. Run with --help to see supported options."

def cliUsageText : String :=
  "Usage: field_lean_pcba_fab [OPTIONS]\n" ++
  "  --all                                       Build all 10 verified canonical presets\n" ++
  "  --all-arbitrary                             Build all 4 verified arbitrary-circuit presets\n" ++
  "  --universal-bga-8layer                      Build flagship 8-layer BGA-1024 + 64-channel (1,025 comps, 3,072 pads) board\n" ++
  "  --preset <name>                             Build one named preset (10 canonical or 4 arbitrary; default: buck_5v)\n" ++
  "  --out-dir <dir>                             Output directory (default: /tmp/field_lean_pcba_out)\n" ++
  "  --zip-jlcpcb                                Package JLCPCB_GERBER_DRILL.zip in pure Lean\n" ++
  "  --catalog-override-sku-cost <lcsc> <u> <f>  Override SKU unit & feeder micro-USD prices\n" ++
  "  --power-req <vMin> <vMax> <vOut> <tol> <iLoad> <rip>\n" ++
  "                                              Synthesize custom DC regulator board\n" ++
  "  --spec-json <file.json>                     Pure-data JSON spec (presets, power_req, arbitrary netlist, or universal multi-layer; 0 code exec)\n" ++
  "  --lean-spec <file.lean>                     Trusted local Lean spec (lexical filter; NOT an OS sandbox)\n" ++
  "  -h, --help                                  Show this help message\n"

end AxiomaticCircuits.TurnkeyPcbaCli

def main (args : List String) : IO UInt32 := do
  let defaultOpts : AxiomaticCircuits.TurnkeyPcbaCli.CliOptions :=
    { presetName        := "buck_5v"
      presetExplicit    := false
      runAll            := false
      runAllArb         := false
      runUniversalBga8L := false
      makeZip           := false
      showHelp          := false
      outDir            := "/tmp/field_lean_pcba_out"
      leanSpecFile      := none
      specJsonFile      := none
      costOverrides     := []
      customPwr         := none }
  let opts ← match AxiomaticCircuits.TurnkeyPcbaCli.parseCliArgs args defaultOpts with
    | .ok o => pure o
    | .error errMsg =>
      IO.eprintln s!"ERROR: {errMsg}"
      return 2
  if opts.showHelp then
    IO.print AxiomaticCircuits.TurnkeyPcbaCli.cliUsageText
    return 0
  let modeFlags : List Bool :=
    [ opts.runAll, opts.runAllArb, opts.runUniversalBga8L, opts.presetExplicit, opts.specJsonFile.isSome, opts.leanSpecFile.isSome, opts.customPwr.isSome ]
  let activeModes := (modeFlags.filter id).length
  if activeModes > 1 then
    IO.eprintln "ERROR: Conflicting CLI modes specified (choose only one of --all, --all-arbitrary, --universal-bga-8layer, --preset, --power-req, --spec-json, --lean-spec)."
    return 2
  if opts.leanSpecFile.isSome && !opts.costOverrides.isEmpty then
    IO.eprintln "ERROR: --catalog-override-sku-cost cannot be combined with --lean-spec (define pricing directly in userInputCatalog or use --spec-json / --preset)."
    return 2
  let baseDir : System.FilePath := System.FilePath.mk opts.outDir
  if opts.runUniversalBga8L then
    let ok ← AxiomaticCircuits.TurnkeyPcbaCli.emitUniversalMultiLayerSpecToDir
      "universal_bga1024_8layer_64ch" AxiomaticCircuits.TurnkeyPcba.specBga1024EightLayer64Ch baseDir opts.makeZip
    return (if ok then 0 else 1)
  let activeCatalog ←
    match AxiomaticCircuits.TurnkeyPcbaCli.applyCatalogCostOverridesStrict
            AxiomaticCircuits.TurnkeyPcba.verifiedJlcpcbCatalog opts.costOverrides with
    | .ok cat => pure cat
    | .error errMsg =>
      IO.eprintln s!"ERROR: {errMsg}"
      return 2
  match opts.specJsonFile with
  | some jsonFile =>
    let ok ← AxiomaticCircuits.TurnkeyPcbaCli.compilePureJsonSpecFile
      (System.FilePath.mk jsonFile) activeCatalog baseDir opts.makeZip
    return (if ok then 0 else 1)
  | none =>
  match opts.leanSpecFile with
  | some specFile =>
    let ok ← AxiomaticCircuits.TurnkeyPcbaCli.compileLiteralUserLeanSpecFile
      (System.FilePath.mk specFile) baseDir opts.makeZip
    return (if ok then 0 else 1)
  | none =>
    match opts.customPwr with
    | some req =>
      let ok ← AxiomaticCircuits.TurnkeyPcbaCli.emitComplexSystemWithCatalogToDir
        "custom_power" activeCatalog (.baseBoard (.dcPowerBoard req)) baseDir opts.makeZip
      return (if ok then 0 else 1)
    | none =>
      if opts.runAll then
        let mut allOk := true
        for (name, sys) in AxiomaticCircuits.TurnkeyPcbaCli.allCanonicalPresets do
          let ok ← AxiomaticCircuits.TurnkeyPcbaCli.emitComplexSystemWithCatalogToDir
            name activeCatalog sys (baseDir / name) opts.makeZip
          if !ok then allOk := false
        return (if allOk then 0 else 1)
      else if opts.runAllArb then
        let mut allOk := true
        for (name, spec) in AxiomaticCircuits.TurnkeyPcbaCli.allArbitraryPresets do
          let ok ← AxiomaticCircuits.TurnkeyPcbaCli.emitArbitraryCircuitWithCatalogToDir
            name activeCatalog spec (baseDir / name) opts.makeZip
          if !ok then allOk := false
        return (if allOk then 0 else 1)
      else
        match AxiomaticCircuits.TurnkeyPcbaCli.allCanonicalPresets.find? (fun p => p.1 == opts.presetName) with
        | some (name, sys) =>
          let ok ← AxiomaticCircuits.TurnkeyPcbaCli.emitComplexSystemWithCatalogToDir
            name activeCatalog sys baseDir opts.makeZip
          return (if ok then 0 else 1)
        | none =>
          match AxiomaticCircuits.TurnkeyPcbaCli.allArbitraryPresets.find? (fun p => p.1 == opts.presetName) with
          | some (name, spec) =>
            let ok ← AxiomaticCircuits.TurnkeyPcbaCli.emitArbitraryCircuitWithCatalogToDir
              name activeCatalog spec baseDir opts.makeZip
            return (if ok then 0 else 1)
          | none =>
            IO.eprintln s!"Unknown preset '{opts.presetName}'."
            return 1
