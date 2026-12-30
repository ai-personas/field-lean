#!/usr/bin/env python3
"""Single-DAG canonical integrity and hygiene guard for FieldLean/**."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

try:
    import tomllib
except ImportError:
    tomllib = None

BANNER_RE = re.compile(
    r"(?:^|\n)(/-!\s*(?:={10,}\s*)?(?:##\s*)?(?:MODULE|Module)\s+M?(\d{1,3})\s*:)",
    re.MULTILINE,
)
NAMESPACE_MOD_RE = re.compile(
    r"^\s*namespace\s+(?:AxiomaticCircuits\.)?M(\d{1,3})[A-Za-z0-9_]*\b",
    re.MULTILINE,
)
FUNEXT_RE = re.compile(r"\bfunext\b")
DEAD_BIND_RE = re.compile(r"^\s*(?:have|let)\s+_\s*:=", re.MULTILINE)
ZERO_SIMP_CLAIM_RE = re.compile(r"(?:\b0\b|\bzero\b|\bno\b)\s+`?simp`?(?!_)", re.IGNORECASE)
EXEC_SIMP_RE = re.compile(r"\bsimp\b")
SCRATCH_MARKER_RE = re.compile(r"\?\s*Check:|\bTODO\s*:|\bFIXME\b|\bHACK\s*:|\bXXX\b")
PRINT_AXIOMS_RE = re.compile(r"#print\s+axioms\b")
LEGACY_M_PREFIX_RE = re.compile(r"\b(?:[A-Za-z0-9_]*_)?m(\d+)[a-z0-9]*_[A-Za-z0-9_']*\b")
LEGACY_CAP_M_DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|class|namespace)\s+([A-Za-z0-9_]*M(\d+)[A-Za-z0-9_']*)",
    re.MULTILINE,
)
ALLOW_PHYSICS_M_IDENTS = {"m1_ne_m2", "m1_ne_via", "m2_ne_via", "m21_lit", "m34_lit"}
ALLOW_PRINT_AXIOMS_COMMENT = {
    "FieldLean/Audit/AxiomAudit.lean",
    "FieldLean/Audit/DiscoveryCli.lean",
}
HARDWARE_BATCH_LABEL_RE = re.compile(r"\b(?:Build-Acceleration\s+)?Theorem\s+B\d+(?:[.-]\d+)?\b")
MAX_HEARTBEATS_OPT_RE = re.compile(r"\bset_option\s+maxHeartbeats\b")
FORBIDDEN_CLI_SHELL_CMD_RE = re.compile(r'\bcmd\s*:=\s*"(?:bash|sh|zsh|python|python3)"')
TOP_LEVEL_DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:def|abbrev|theorem|lemma|structure|inductive|class|instance|end|namespace)\s+([A-Za-z0-9_']*)",
    re.MULTILINE,
)
CI_FILE_COUNT_RE = re.compile(r"\bCanonical\s+(\d+)-File\s+FieldLean\b")
REQUIRED_WIRED_ACCEL_MODULES = (
    "FieldLean.Hardware.TurnkeyPcbaSweepLineDrc",
    "FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc",
    "FieldLean.Hardware.TurnkeyPcbaReflectionAndDataAcceleration",
)

FRONTIER_MODULE_PATHS: dict[int, str] = {
    177: "FieldLean/Algebra/SymmetricMonoidalCategory.lean",
    178: "FieldLean/Physics/SymplecticCapacitiveDesalination.lean",
    179: "FieldLean/Physics/GaloisVortexWaterFilter.lean",
    180: "FieldLean/Physics/ThreeStageSolidStatePurifier.lean",
    181: "FieldLean/Physics/ProjectiveHoneycombDesalination.lean",
    182: "FieldLean/Physics/SubDebyeSeawaterIntercalation.lean",
    183: "FieldLean/Physics/RadiativeSkyWindowCooling.lean",
    184: "FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean",
    185: "FieldLean/Physics/CasimirLevitationAndEpSensors.lean",
    186: "FieldLean/Hardware/CotsCatalogMonoidal.lean",
    187: "FieldLean/Hardware/PcbTileGuardBandDrc.lean",
    188: "FieldLean/Hardware/TracedMonoidalRtlRouter.lean",
    189: "FieldLean/Hardware/SynchronousStreamCoalgebra.lean",
    190: "FieldLean/Physics/PhotovoltaicMultisystem.lean",
    191: "FieldLean/Topology/HigherDimLinksSheavesFractons.lean",
    192: "FieldLean/Topology/PolytopesOctonionsHaahCode.lean",
}


def strip_comments_and_strings(src: str) -> str:
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append('"')
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                in_line = True
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = True
                out.append('"')
                i += 1
            elif ch == "'":
                prev = src[i - 1] if i > 0 else ""
                is_ident_prime = prev.isalnum() or prev in "_'"
                if not is_ident_prime and i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append("'  '")
                    i += 4
                elif not is_ident_prime and i + 2 < n and src[i + 1] not in ("\\", "\n") and src[i + 2] == "'":
                    out.append("' '")
                    i += 3
                else:
                    out.append(ch)
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def parse_lakefile_modules(lakefile_path: Path) -> set[str]:
    raw = lakefile_path.read_text(encoding="utf-8")
    modules: set[str] = set()
    if tomllib is not None:
        data = tomllib.loads(raw)
        for lib in data.get("lean_lib", []):
            for r in lib.get("roots", []):
                modules.add(str(r))
        for exe in data.get("lean_exe", []):
            r = exe.get("root")
            if r is not None:
                modules.add(str(r))
    else:
        for m in re.finditer(r'root\s*=\s*"([^"]+)"', raw):
            modules.add(m.group(1))
        for m in re.finditer(r"roots\s*=\s*\[([^\]]*)\]", raw, re.DOTALL):
            for entry in re.findall(r'"([^"]+)"', m.group(1)):
                modules.add(entry)
    return modules


def check_no_legacy_duplicates(root: Path, fl_dir: Path) -> int:
    offenders: list[str] = []
    for base in (root / "lean", fl_dir):
        if not base.exists():
            continue
        for name in ("axiomatic_circuits.lean", "field_lean_hardware_dag.lean"):
            if (base / name).exists():
                offenders.append(f"{base.name}/{name}")
        for z in sorted(base.glob("*.zip")):
            offenders.append(f"{base.name}/{z.name}")
        for m in sorted(base.glob("m[0-9]*_*.lean")):
            offenders.append(f"{base.name}/{m.name}")
        if (base / "modules").exists():
            offenders.append(f"{base.name}/modules/")
    if (root / "lean").exists():
        offenders.append("lean/")
    if offenders:
        print(f"[FAIL] Legacy duplicate artifacts present: {offenders}")
        return 1
    print("[PASS] 0 legacy monoliths, .zip bundles, m* monographs, or legacy lean/ directories.")
    return 0


def check_module_coverage(root: Path, fl_dir: Path) -> int:
    sources: list[Path] = []
    for sub in ("Algebra", "Circuits", "Physics", "Topology", "Hardware"):
        d = fl_dir / sub
        if d.exists():
            for p in sorted(d.glob("*.lean")):
                sources.append(p)

    found: dict[int, set[str]] = {}
    for src in sources:
        text = src.read_text(encoding="utf-8", errors="replace")
        rel = src.relative_to(root).as_posix()
        for m in BANNER_RE.finditer(text):
            num = int(m.group(2))
            if 1 <= num <= 192:
                found.setdefault(num, set()).add(rel)
        stripped = strip_comments_and_strings(text)
        for m in NAMESPACE_MOD_RE.finditer(stripped):
            num = int(m.group(1))
            if 1 <= num <= 192:
                found.setdefault(num, set()).add(rel)

    for num, rel_path in FRONTIER_MODULE_PATHS.items():
        if (root / rel_path).exists():
            found.setdefault(num, set()).add(rel_path)

    missing = [n for n in range(1, 193) if n not in found]
    if missing:
        print(f"[FAIL] Missing {len(missing)} module banner/namespace(s) in M01..M192: {missing}")
        return 1
    print(f"[PASS] All 192 module banners/namespaces (M01..M192) verified across {len(sources)} canonical source files.")
    return 0


def check_hygiene(fl_dir: Path) -> int:
    targets = sorted(fl_dir.rglob("*.lean"))
    base_root = fl_dir.parent if fl_dir.name == "FieldLean" else fl_dir
    funext_hits: list[str] = []
    dead_hits: list[str] = []
    simp_banner_lies: list[str] = []
    scratch_hits: list[str] = []
    orphaned_print_axioms: list[str] = []
    legacy_m_hits: list[str] = []

    for p in targets:
        rel = p.relative_to(base_root).as_posix()
        raw = p.read_text(encoding="utf-8", errors="replace")
        stripped = strip_comments_and_strings(raw)

        for m in LEGACY_M_PREFIX_RE.finditer(stripped):
            tok = m.group(0)
            num = int(m.group(1))
            if num >= 24 and tok not in ALLOW_PHYSICS_M_IDENTS:
                ln = stripped.count("\n", 0, m.start()) + 1
                legacy_m_hits.append(f"{rel}:{ln} ({tok})")
        for m in LEGACY_CAP_M_DECL_RE.finditer(stripped):
            if int(m.group(2)) >= 24:
                ln = stripped.count("\n", 0, m.start()) + 1
                legacy_m_hits.append(f"{rel}:{ln} ({m.group(1)})")

        for m in FUNEXT_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            funext_hits.append(f"{rel}:{ln}")
        for m in DEAD_BIND_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            dead_hits.append(f"{rel}:{ln}")

        if ZERO_SIMP_CLAIM_RE.search(raw):
            for m in EXEC_SIMP_RE.finditer(stripped):
                ln = stripped.count("\n", 0, m.start()) + 1
                simp_banner_lies.append(f"{rel}:{ln}")

        for m in SCRATCH_MARKER_RE.finditer(raw):
            ln = raw.count("\n", 0, m.start()) + 1
            scratch_hits.append(f"{rel}:{ln} ({m.group(0).strip()})")

        if rel not in ALLOW_PRINT_AXIOMS_COMMENT and not PRINT_AXIOMS_RE.search(stripped):
            for m in PRINT_AXIOMS_RE.finditer(raw):
                ln = raw.count("\n", 0, m.start()) + 1
                orphaned_print_axioms.append(f"{rel}:{ln}")

    errors = 0
    if funext_hits:
        print(f"[FAIL] funext detected ({len(funext_hits)}): {funext_hits[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 funext occurrences across {len(targets)} canonical .lean files.")

    if dead_hits:
        print(f"[FAIL] Dead 'have/let _ :=' bindings ({len(dead_hits)}): {dead_hits[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 dead 'have/let _ :=' bindings across {len(targets)} canonical .lean files.")

    if simp_banner_lies:
        print(f"[FAIL] Executable `simp` in file(s) claiming `0 simp` ({len(simp_banner_lies)}): {simp_banner_lies[:20]}")
        errors += 1
    else:
        print(f"[PASS] 100% `0 simp` banner honesty across {len(targets)} canonical .lean files.")

    if scratch_hits:
        print(f"[FAIL] Unresolved scratchpad/TODO markers ({len(scratch_hits)}): {scratch_hits[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 unresolved `? Check:` / TODO / FIXME scratch markers across {len(targets)} canonical .lean files.")

    if orphaned_print_axioms:
        print(f"[FAIL] Orphaned `#print axioms` comment claims without executable `#print axioms` ({len(orphaned_print_axioms)}): {orphaned_print_axioms[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 orphaned `#print axioms` header/comment claims across {len(targets)} canonical .lean files.")

    if legacy_m_hits:
        print(f"[FAIL] Legacy numbered `m<num>_` / `M<num>` Lean identifiers detected ({len(legacy_m_hits)}): {legacy_m_hits[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 legacy numbered `m<num>_` / `M<num>` Lean identifiers across {len(targets)} canonical .lean files.")

    return errors


def check_lakefile_wiring(root: Path, fl_dir: Path) -> int:
    registered = parse_lakefile_modules(root / "lakefile.toml")
    unwired: list[tuple[str, str]] = []
    all_lean = sorted(fl_dir.rglob("*.lean"))
    for p in all_lean:
        rel_mod = ".".join(p.relative_to(root).with_suffix("").parts)
        if rel_mod not in registered:
            unwired.append((p.relative_to(root).as_posix(), rel_mod))
    if unwired:
        print(f"[FAIL] {len(unwired)} .lean file(s) not registered in lakefile.toml: {unwired[:20]}")
        return 1
    print(f"[PASS] 100% lakefile.toml wiring ({len(all_lean)}/{len(all_lean)} .lean files registered).")
    return 0


def strip_comments_keep_strings(src: str) -> str:
    """Strip Lean line/block comments while preserving string and char literals verbatim."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line = False
    in_str = False
    prev_ident = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            prev_ident = False
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            prev_ident = False
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append(ch)
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append(ch)
                i += 1
            prev_ident = False
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                prev_ident = False
                i += 2
            elif ch == "-" and nxt == "-":
                in_line = True
                out.append("  ")
                prev_ident = False
                i += 2
            elif ch == '"':
                in_str = True
                out.append('"')
                prev_ident = False
                i += 1
            elif ch == "'" and not prev_ident:
                if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append(src[i : i + 4])
                    prev_ident = False
                    i += 4
                elif i + 2 < n and src[i + 1] not in ("'", "\n", "\\") and src[i + 2] == "'":
                    out.append(src[i : i + 3])
                    prev_ident = False
                    i += 3
                else:
                    out.append(ch)
                    prev_ident = True
                    i += 1
            else:
                out.append(ch)
                prev_ident = ch.isalnum() or ch in ("_", "'")
                i += 1
    return "".join(out)


def check_turnkey_and_ci_guards(root: Path, fl_dir: Path) -> int:
    """Permanent anti-regression guards for Turnkey PCBA proofs, CLI security, wiring, versions, and CI."""
    errors = 0
    all_lean = sorted(fl_dir.rglob("*.lean"))
    hw_dir = fl_dir / "Hardware"
    hw_files = sorted(hw_dir.glob("*.lean")) if hw_dir.exists() else []
    turnkey_files = sorted(hw_dir.glob("TurnkeyPcba*.lean")) if hw_dir.exists() else []

    # 1. No leftover internal working batch labels (`Theorem B09-1`, `Build-Acceleration Theorem B01`) in Hardware/
    batch_hits: list[str] = []
    for p in hw_files:
        rel = p.relative_to(root).as_posix()
        raw = p.read_text(encoding="utf-8", errors="replace")
        for m in HARDWARE_BATCH_LABEL_RE.finditer(raw):
            ln = raw.count("\n", 0, m.start()) + 1
            batch_hits.append(f"{rel}:{ln} ({m.group(0)})")
    if batch_hits:
        print(f"[FAIL] Internal working batch label(s) leaked into FieldLean/Hardware/: {batch_hits[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 internal working batch labels across {len(hw_files)} FieldLean/Hardware/ modules.")

    # 2. No vacuous `&&`-conjunction or `:= true` Bool acceleration wrappers + 0 `maxHeartbeats` overrides in TurnkeyPcba*.lean
    vacuous_hits: list[str] = []
    hb_hits: list[str] = []
    accel_mod_names = {m.rsplit(".", 1)[-1] + ".lean" for m in REQUIRED_WIRED_ACCEL_MODULES}
    for p in turnkey_files:
        rel = p.relative_to(root).as_posix()
        raw = p.read_text(encoding="utf-8", errors="replace")
        stripped = strip_comments_and_strings(raw)
        for m in MAX_HEARTBEATS_OPT_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            hb_hits.append(f"{rel}:{ln}")
        decls = list(TOP_LEVEL_DECL_RE.finditer(stripped))
        for idx, dm in enumerate(decls):
            header = stripped[dm.start() : dm.end()]
            if not re.search(r"\b(?:def|abbrev)\b", header):
                continue
            name = dm.group(1)
            end_pos = decls[idx + 1].start() if idx + 1 < len(decls) else len(stripped)
            body = stripped[dm.start() : end_pos]
            ln = stripped.count("\n", 0, dm.start()) + 1
            # Forbid ANY `def ... : Bool := true` vacuous checker in TurnkeyPcba*.lean (name-agnostic!)
            if re.search(r":\s*Bool\s*:=\s*true\b", body) and name.startswith(("check", "verify", "valid")):
                vacuous_hits.append(f"{rel}:{ln} ({name} vacuously returns `:= true`)")
            # Inside acceleration modules, forbid ANY Bool checker (regardless of name!) that conjoins slow reference gates
            if p.name in accel_mod_names and re.search(r":\s*Bool\s*:=", body):
                if re.search(
                    r"\b(?:checkIndustryAboveAndBeyondSignoffBool|checkBlindPinPartitionLvsBool|checkPostLayoutIrDropBudgetBool)\b",
                    body,
                ):
                    vacuous_hits.append(f"{rel}:{ln} ({name} conjoins slow reference predicate)")
            if name.startswith("checkSweepLine") and re.search(r"\bcheckMultiLayerCopperDrcBool\b", body):
                vacuous_hits.append(f"{rel}:{ln} ({name} calls checkMultiLayerCopperDrcBool)")
    if vacuous_hits:
        print(f"[FAIL] Vacuous acceleration wrapper(s) detected: {vacuous_hits[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 vacuous/trivial Bool checkers across {len(turnkey_files)} TurnkeyPcba modules.")
    if hb_hits:
        print(f"[FAIL] Forbidden `set_option maxHeartbeats` in TurnkeyPcba modules: {hb_hits[:20]}")
        errors += 1
    else:
        print(f"[PASS] 0 `set_option maxHeartbeats` overrides across {len(turnkey_files)} TurnkeyPcba modules.")

    # 3. Deep multi-stage electrical & all-rail current validation (0 `| _ => true` or `| none => true` bypasses!)
    cx_path = hw_dir / "TurnkeyPcbaComplexSystems.lean"
    if cx_path.is_file():
        cx_stripped = strip_comments_and_strings(cx_path.read_text(encoding="utf-8", errors="replace"))
        decls = list(TOP_LEVEL_DECL_RE.finditer(cx_stripped))
        cx_defs: dict[str, str] = {}
        for idx, dm in enumerate(decls):
            end_pos = decls[idx + 1].start() if idx + 1 < len(decls) else len(cx_stripped)
            cx_defs[dm.group(1)] = cx_stripped[dm.start() : end_pos]
        cx_issues: list[str] = []
        for fn in (
            "checkComplexSchemValidWithCatalogBool",
            "checkSystemGraphElectricalTargetBool",
            "checkSystemAggregateCurrentBudgetBool",
        ):
            body = cx_defs.get(fn)
            if body is None:
                cx_issues.append(f"missing `{fn}`")
                continue
            if re.search(r"\|\s*_\s*=>\s*true\b", body) or re.search(r"\|\s*none\s*=>\s*true\b", body):
                cx_issues.append(f"`{fn}` contains wildcard/none `=> true` bypass")
        tgt_body = cx_defs.get("checkSystemGraphElectricalTargetBool", "")
        for req_helper in (
            "checkGluedSubLdoStageElectricalBool",
            "checkGluedAfeStageElectricalBool",
            "checkGluedTimerStageElectricalBool",
        ):
            if req_helper not in tgt_body:
                cx_issues.append(f"checkSystemGraphElectricalTargetBool does not call `{req_helper}`")
        if cx_issues:
            print(f"[FAIL] Multi-stage electrical/current validation guard violation: {cx_issues}")
            errors += 1
        else:
            print("[PASS] Multi-stage electrical & all-rail current validators enforce deep stage checks with 0 wildcard/none bypasses.")

    # 4. Pure-Lean CLI security, strict arg parsing, RFC 8259 JSON escaping & pure `--spec-json` mode
    cli_path = fl_dir / "Audit" / "TurnkeyPcbaCli.lean"
    if cli_path.is_file():
        cli_raw = cli_path.read_text(encoding="utf-8", errors="replace")
        cli_no_cmt = strip_comments_keep_strings(cli_raw)
        shell_hits = [
            f"FieldLean/Audit/TurnkeyPcbaCli.lean:{cli_no_cmt.count(chr(10), 0, m.start()) + 1} ({m.group(0)})"
            for m in FORBIDDEN_CLI_SHELL_CMD_RE.finditer(cli_no_cmt)
        ]
        cli_stripped = strip_comments_and_strings(cli_raw)
        cli_issues: list[str] = []
        if shell_hits:
            cli_issues.append(f"shell_hits={shell_hits}")
        if not re.search(r"\bdef\s+validatePureUserLeanSpecSource\b", cli_stripped) or len(
            re.findall(r"\bvalidatePureUserLeanSpecSource\b", cli_stripped)
        ) < 2:
            cli_issues.append("validatePureUserLeanSpecSource missing or uncalled")
        # Ensure lexical filter blocks elaboration-time RCE, interpolated strings, char-literal bypasses & BaseIO
        for must_block in ('"elab"', '"macro"', '"syntax"', '"initialize"', '"@["', '"«"', '"run_cmd"', '"run_meta"', '"BaseIO"'):
            if must_block not in cli_no_cmt:
                cli_issues.append(f"validatePureUserLeanSpecSource missing blocklist entry {must_block}")
        if "isAllowedSpecImportLine" not in cli_stripped:
            cli_issues.append("CLI missing import allowlist guard `isAllowedSpecImportLine`")
        if "parseStrictSpecJson" not in cli_stripped:
            cli_issues.append("CLI missing real recursive-descent JSON parser `parseStrictSpecJson`")
        if "jsonRejectUnknownKeys" not in cli_stripped:
            cli_issues.append("CLI missing unknown-key rejection guard `jsonRejectUnknownKeys`")
        if "applyCatalogCostOverridesStrict" not in cli_stripped:
            cli_issues.append("CLI missing strict SKU-existence override validator `applyCatalogCostOverridesStrict`")
        if '"#\\""' not in cli_no_cmt:
            cli_issues.append("CLI missing raw-string literal (`#\"`) rejection guard")
        if "stripLeanCommentsKeepStrings" not in cli_stripped:
            cli_issues.append("CLI missing comment-stripped import splitter `stripLeanCommentsKeepStrings`")
        if "renderTurnkeySignoffJson" not in cli_stripped:
            cli_issues.append("CLI not delegating JSON rendering to shared escaped `renderTurnkeySignoffJson`")
        if '"--spec-json"' not in cli_no_cmt:
            cli_issues.append("CLI missing zero-code-execution `--spec-json` mode")
        # Forbid silent catch-all swallowing unknown CLI flags
        if re.search(r"\|\s*_\s*::\s*\w+\s*,\s*\w+\s*=>\s*parseCliArgs\b", cli_stripped):
            cli_issues.append("parseCliArgs silently swallows unknown flags (`| _ :: rest => parseCliArgs`)")
        if cli_issues:
            print(f"[FAIL] TurnkeyPcbaCli security/hygiene guard violation: {cli_issues}")
            errors += 1
        else:
            print("[PASS] TurnkeyPcbaCli enforces lexical+import-allowlist guard, strict arg parsing, escaped JSON, `--spec-json`, and 0 shell-outs.")

    # 5. Zero dead shelfware build-acceleration modules: imported AND at least one declared symbol actually referenced!
    non_meta_imports: dict[str, list[str]] = {mod: [] for mod in REQUIRED_WIRED_ACCEL_MODULES}
    non_meta_symbol_uses: dict[str, int] = {mod: 0 for mod in REQUIRED_WIRED_ACCEL_MODULES}
    accel_declared_syms: dict[str, set[str]] = {}
    for mod in REQUIRED_WIRED_ACCEL_MODULES:
        mod_rel = mod.replace(".", "/") + ".lean"
        mod_path = root / mod_rel
        syms: set[str] = set()
        if mod_path.is_file():
            m_stripped = strip_comments_and_strings(mod_path.read_text(encoding="utf-8", errors="replace"))
            for dm in TOP_LEVEL_DECL_RE.finditer(m_stripped):
                if not dm.group(0).lstrip().startswith("private "):
                    syms.add(dm.group(1))
        accel_declared_syms[mod] = syms

    for p in all_lean:
        rel = p.relative_to(root).as_posix()
        if rel in ("FieldLean/All.lean", "FieldLean/Audit/AxiomAudit.lean"):
            continue
        stripped = strip_comments_and_strings(p.read_text(encoding="utf-8", errors="replace"))
        for mod in REQUIRED_WIRED_ACCEL_MODULES:
            if re.search(rf"^\s*import\s+{re.escape(mod)}\b", stripped, re.M):
                non_meta_imports[mod].append(rel)
                for sym in accel_declared_syms[mod]:
                    if re.search(rf"\b{re.escape(sym)}\b", stripped):
                        non_meta_symbol_uses[mod] += 1
    unwired_accel = [
        mod for mod in REQUIRED_WIRED_ACCEL_MODULES
        if (not non_meta_imports[mod]) or (non_meta_symbol_uses[mod] == 0)
    ]
    if unwired_accel:
        print(
            f"[FAIL] Build-acceleration module(s) unwired or have 0 referenced symbols downstream: "
            f"{unwired_accel} (imports={non_meta_imports}, sym_uses={non_meta_symbol_uses})"
        )
        errors += 1
    else:
        summary = {
            m.rsplit(".", 1)[-1]: f"{len(non_meta_imports[m])} importers / {non_meta_symbol_uses[m]} symbol refs"
            for m in REQUIRED_WIRED_ACCEL_MODULES
        }
        print(f"[PASS] All build-acceleration modules wired & referenced in active production/signoff DAG: {summary}.")

    # 6. Gerber X2 / Excellon version tags in TurnkeyPcbaFoundryCodecs.lean match lakefile.toml version
    lakefile_path = root / "lakefile.toml"
    codecs_path = hw_dir / "TurnkeyPcbaFoundryCodecs.lean"
    if lakefile_path.is_file() and codecs_path.is_file():
        m_ver = re.search(r'^\s*version\s*=\s*"([0-9]+\.[0-9]+\.[0-9]+)"', lakefile_path.read_text(encoding="utf-8"), re.M)
        if m_ver:
            lake_ver = m_ver.group(1)
            codecs_raw = codecs_path.read_text(encoding="utf-8", errors="replace")
            gerber_vers = re.findall(r"%TF\.GenerationSoftware,FieldLean,TurnkeyPcbaCompiler,([0-9]+\.[0-9]+\.[0-9]+)\*%", codecs_raw)
            drill_vers = re.findall(r"Turnkey PCBA Compiler v([0-9]+\.[0-9]+\.[0-9]+)\}", codecs_raw)
            if gerber_vers != [lake_ver] or drill_vers != [lake_ver]:
                print(
                    f"[FAIL] Foundry codec version mismatch vs lakefile.toml ({lake_ver}): "
                    f"gerber={gerber_vers}, excellon={drill_vers}"
                )
                errors += 1
            else:
                print(f"[PASS] Gerber X2 & Excellon codec versions synchronized with lakefile.toml (v{lake_ver}).")

    # 7. Gate-7 IR-Drop / SPICE resistance & SMEMA fiducial single-source coherence guard
    cx_gates_path = hw_dir / "TurnkeyPcbaComplexGates.lean"
    if codecs_path.is_file() and cx_path.is_file():
        codecs_stripped = strip_comments_and_strings(codecs_path.read_text(encoding="utf-8", errors="replace"))
        cx_combined = strip_comments_and_strings(cx_path.read_text(encoding="utf-8", errors="replace"))
        if cx_gates_path.is_file():
            cx_combined += "\n" + strip_comments_and_strings(cx_gates_path.read_text(encoding="utf-8", errors="replace"))
        coh_issues: list[str] = []
        if "netStarBranchResMohm" not in codecs_stripped:
            coh_issues.append("TurnkeyPcbaFoundryCodecs.lean does not call canonical `netStarBranchResMohm`")
        if "netStarBranchResMohm" not in cx_combined:
            coh_issues.append("TurnkeyPcbaComplexGates/Systems does not call canonical `netStarBranchResMohm`")
        if "smemaFiducialCentersUm" not in codecs_stripped:
            coh_issues.append("TurnkeyPcbaFoundryCodecs.lean does not reuse canonical `smemaFiducialCentersUm`")
        if re.search(r"\bdef\s+smemaFiducialCentersUm\b", cx_combined):
            coh_issues.append("TurnkeyPcbaComplexGates/Systems re-defines duplicate `smemaFiducialCentersUm`")
        if coh_issues:
            print(f"[FAIL] Single-source IR-drop / SMEMA coherence violation: {coh_issues}")
            errors += 1
        else:
            print("[PASS] Gate-7 IR-drop, SPICE parasitics, and SMEMA fiducials share single canonical definitions.")

    # 8. DiscoveryCli.lean Pass-0 replay, Pass-4 leak tracing & unsafe/partial, Pass-5 physics bridge guard
    disc_path = fl_dir / "Audit" / "DiscoveryCli.lean"
    if disc_path.is_file():
        disc_stripped = strip_comments_and_strings(disc_path.read_text(encoding="utf-8", errors="replace"))
        disc_issues: list[str] = []
        if ".replay " not in disc_stripped:
            disc_issues.append("DiscoveryCli.lean missing `Lean.Environment.replay` call")
        if "missingConsts" not in disc_stripped or "!curEnv.contains" not in disc_stripped:
            disc_issues.append("DiscoveryCli.lean missing post-replay completeness self-check (`missingConsts`)")
        if "findShortestAxiomLeakPath" not in disc_stripped:
            disc_issues.append("DiscoveryCli.lean missing Pass-4 shortest-path axiom culprit tracer (`findShortestAxiomLeakPath`)")
        if "unsafeOrPartialDecls" not in disc_stripped:
            disc_issues.append("DiscoveryCli.lean missing unconditional Pass-4 `unsafe`/`partial`/`opaque` leak gate (`unsafeOrPartialDecls`)")
        if "isUnsafePartialOrOpaque" not in disc_stripped or ".opaqueInfo" not in disc_stripped:
            disc_issues.append("DiscoveryCli.lean missing `.opaqueInfo` (`partial def` / `opaque`) detection (`isUnsafePartialOrOpaque`)")
        if "checkBoardProofBasedPhysicsBool" not in disc_stripped:
            disc_issues.append("DiscoveryCli.lean missing Pass-5 TurnkeyPcba physics-gate wiring bridge check")
        if disc_issues:
            print(f"[FAIL] DiscoveryCli Pass-0/4/5 leak-capture guard violation: {disc_issues}")
            errors += 1
        else:
            print("[PASS] DiscoveryCli enforces Pass-0 replay completeness, Pass-4 leak tracing + unsafe/partial gate, and Pass-5 physics bridges.")

    # 9. CI workflow parity & file-count guard (no stale counts, mandatory ngspice + replay-kernel + regressions!)
    ci_path = root / ".github" / "workflows" / "verify-lean.yml"
    if ci_path.is_file():
        ci_raw = ci_path.read_text(encoding="utf-8", errors="replace")
        ci_issues: list[str] = []
        stale_ci = [
            f".github/workflows/verify-lean.yml:{ci_raw.count(chr(10), 0, m.start()) + 1} (claimed {m.group(1)}, actual {len(all_lean)})"
            for m in CI_FILE_COUNT_RE.finditer(ci_raw)
            if int(m.group(1)) != len(all_lean)
        ]
        if stale_ci:
            ci_issues.append(f"stale file counts: {stale_ci}")
        for req_ci_token in ("ngspice", "--replay-kernel", "sync_and_verify_extracts.py", "check_audit_script_regressions.py"):
            if req_ci_token not in ci_raw:
                ci_issues.append(f"verify-lean.yml missing required CI gate `{req_ci_token}`")
        if ci_issues:
            print(f"[FAIL] CI workflow parity violation: {ci_issues}")
            errors += 1
        else:
            print("[PASS] CI workflow has 0 stale file-count claims and enforces ngspice, --replay-kernel, extract guards & regressions.")

    return errors


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", default=".")
    args = ap.parse_args()
    root = Path(args.repo_root).resolve()
    fl_dir = root / "FieldLean"
    errors = (
        check_no_legacy_duplicates(root, fl_dir)
        + check_module_coverage(root, fl_dir)
        + check_hygiene(fl_dir)
        + check_lakefile_wiring(root, fl_dir)
        + check_turnkey_and_ci_guards(root, fl_dir)
    )
    print(f"\nSummary: {'PASS (0 findings)' if errors == 0 else f'FAIL ({errors} finding group(s))'}")
    return 0 if errors == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
