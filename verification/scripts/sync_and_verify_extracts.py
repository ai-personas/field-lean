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
    )
    print(f"\nSummary: {'PASS (0 findings)' if errors == 0 else f'FAIL ({errors} finding group(s))'}")
    return 0 if errors == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
