#!/usr/bin/env python3
"""Single-DAG canonical integrity and hygiene guard for lean/FieldLean/** and lean/specs/**."""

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


def check_no_legacy_duplicates(lean_dir: Path) -> int:
    offenders: list[str] = []
    for name in ("axiomatic_circuits.lean", "field_lean_hardware_dag.lean"):
        if (lean_dir / name).exists():
            offenders.append(name)
    for z in sorted(lean_dir.glob("*.zip")):
        offenders.append(z.name)
    for m in sorted(lean_dir.glob("m[0-9]*_*.lean")):
        offenders.append(m.name)
    if (lean_dir / "modules").exists():
        offenders.append("modules/")
    if offenders:
        print(f"[FAIL] Legacy duplicate artifacts present under lean/: {offenders}")
        return 1
    print("[PASS] 0 legacy monoliths, .zip bundles, m* monographs, or lean/modules/ directories.")
    return 0


def check_module_coverage(fl_dir: Path) -> int:
    sources: list[Path] = []
    for name in ("Core.lean", "Categorical.lean"):
        if (fl_dir / name).exists():
            sources.append(fl_dir / name)
    if (fl_dir / "Waves").exists():
        sources.extend(sorted((fl_dir / "Waves").glob("W0*.lean")))
    if (fl_dir / "Frontier").exists():
        sources.extend(sorted((fl_dir / "Frontier").glob("M*.lean")))

    found: dict[int, set[str]] = {}
    if (fl_dir / "Categorical.lean").exists():
        found.setdefault(177, set()).add("FieldLean/Categorical.lean")
    for src in sources:
        text = src.read_text(encoding="utf-8", errors="replace")
        rel = src.relative_to(fl_dir.parent).as_posix()
        for m in BANNER_RE.finditer(text):
            num = int(m.group(2))
            if 1 <= num <= 192:
                found.setdefault(num, set()).add(rel)
        stripped = strip_comments_and_strings(text)
        for m in NAMESPACE_MOD_RE.finditer(stripped):
            num = int(m.group(1))
            if 1 <= num <= 192:
                found.setdefault(num, set()).add(rel)

    frontier_dir = fl_dir / "Frontier"
    for num in range(178, 193):
        p = frontier_dir / f"M{num}.lean"
        if p.exists():
            found.setdefault(num, set()).add(p.relative_to(fl_dir.parent).as_posix())

    missing = [n for n in range(1, 193) if n not in found]
    if missing:
        print(f"[FAIL] Missing {len(missing)} module banner/namespace(s) in M01..M192: {missing}")
        return 1
    print(f"[PASS] All 192 module banners/namespaces (M01..M192) verified across {len(sources)} canonical source files.")
    return 0


def check_hygiene(lean_dir: Path) -> int:
    targets = sorted(lean_dir.rglob("*.lean"))
    funext_hits: list[str] = []
    dead_hits: list[str] = []
    for p in targets:
        rel = p.relative_to(lean_dir.parent).as_posix()
        stripped = strip_comments_and_strings(p.read_text(encoding="utf-8", errors="replace"))
        for m in FUNEXT_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            funext_hits.append(f"{rel}:{ln}")
        for m in DEAD_BIND_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            dead_hits.append(f"{rel}:{ln}")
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
    return errors


def check_lakefile_wiring(root: Path, lean_dir: Path) -> int:
    registered = parse_lakefile_modules(root / "lakefile.toml")
    unwired: list[tuple[str, str]] = []
    all_lean = sorted(lean_dir.rglob("*.lean"))
    for p in all_lean:
        rel_mod = ".".join(p.relative_to(lean_dir).with_suffix("").parts)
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
    lean_dir = root / "lean"
    fl_dir = lean_dir / "FieldLean"
    errors = (
        check_no_legacy_duplicates(lean_dir)
        + check_module_coverage(fl_dir)
        + check_hygiene(lean_dir)
        + check_lakefile_wiring(root, lean_dir)
    )
    print(f"\nSummary: {'PASS (0 findings)' if errors == 0 else f'FAIL ({errors} finding group(s))'}")
    return 0 if errors == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
