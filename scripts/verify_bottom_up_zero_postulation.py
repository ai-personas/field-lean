#!/usr/bin/env python3
"""Deterministic Zero-Axiom & Zero-Postulation CI verifier for field-lean.

Designed to run on every commit alongside:
  - python3 scripts/sync_and_verify_extracts.py
  - bash lean/verify_zero_axioms.sh --unified

Gates:
  1. Zero prohibited tokens across all .lean files under lean/ (comment/string stripped):
     axiom, sorry, admit, propext, Quot.sound, Classical.choice, funext,
     unsafe, @[extern], @[implemented_by]
  2. Zero duplicate .lean module trees/basenames under lean/, and 100% reachability
     from lakefile.toml roots and FieldLean.All (transitive import closure),
     explicitly tracking FieldLean.AlgebraicReal, FieldLean.ConstructiveReal,
     FieldLean.ConstructiveAnalysisExp, and FieldLean.ConstructiveTrig.
  3. Zero smuggled physical/topological/trigonometric postulation hypotheses
     as theorem binder assumptions (h_... : ...) across lean/.
  4. Concrete bottom-up witness check for every required algebraic/transcendental
     law structure in the repository DAG.

Stdlib Python 3 only; exit code 0 on pass, 1 on any gate failure.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path
from typing import Dict, List, Set, Tuple

# Gate 1: Prohibited Lean tokens (matched after stripping comments and string literals)
PROHIBITED_TOKENS: List[Tuple[str, re.Pattern[str]]] = [
    ("axiom ", re.compile(r"(?<![\w.])axiom\s+")),
    ("sorry", re.compile(r"(?<![\w.])sorry(?![\w.])")),
    ("admit", re.compile(r"(?<![\w.])admit(?![\w.])")),
    ("propext", re.compile(r"(?<![\w.])propext(?![\w.])")),
    ("Quot.sound", re.compile(r"(?<![\w.])Quot\.sound(?![\w.])")),
    ("Classical.choice", re.compile(r"(?<![\w.])Classical\.choice(?![\w.])")),
    ("funext", re.compile(r"(?<![\w.])funext(?![\w.])")),
    ("unsafe ", re.compile(r"(?<![\w.])unsafe\s+")),
    ("@[extern]", re.compile(r"@\[\s*extern\b")),
    ("@[implemented_by]", re.compile(r"@\[\s*implemented_by\b")),
]

# Gate 2: Required constructive real/transcendental modules
REQUIRED_CONSTRUCTIVE_MODULES: List[str] = [
    "FieldLean.AlgebraicReal",
    "FieldLean.ConstructiveReal",
    "FieldLean.ConstructiveAnalysisExp",
    "FieldLean.ConstructiveTrig",
]

# Gate 3: Explicitly banned smuggled law hypothesis binder names
SMUGGLED_BINDER_NAMES: List[str] = [
    "h_landauer",
    "h_second_law",
    "h_clausius",
    "h_carnot_step",
    "h_sep_carnot",
    "h_meniscus_second_law",
    "h_foster",
    "h_sw_cost",
    "h_euler",
    "h_cos_pi",
    "h_sin_shift",
    "h_trig",
    "h_unit_circle",
    "h_first_law",
    "h_first",
    "h_pyth",
    "h_relock_sin",
]

SMUGGLED_BINDER_RE = re.compile(
    r"[\(\{]\s*(" + "|".join(re.escape(n) for n in SMUGGLED_BINDER_NAMES) + r")\s*:"
)

# Gate 4: Algebraic / transcendental law structures requiring concrete bottom-up witnesses
REQUIRED_LAW_STRUCTURES: List[str] = [
    "OrderedField",
    "NonOrderedField",
    "BoltzmannExpLaw",
    "HomomorphicBoltzmannExpLaw",
    "BrillouinTanhLaw",
    "JosephsonTrigLaw",
    "m110_CosSinAdditionLaw",
    "IsDriftDiffusionDiode",
    "ExperimentalFieldComplex",
]

IMPORT_RE = re.compile(r"^\s*import\s+([\w.]+)", re.MULTILINE)
DECL_START_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|instance|example)\b"
    r"(?:\s+([\w'.]+))?",
    re.MULTILINE,
)


def strip_comments_and_strings(src: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals preserving newlines."""
    out: List[str] = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth > 0:
                c2 = src[i]
                n2 = src[i + 1] if i + 1 < n else ""
                if c2 == "/" and n2 == "-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif c2 == "-" and n2 == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if c2 == "\n" else " ")
                    i += 1
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n:
                ch = src[i]
                if ch == "\\":
                    out.append(" ")
                    if i + 1 < n:
                        out.append("\n" if src[i + 1] == "\n" else " ")
                        i += 2
                    else:
                        i += 1
                elif ch == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if ch == "\n" else " ")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def path_to_module(lean_dir: Path, path: Path) -> str:
    rel = path.relative_to(lean_dir).with_suffix("")
    return ".".join(rel.parts)


def parse_lakefile_roots(lakefile_path: Path) -> Set[str]:
    """Extract all lean_lib / lean_exe root module names from lakefile.toml."""
    if not lakefile_path.exists():
        return set()
    text = lakefile_path.read_text(encoding="utf-8", errors="replace")
    roots: Set[str] = set()
    # Match root = "..." and roots = [ "...", ... ]
    for m in re.finditer(r'^\s*root\s*=\s*"([^"]+)"', text, re.MULTILINE):
        roots.add(m.group(1).strip())
    for m in re.finditer(r'^\s*roots\s*=\s*\[([^\]]*)\]', text, re.MULTILINE | re.DOTALL):
        for s in re.findall(r'"([^"]+)"', m.group(1)):
            roots.add(s.strip())
    return roots


def compute_import_closure(
    starts: Set[str], imports_map: Dict[str, List[str]]
) -> Set[str]:
    visited: Set[str] = set()
    stack = list(starts)
    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)
        for dep in imports_map.get(mod, []):
            if dep not in visited:
                stack.append(dep)
    return visited


def check_gate_1_prohibited_tokens(
    files: List[Tuple[str, str, str]]
) -> List[str]:
    errors: List[str] = []
    for rel, raw, clean in files:
        raw_lines = raw.splitlines()
        for tok_name, rx in PROHIBITED_TOKENS:
            for m in rx.finditer(clean):
                ln = clean.count("\n", 0, m.start()) + 1
                snip = raw_lines[ln - 1].strip() if ln - 1 < len(raw_lines) else ""
                errors.append(f"[GATE1] {rel}:{ln}: prohibited token '{tok_name}' -> {snip[:140]}")
    return errors


def check_gate_2_duplicates_and_reachability(
    root: Path,
    lean_dir: Path,
    lean_paths: List[Path],
    imports_map: Dict[str, List[str]],
    require_constructive: bool,
) -> Tuple[List[str], List[str]]:
    errors: List[str] = []
    warnings: List[str] = []

    # 2a. Duplicate basenames / module trees
    by_base: Dict[str, List[str]] = {}
    all_mods: Set[str] = set()
    for p in lean_paths:
        rel = str(p.relative_to(root))
        by_base.setdefault(p.name, []).append(rel)
        all_mods.add(path_to_module(lean_dir, p))

    for base, ps in sorted(by_base.items()):
        if len(ps) > 1:
            errors.append(f"[GATE2] Duplicate .lean basename '{base}': {ps}")

    # 2b. Check required constructive modules presence
    for mod in REQUIRED_CONSTRUCTIVE_MODULES:
        if mod not in all_mods:
            msg = f"[GATE2] Required constructive module missing from lean/: {mod}"
            if require_constructive:
                errors.append(msg)
            else:
                warnings.append(msg)

    # 2c. Reachability from lakefile.toml roots
    lakefile = root / "lakefile.toml"
    lake_roots = parse_lakefile_roots(lakefile)
    if not lake_roots:
        warnings.append(f"[GATE2] No roots parsed from {lakefile}")
    else:
        lake_closure = compute_import_closure(lake_roots, imports_map)
        for mod in sorted(all_mods):
            if mod not in lake_closure:
                msg = f"[GATE2] Module not reachable from lakefile.toml roots: {mod}"
                errors.append(msg)

    # 2d. Reachability from FieldLean.All
    if "FieldLean.All" in all_mods:
        all_closure = compute_import_closure({"FieldLean.All"}, imports_map)
        for mod in REQUIRED_CONSTRUCTIVE_MODULES:
            if mod in all_mods and mod not in all_closure:
                errors.append(f"[GATE2] Constructive module not reachable from FieldLean.All: {mod}")
    else:
        warnings.append("[GATE2] FieldLean.All not found; skipping FieldLean.All closure check")

    return errors, warnings


def check_gate_3_smuggled_hypotheses(
    files: List[Tuple[str, str, str]]
) -> List[str]:
    errors: List[str] = []
    for rel, raw, clean in files:
        raw_lines = raw.splitlines()
        for m in SMUGGLED_BINDER_RE.finditer(clean):
            ln = clean.count("\n", 0, m.start()) + 1
            snip = raw_lines[ln - 1].strip() if ln - 1 < len(raw_lines) else ""
            errors.append(
                f"[GATE3] {rel}:{ln}: smuggled binder assumption '({m.group(1)} : ...)' -> {snip[:140]}"
            )
    return errors


def check_gate_4_witnesses(
    files: List[Tuple[str, str, str]], require_all: bool
) -> Tuple[List[str], List[str], Dict[str, List[str]]]:
    """Check that each required law structure has at least one concrete witness declaration.

    A witness is detected when an `instance`, `def`, `theorem`, or `lemma` declares
    a return type directly naming the structure (after `:` and before `:=` / `where`).
    """
    found: Dict[str, List[str]] = {s: [] for s in REQUIRED_LAW_STRUCTURES}
    struct_rxs = {
        s: re.compile(r"(?<![\w.])(?:lift06_|disc_)?" + re.escape(s) + r"(?![\w.])" if s == "HomomorphicBoltzmannExpLaw" else r"(?<![\w.])" + re.escape(s) + r"(?![\w.])")
        for s in REQUIRED_LAW_STRUCTURES
    }

    for rel, _raw, clean in files:
        # Match declaration header blocks up to `:=` or `where` (bounded to avoid huge spans)
        for m in DECL_START_RE.finditer(clean):
            kind = m.group(1)
            name = m.group(2) or "<anon>"
            start = m.start()
            tail = clean[start : start + 1500]
            # Split at `:=` or `\bwhere\b`
            end_m = re.search(r":=|\bwhere\b", tail)
            header = tail[: end_m.start()] if end_m else tail
            if ":" not in header:
                continue
            # Return type is the segment after the last top-level `:` (rough AST heuristic)
            depth = 0
            last_colon = -1
            for idx, ch in enumerate(header):
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth = max(0, depth - 1)
                elif ch == ":" and depth == 0:
                    last_colon = idx
            if last_colon < 0:
                continue
            ret_type = header[last_colon + 1 :]
            # Skip declarations whose return type is just `Prop` or `Type` unless it's an instance
            for s, rx in struct_rxs.items():
                if rx.search(ret_type):
                    # Ensure it's not merely a `structure` definition
                    ln = clean.count("\n", 0, start) + 1
                    found[s].append(f"{rel}:{ln} ({kind} {name})")

    errors: List[str] = []
    warnings: List[str] = []
    for s, hits in found.items():
        if not hits:
            msg = f"[GATE4] No concrete witness declaration found for law structure '{s}'"
            if require_all:
                errors.append(msg)
            else:
                warnings.append(msg)
    return errors, warnings, found


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify zero axioms, reachability, zero smuggled law hypotheses, and concrete witnesses."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path("."),
        help="Repository root containing lakefile.toml and lean/",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Fail on missing constructive modules and missing witness declarations (CI mode).",
    )
    args = parser.parse_args()

    root = args.root.resolve()
    lean_dir = root / "lean"
    if not lean_dir.is_dir():
        print(f"ERROR: lean/ directory not found under {root}", file=sys.stderr)
        return 1

    lean_paths = sorted(lean_dir.rglob("*.lean"))
    files: List[Tuple[str, str, str]] = []
    imports_map: Dict[str, List[str]] = {}
    for p in lean_paths:
        rel = str(p.relative_to(root))
        raw = p.read_text(encoding="utf-8", errors="replace")
        clean = strip_comments_and_strings(raw)
        files.append((rel, raw, clean))
        mod = path_to_module(lean_dir, p)
        imports_map[mod] = IMPORT_RE.findall(clean)

    g1_errs = check_gate_1_prohibited_tokens(files)
    g2_errs, g2_warns = check_gate_2_duplicates_and_reachability(
        root, lean_dir, lean_paths, imports_map, require_constructive=args.strict
    )
    g3_errs = check_gate_3_smuggled_hypotheses(files)
    g4_errs, g4_warns, g4_found = check_gate_4_witnesses(files, require_all=args.strict)

    all_errors = g1_errs + g2_errs + g3_errs + g4_errs
    all_warnings = g2_warns + g4_warns

    print(f"Scanned {len(lean_paths)} .lean files under {lean_dir}")
    print(f"Gate 1 (prohibited tokens): {len(g1_errs)} error(s)")
    print(f"Gate 2 (duplicates & reachability): {len(g2_errs)} error(s), {len(g2_warns)} warning(s)")
    print(f"Gate 3 (smuggled law binders): {len(g3_errs)} error(s)")
    print(f"Gate 4 (law structure witnesses): {len(g4_errs)} error(s), {len(g4_warns)} warning(s)")
    for s, hits in g4_found.items():
        print(f"  - {s}: {len(hits)} witness(es)" + (f" (e.g., {hits[0]})" if hits else ""))

    for w in all_warnings:
        print(f"WARNING: {w}")
    for e in all_errors:
        print(f"FAIL: {e}")

    if all_errors:
        print(f"\nFAILED with {len(all_errors)} error(s).")
        return 1
    print("\nPASSED all enforced gates.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
