#!/usr/bin/env python3
"""Parity, drift validator, and --sync re-extractor across FieldLean/*, modules/Module_*, and m175..m189 monographs."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

THEOREM_RE = re.compile(
    r"^(?:private\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
PUB_THEOREM_RE = re.compile(
    r"^theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
BANNER_RE = re.compile(
    r"(?:^|\n)(/-!\s*(?:={10,}\s*)?(?:##\s*)?(?:MODULE|Module)\s+M?(\d{1,3})\s*:)",
    re.MULTILINE,
)
FUNEXT_RE = re.compile(r"\bfunext\b")
DEAD_BIND_RE = re.compile(r"^\s*(?:have|let)\s+_\s*:=", re.MULTILINE)


def extract_theorems(path: Path) -> tuple[set[str], set[str]]:
    text = path.read_text(encoding="utf-8", errors="replace")
    all_thms = set(THEOREM_RE.findall(text))
    pub_thms = set(PUB_THEOREM_RE.findall(text))
    return all_thms, pub_thms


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
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def find_monograph(lean_dir: Path, num: int) -> Path | None:
    matches = sorted(lean_dir.glob(f"m{num}_*.lean"))
    return matches[0] if matches else None


def find_frontier_files(frontier_dir: Path, num: int) -> list[Path]:
    if num == 185:
        files = []
        for name in ("M185Part1.lean", "M185.lean"):
            p = frontier_dir / name
            if p.exists():
                files.append(p)
        return files
    p = frontier_dir / f"M{num}.lean"
    return [p] if p.exists() else []


def sync_modules_from_monolith(lean_dir: Path, modules_dir: Path, dry_run: bool = False) -> int:
    """Re-extract Module_01..185.lean from canonical FieldLean/{Core,Waves/*,Categorical,Frontier/*} sources."""
    fl_dir = lean_dir / "FieldLean"
    waves_dir = fl_dir / "Waves"
    frontier_dir = fl_dir / "Frontier"
    written = 0

    by_mod: dict[int, list[str]] = {}
    source_files: list[Path] = []
    if (fl_dir / "Core.lean").exists():
        source_files.append(fl_dir / "Core.lean")
    if waves_dir.exists():
        source_files.extend(sorted(waves_dir.glob("W0*.lean")))

    for src_path in source_files:
        text = src_path.read_text(encoding="utf-8", errors="replace")
        spans: list[tuple[int, int]] = []
        for m in BANNER_RE.finditer(text):
            mod_num = int(m.group(2))
            if 1 <= mod_num <= 176:
                spans.append((mod_num, m.start(1)))
        for idx, (mod_num, start) in enumerate(spans):
            end = spans[idx + 1][1] if idx + 1 < len(spans) else len(text)
            chunk = text[start:end]
            if idx + 1 == len(spans):
                chunk = re.sub(r"\nend AxiomaticCircuits\s*$", "\n", chunk)
                if mod_num == 176 and "end M176NonOrderedFieldSelfSustainingGenerationModule" in chunk:
                    cut = chunk.index("end M176NonOrderedFieldSelfSustainingGenerationModule") + len("end M176NonOrderedFieldSelfSustainingGenerationModule")
                    chunk = chunk[:cut] + "\n"
            by_mod.setdefault(mod_num, []).append(chunk)

    for mod_num in range(1, 177):
        chunks = by_mod.get(mod_num)
        if not chunks:
            continue
        fname = f"Module_{mod_num:02d}.lean" if mod_num < 100 else f"Module_{mod_num}.lean"
        out_path = modules_dir / fname
        content = "\n".join(c.rstrip() for c in chunks) + "\n"
        if not dry_run:
            modules_dir.mkdir(parents=True, exist_ok=True)
            out_path.write_text(content, encoding="utf-8")
        written += 1

    # Sync M177..M185 from Categorical.lean / Frontier multi-part sources
    for mod_num in range(177, 186):
        fname = f"Module_{mod_num}.lean"
        out_path = modules_dir / fname
        parts: list[Path] = []
        if mod_num == 177:
            cat = fl_dir / "Categorical.lean"
            if cat.exists():
                parts = [cat]
        else:
            parts = find_frontier_files(frontier_dir, mod_num)
        if not parts:
            mono = find_monograph(lean_dir, mod_num)
            if mono is not None:
                parts = [mono]
        if parts:
            raw_parts = []
            for p in parts:
                pt = p.read_text(encoding="utf-8", errors="replace").rstrip()
                raw_parts.append(pt)
            content = "\n".join(raw_parts) + "\n"
            if not dry_run:
                modules_dir.mkdir(parents=True, exist_ok=True)
                out_path.write_text(content, encoding="utf-8")
            written += 1

    print(f"[SYNC] {'Would write' if dry_run else 'Regenerated'} {written} module extract(s) (M01..M185).")
    return written


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify single-source parity across FieldLean/*, lean/modules/Module_*, and m175..m189 monographs."
    )
    parser.add_argument(
        "--repo-root",
        default=".",
        help="Path to FieldLean repository root (default: .)",
    )
    parser.add_argument(
        "--sync",
        action="store_true",
        help="Re-extract lean/modules/Module_01..185.lean (incl. M176Part1..3, M185Part1..2, M147..185 banners).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="With --sync, report files that would be regenerated without writing.",
    )
    args = parser.parse_args()

    root = Path(args.repo_root).resolve()
    lean_dir = root / "lean"
    modules_dir = lean_dir / "modules"
    fl_dir = lean_dir / "FieldLean"
    frontier_dir = fl_dir / "Frontier"

    if args.sync:
        sync_modules_from_monolith(lean_dir, modules_dir, dry_run=args.dry_run)

    errors = 0

    # 1. Check all 189 Module_01..189.lean files exist
    missing_modules: list[str] = []
    for i in range(1, 190):
        name = f"Module_{i:02d}.lean" if i < 100 else f"Module_{i}.lean"
        if not (modules_dir / name).exists():
            missing_modules.append(name)

    if missing_modules:
        print(f"[FAIL] Missing {len(missing_modules)} module files: {missing_modules[:10]}")
        errors += 1
    else:
        print("[PASS] All 189 module files (lean/modules/Module_01.lean..Module_189.lean) exist.")

    # 2. Check Module_175..189 theorem names exist in their corresponding m175..m189 monographs
    print("\n=== Monograph Theorem Parity & Exact Counts (M175..M189) ===")
    print(f"{'Module':<8} {'ModThms':>8} {'MonoTot':>8} {'MonoPub':>8} {'MonoPriv':>8} {'Prelude':>8} {'MissingInMono':>14}")
    for num in range(175, 190):
        mod_path = modules_dir / f"Module_{num}.lean"
        mono_path = find_monograph(lean_dir, num)
        if not mod_path.exists() or mono_path is None:
            print(f"M{num:<7} [MISSING FILE: mod={mod_path.exists()}, mono={mono_path is not None}]")
            errors += 1
            continue

        mod_all, mod_pub = extract_theorems(mod_path)
        mono_all, mono_pub = extract_theorems(mono_path)
        missing_in_mono = sorted(mod_all - mono_all)
        inlined_prelude = len(mono_all - mod_all)
        mono_priv = len(mono_all) - len(mono_pub)

        print(
            f"M{num:<7} {len(mod_all):>8} {len(mono_all):>8} {len(mono_pub):>8} "
            f"{mono_priv:>8} {inlined_prelude:>8} {len(missing_in_mono):>14}"
        )
        if missing_in_mono:
            print(f"  [DRIFT] M{num} missing in {mono_path.name}: {missing_in_mono[:10]}")
            errors += 1

    # 3. Check FieldLean/Frontier/M178..M185*.lean vs Module_178..185.lean
    print("\n=== Frontier vs Module Extract Parity (M178..M185) ===")
    for num in range(178, 186):
        mod_path = modules_dir / f"Module_{num}.lean"
        ffiles = find_frontier_files(frontier_dir, num)
        if not ffiles or not mod_path.exists():
            print(f"[FAIL] M{num}: missing module or frontier file(s)")
            errors += 1
            continue

        mod_all, _ = extract_theorems(mod_path)
        front_all: set[str] = set()
        for fp in ffiles:
            fa, _ = extract_theorems(fp)
            front_all |= fa

        only_mod = sorted(mod_all - front_all)
        only_front = sorted(front_all - mod_all)
        status = "PASS" if not only_mod and not only_front else "DRIFT"
        print(
            f"[{status}] M{num}: module={len(mod_all)}, frontier={len(front_all)}, "
            f"only_mod={len(only_mod)}, only_frontier={len(only_front)}"
        )
        if only_mod:
            print(f"  only in Module_{num}.lean: {only_mod[:10]}")
        if only_front:
            print(f"  only in Frontier/M{num}: {only_front[:10]}")
        if only_mod or only_front:
            errors += 1

    # 4. Check Module_01..15 & 175,176 in Core.lean, Module_16..174 in Waves/W01..W07*.lean, Module_177 in Categorical.lean
    print("\n=== Core, Waves & Categorical Spine Parity (M01..M177) ===")
    core_path = fl_dir / "Core.lean"
    cat_path = fl_dir / "Categorical.lean"
    waves_dir = fl_dir / "Waves"

    if core_path.exists():
        core_all, _ = extract_theorems(core_path)
        core_missing_total = 0
        for num in range(1, 16):
            mp = modules_dir / f"Module_{num:02d}.lean"
            if mp.exists():
                m_all, _ = extract_theorems(mp)
                miss = m_all - core_all
                core_missing_total += len(miss)
                if miss:
                    print(f"[DRIFT] Module_{num:02d} ⊆ Core.lean: missing={len(miss)} ({sorted(miss)[:5]})")
                    errors += 1
        status_01_15 = "PASS" if core_missing_total == 0 else "DRIFT"
        print(f"[{status_01_15}] Module_01..15 ⊆ FieldLean/Core.lean: missing={core_missing_total}")
        for num in (175, 176):
            mod_all, _ = extract_theorems(modules_dir / f"Module_{num}.lean")
            missing = sorted(mod_all - core_all)
            status = "PASS" if not missing else "DRIFT"
            print(f"[{status}] Module_{num} ⊆ FieldLean/Core.lean: {len(mod_all) - len(missing)}/{len(mod_all)} (missing={len(missing)})")
            if missing:
                print(f"  missing: {missing[:10]}")
                errors += 1
    else:
        print("[FAIL] Missing FieldLean/Core.lean")
        errors += 1

    if waves_dir.exists():
        waves_all: set[str] = set()
        for wp in sorted(waves_dir.glob("W0*.lean")):
            wa, _ = extract_theorems(wp)
            waves_all |= wa
        waves_missing_total = 0
        for num in range(16, 175):
            fname = f"Module_{num:02d}.lean" if num < 100 else f"Module_{num}.lean"
            mp = modules_dir / fname
            if mp.exists():
                m_all, _ = extract_theorems(mp)
                miss = m_all - waves_all
                waves_missing_total += len(miss)
                if miss:
                    print(f"[DRIFT] {fname} ⊆ Waves/W01..W07*.lean: missing={len(miss)} ({sorted(miss)[:5]})")
                    errors += 1
        status_w = "PASS" if waves_missing_total == 0 else "DRIFT"
        print(f"[{status_w}] Module_16..174 ⊆ FieldLean/Waves/W01..W07*.lean: missing={waves_missing_total}")
    else:
        print("[FAIL] Missing FieldLean/Waves/")
        errors += 1

    if cat_path.exists():
        cat_all, _ = extract_theorems(cat_path)
        mod177_all, _ = extract_theorems(modules_dir / "Module_177.lean")
        missing177 = sorted(mod177_all - cat_all)
        status = "PASS" if not missing177 else "DRIFT"
        print(f"[{status}] Module_177 ⊆ FieldLean/Categorical.lean: {len(mod177_all) - len(missing177)}/{len(mod177_all)} (missing={len(missing177)})")
        if missing177:
            print(f"  missing: {missing177[:10]}")
            errors += 1
    else:
        print("[FAIL] Missing FieldLean/Categorical.lean")
        errors += 1

    # 5. Zero-funext guard across all 189 Module_*.lean files + dead have/let _ := guard
    print("\n=== Hygiene Guards (Zero funext & Dead have/let _ :=) ===")
    funext_hits: list[str] = []
    dead_mod_hits = 0
    for mp in sorted(modules_dir.glob("Module_*.lean")):
        stripped = strip_comments_and_strings(mp.read_text(encoding="utf-8", errors="replace"))
        if FUNEXT_RE.search(stripped):
            funext_hits.append(mp.name)
        dead_mod_hits += len(DEAD_BIND_RE.findall(stripped))

    dead_fl_hits = 0
    for fp in sorted(fl_dir.rglob("*.lean")):
        stripped = strip_comments_and_strings(fp.read_text(encoding="utf-8", errors="replace"))
        dead_fl_hits += len(DEAD_BIND_RE.findall(stripped))

    if funext_hits:
        print(f"[DRIFT] funext detected in {len(funext_hits)} module(s): {funext_hits}")
        errors += 1
    else:
        print("[PASS] 0 funext occurrences across all 189 Module_*.lean files.")

    if dead_mod_hits or dead_fl_hits:
        print(f"[DRIFT] Dead 'have/let _ :=' bindings: modules={dead_mod_hits}, FieldLean={dead_fl_hits}")
        errors += 1
    else:
        print("[PASS] 0 dead 'have/let _ :=' bindings across Module_*.lean and FieldLean/.")

    # 6. Quick summary of axiomatic_circuits.lean
    ac_path = lean_dir / "axiomatic_circuits.lean"
    if ac_path.exists():
        ac_all, ac_pub = extract_theorems(ac_path)
        print(f"\n=== Monolith Reference ===")
        print(f"axiomatic_circuits.lean: total={len(ac_all)} (public={len(ac_pub)}, private={len(ac_all) - len(ac_pub)})")

    print(f"\nSummary: {'PASS (0 drift)' if errors == 0 else f'COMPLETED WITH {errors} FINDING(S)'}")
    return 0 if errors == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
