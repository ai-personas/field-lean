#!/usr/bin/env python3
"""Parity and drift validator across FieldLean/*, modules/Module_*, and m175..m189 monographs."""

from __future__ import annotations

import argparse
import glob
import os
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


def extract_theorems(path: Path) -> tuple[set[str], set[str]]:
    text = path.read_text(encoding="utf-8", errors="replace")
    all_thms = set(THEOREM_RE.findall(text))
    pub_thms = set(PUB_THEOREM_RE.findall(text))
    return all_thms, pub_thms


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


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify single-source parity across FieldLean/*, lean/modules/Module_*, and m175..m189 monographs."
    )
    parser.add_argument(
        "--repo-root",
        default=".",
        help="Path to FieldLean repository root (default: .)",
    )
    args = parser.parse_args()

    root = Path(args.repo_root).resolve()
    lean_dir = root / "lean"
    modules_dir = lean_dir / "modules"
    fl_dir = lean_dir / "FieldLean"
    frontier_dir = fl_dir / "Frontier"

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

    # 4. Check Module_175, 176 in FieldLean/Core.lean and Module_177 in FieldLean/Categorical.lean
    print("\n=== Core & Categorical Spine Parity (M175..M177) ===")
    core_path = fl_dir / "Core.lean"
    cat_path = fl_dir / "Categorical.lean"

    if core_path.exists():
        core_all, _ = extract_theorems(core_path)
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

    # 5. Quick summary of axiomatic_circuits.lean
    ac_path = lean_dir / "axiomatic_circuits.lean"
    if ac_path.exists():
        ac_all, ac_pub = extract_theorems(ac_path)
        print(f"\n=== Monolith Reference ===")
        print(f"axiomatic_circuits.lean: total={len(ac_all)} (public={len(ac_pub)}, private={len(ac_all) - len(ac_pub)})")

    print(f"\nSummary: {'PASS (0 drift)' if errors == 0 else f'COMPLETED WITH {errors} FINDING(S)'}")
    return 0 if errors == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
