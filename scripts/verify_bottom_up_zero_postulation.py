#!/usr/bin/env python3
"""
Strict 4-Gate Bottom-Up Zero-Postulation & Semantic Anti-Smuggling Verifier.

Gates:
  1. Prohibited axioms/tokens (custom axiom, sorry, admit, opaque, constant,
     native_decide, bv_decide, unsafe, implemented_by, extern, csimp,
     trustCompiler, ofReduceBool, #exit, set_option linter.* false, partial def
     outside Discovery.lean).
  2. Downstream continuum integration & smuggled law-binder check:
     - 2a: Checks that constructive continuum modules (`AlgebraicReal`,
       `ConstructiveReal`, `ConstructiveAnalysisExp`, `ConstructiveTrig`,
       `ConstructiveCalculus`) have non-trivial downstream importers outside
       `FieldLean.All` referencing >= 1 declared symbol, and that NO `.lean`
       file outside `All.lean` contains a dead import of a continuum module
       with 0 symbol usages.
     - 2b: Scans declaration binders for suspicious postulated law names
       (`h_laws`, `h_boltzmann`, `h_josephson`, `h_trig`, `h_exp`, `h_tanh`,
       `h_cos`, `h_sin`, `h_diode`, etc.). Refutation theorems whose return type
       is `False` are logged separately (`refutation_law_binders`); all other
       matches are hard AND semantic errors.
  3. Semantic anti-tautology & anti-smuggling checks (enforced as errors under
     `--strict-semantic`):
     - 3b: Literal syntactic `X = X` or `X ↔ X` tautology conjuncts in theorem
           conclusions.
     - 3c: Degenerate constant-zero trig witnesses (`fun _ => 0` paired with
           `fun _ => 1`) claiming `JosephsonTrigLaw` or `CosSinAdditionLaw`.
     - 3d: Misnamed `_iff` theorems/helpers whose statement contains no `↔` / `Iff`.
     - 3e: Artificial `And.intro (@...)` or `And.intro (fun ...)` pointer ledgers.
     - 3f: Vacuous fake-KCL binders and `Fin.elim0` inside `FrontierAxiomAudit.lean`
           or `All.lean`.
  4. Balanced-delimiter non-degenerate witness parser for the 9 core law
     structures (`OrderedField`, `NonOrderedField`, `BoltzmannExpLaw`,
     `HomomorphicBoltzmannExpLaw`, `BrillouinTanhLaw`, `JosephsonTrigLaw`,
     `m110_CosSinAdditionLaw`, `IsDriftDiffusionDiode`, `ExperimentalFieldComplex`).
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path
from typing import Dict, List, Set, Tuple

TARGET_LAW_STRUCTURES = [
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

CONTINUUM_MODULES = [
    "FieldLean.AlgebraicReal",
    "FieldLean.ConstructiveReal",
    "FieldLean.ConstructiveAnalysisExp",
    "FieldLean.ConstructiveTrig",
    "FieldLean.ConstructiveCalculus",
]

PROHIBITED_PATTERNS = {
    "custom axiom declaration": r"^\s*(?:private\s+|protected\s+)?axiom\b",
    "sorry token": r"\bsorry\b",
    "admit tactic": r"\badmit\b",
    "opaque declaration": r"^\s*(?:private\s+|protected\s+)?opaque\b",
    "constant declaration": r"^\s*(?:private\s+|protected\s+)?constant\b",
    "native_decide tactic": r"\bnative_decide\b",
    "bv_decide tactic": r"\bbv_decide\b",
    "unsafe keyword": r"\bunsafe\b",
    "@[implemented_by]": r"@\[[^\]]*\bimplemented_by\b",
    "@[extern]": r"@\[[^\]]*\bextern\b",
    "@[csimp]": r"@\[[^\]]*\bcsimp\b",
    "trustCompiler": r"\b(?:Lean\.)?trustCompiler\b",
    "ofReduceBool": r"\b(?:Lean\.)?ofReduceBool\b",
    "#exit": r"^\s*#exit\b",
    "linter suppression": r"\bset_option\s+linter\.[A-Za-z0-9_.]+\s+false\b",
    "partial def": r"\bpartial\s+def\b",
}

ALLOW_PARTIAL = {"lean/FieldLean/Discovery.lean"}

SUSPICIOUS_BINDER_RE = re.compile(
    r"\(\s*(h_?(?:laws?|boltzmann|brillouin|josephson|shockley|trig|sin_?add|cos_?add|exp_?add|tanh_?law|diode_?law))\s*:",
    re.IGNORECASE,
)

DECL_START_RE = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|instance|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_.']*)",
    re.MULTILINE,
)

TAUT_EQ_RE = re.compile(r"\(\s*([A-Za-z_][A-Za-z0-9_.']*)\s*=\s*\1\s*\)")
TAUT_IFF_RE = re.compile(r"\(\s*([A-Za-z_][A-Za-z0-9_.']*)\s*(?:↔|<->)\s*\1\s*\)")
DEGEN_TRIG_RE = re.compile(
    r"(?:JosephsonTrigLaw|CosSinAdditionLaw)[^\n]{0,120}(?:fun\s+_\s*=>\s*0|fun\s+_\s*=>\s*\(0)"
)
AND_INTRO_AT_RE = re.compile(r"And\.intro\s+\((?:@[A-Za-z_]|fun\b)")
FAKE_KCL_RE = re.compile(
    r"\(\s*hkcl\s*:[^)]*\bforall\b|\(\s*hkcl\s*:[^)]*∀\s+\w+\s*:\s*Fin\s+\w+\s*,\s*i\s+\w+\s*(?:=|≈ᵣ)\s*(?:0|realZero)"
)
FIN_ELIM0_RE = re.compile(r"\bFin\.elim0\b")
DEAD_IMPORT_MOD_RE = re.compile(
    r"^FieldLean\.(?:AlgebraicReal|Constructive[A-Za-z0-9_]*)$"
)


def strip_comments_and_strings(src: str) -> str:
    out: List[str] = []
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


def extract_decl_signature(stripped: str, start_idx: int) -> Tuple[str, str]:
    """Scan balanced (), [], {} up to the top-level declaration `:=` or `where` keyword (skipping `let x :=` bindings inside return types)."""
    n = len(stripped)
    depth_p = depth_b = depth_c = 0
    in_let = False
    i = start_idx
    colon_top = -1
    limit = min(n, start_idx + 12000)
    while i < limit:
        ch = stripped[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")" and depth_p > 0:
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]" and depth_b > 0:
            depth_b -= 1
        elif ch == "{":
            depth_c += 1
        elif ch == "}" and depth_c > 0:
            depth_c -= 1
        elif depth_p == 0 and depth_b == 0 and depth_c == 0:
            if colon_top != -1 and stripped.startswith("let", i):
                prev_ok = i == 0 or not (stripped[i - 1].isalnum() or stripped[i - 1] == "_")
                nxt_ok = i + 3 < n and (stripped[i + 3].isspace())
                if prev_ok and nxt_ok:
                    in_let = True
            if ch == ":" and i + 1 < n and stripped[i + 1] == "=":
                if in_let:
                    in_let = False
                    i += 2
                    continue
                sig = stripped[start_idx:i]
                ret = stripped[colon_top + 1 : i] if colon_top != -1 else sig
                return sig, ret
            if ch == ":" and (i + 1 >= n or stripped[i + 1] != "="):
                if colon_top == -1:
                    colon_top = i
            if stripped.startswith("where", i):
                prev_ok = i == 0 or not (stripped[i - 1].isalnum() or stripped[i - 1] == "_")
                nxt_ok = i + 5 >= n or not (stripped[i + 5].isalnum() or stripped[i + 5] == "_")
                if prev_ok and nxt_ok:
                    sig = stripped[start_idx:i]
                    ret = stripped[colon_top + 1 : i] if colon_top != -1 else sig
                    return sig, ret
        i += 1
    sig = stripped[start_idx:limit]
    ret = stripped[colon_top + 1 : limit] if colon_top != -1 else sig
    return sig, ret


def module_to_rel_path(mod: str) -> str:
    return "lean/" + mod.replace(".", "/") + ".lean"


def collect_module_symbols(stripped: str) -> Set[str]:
    syms: Set[str] = set()
    for m in DECL_START_RE.finditer(stripped):
        name = m.group(2)
        syms.add(name)
        if "." in name:
            syms.add(name.split(".")[-1])
    return syms


def is_refutation_return_type(ret: str) -> bool:
    return ret.strip() == "False"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", default=".")
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--strict-semantic", action="store_true")
    args = ap.parse_args()

    root = Path(args.repo_root).resolve()
    lean_dir = root / "lean"
    lean_files = sorted(lean_dir.rglob("*.lean"))
    if not lean_files:
        print(f"[FAIL] No .lean files found under {lean_dir}")
        return 1

    gate1_errors: List[str] = []
    gate2_importers: Dict[str, Set[str]] = {m: set() for m in CONTINUUM_MODULES}
    gate2_dead_imports: List[str] = []
    gate2_binders: List[str] = []
    refutation_law_binders: List[str] = []
    gate3_taut: List[str] = []
    gate3_degen_trig: List[str] = []
    gate3_misnamed_iff: List[str] = []
    gate3_and_intro: List[str] = []
    gate3_vacuous: List[str] = []
    gate4_witnesses: Dict[str, List[str]] = {k: [] for k in TARGET_LAW_STRUCTURES}

    import_re = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)

    # Pre-read stripped texts and collect declared identifiers for all continuum modules
    stripped_by_rel: Dict[str, str] = {}
    for p in lean_files:
        rel = p.relative_to(root).as_posix()
        raw = p.read_text(encoding="utf-8", errors="replace")
        stripped_by_rel[rel] = strip_comments_and_strings(raw)

    continuum_symbols: Dict[str, Set[str]] = {}
    for mod in CONTINUUM_MODULES:
        mrel = module_to_rel_path(mod)
        if mrel in stripped_by_rel:
            continuum_symbols[mod] = collect_module_symbols(stripped_by_rel[mrel])
        else:
            continuum_symbols[mod] = set()

    continuum_symbol_res: Dict[str, re.Pattern[str] | None] = {}
    for mod, syms in continuum_symbols.items():
        if syms:
            escaped = sorted((re.escape(s) for s in syms if len(s) >= 2), key=len, reverse=True)
            continuum_symbol_res[mod] = re.compile(r"\b(?:" + "|".join(escaped) + r")\b") if escaped else None
        else:
            continuum_symbol_res[mod] = None

    for p in lean_files:
        rel = p.relative_to(root).as_posix()
        stripped = stripped_by_rel[rel]
        body_no_imports = import_re.sub("", stripped)

        # Gate 1: prohibited tokens
        for label, pat in PROHIBITED_PATTERNS.items():
            if label == "partial def" and rel in ALLOW_PARTIAL:
                continue
            for m in re.finditer(pat, stripped, re.MULTILINE):
                ln = stripped.count("\n", 0, m.start()) + 1
                gate1_errors.append(f"{rel}:{ln}: {label}")

        # Gate 2a: continuum downstream imports & dead-import detection
        if rel != "lean/FieldLean/All.lean":
            for m in import_re.finditer(stripped):
                mod = m.group(1)
                if mod in gate2_importers or DEAD_IMPORT_MOD_RE.match(mod):
                    sym_re = continuum_symbol_res.get(mod)
                    if sym_re is not None and sym_re.search(body_no_imports):
                        if mod in gate2_importers:
                            gate2_importers[mod].add(rel)
                    else:
                        ln = stripped.count("\n", 0, m.start()) + 1
                        gate2_dead_imports.append(f"{rel}:{ln}: dead import {mod}")

        # Gate 3e: artificial And.intro (@...) / And.intro (fun ...) ledgers
        for m in AND_INTRO_AT_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_and_intro.append(f"{rel}:{ln}")

        # Gate 3c: degenerate trig witnesses
        for m in DEGEN_TRIG_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_degen_trig.append(f"{rel}:{ln}")

        # Gate 3f: fake-KCL binders & Fin.elim0 in FrontierAxiomAudit.lean / All.lean
        for m in FAKE_KCL_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_vacuous.append(f"{rel}:{ln}: fake-KCL binder")
        if rel in ("lean/FieldLean/FrontierAxiomAudit.lean", "lean/FieldLean/All.lean"):
            for m in FIN_ELIM0_RE.finditer(stripped):
                ln = stripped.count("\n", 0, m.start()) + 1
                gate3_vacuous.append(f"{rel}:{ln}: Fin.elim0 in {rel}")

        # Declarations (balanced delimiter parser for Gates 2b, 3b, 3d, and 4)
        for m in DECL_START_RE.finditer(stripped):
            kind = m.group(1)
            name = m.group(2)
            ln = stripped.count("\n", 0, m.start()) + 1
            sig, ret = extract_decl_signature(stripped, m.start())

            # Gate 2b: suspicious postulated law binders (refutations -> False allowed separately)
            if kind in ("theorem", "lemma", "def", "instance", "abbrev"):
                for bm in SUSPICIOUS_BINDER_RE.finditer(sig):
                    entry = f"{rel}:{ln}: {name} ({bm.group(1)})"
                    if is_refutation_return_type(ret):
                        refutation_law_binders.append(entry)
                    else:
                        gate2_binders.append(entry)

            if kind in ("theorem", "lemma"):
                if TAUT_EQ_RE.search(ret) or TAUT_IFF_RE.search(ret):
                    gate3_taut.append(f"{rel}:{ln}: {name}")
                if name.endswith("_iff") or "_iff_" in name:
                    if "↔" not in ret and "<->" not in ret and not re.search(r"\bIff\b", ret):
                        gate3_misnamed_iff.append(f"{rel}:{ln}: {name}")

            if kind in ("def", "instance", "theorem", "abbrev"):
                ret_head = ret.strip()
                for struct_name in TARGET_LAW_STRUCTURES:
                    if re.match(
                        rf"^(?:@\s*)?(?:lift06_|disc_|Real)?{re.escape(struct_name)}\b"
                        if struct_name == "HomomorphicBoltzmannExpLaw"
                        else rf"^(?:@\s*)?{re.escape(struct_name)}\b",
                        ret_head,
                    ):
                        gate4_witnesses[struct_name].append(f"{rel}:{ln}:{name}")

    # Report
    print(f"=== FieldLean 4-Gate Verification ({len(lean_files)} .lean files) ===")
    print(f"[Gate 1] Prohibited tokens/axioms: {len(gate1_errors)}")
    for e in gate1_errors[:20]:
        print(f"  - {e}")

    isolated = [m for m, imps in gate2_importers.items() if len(imps) == 0]
    print(f"[Gate 2a] Isolated continuum islands (outside All.lean): {len(isolated)} {isolated}")
    print(f"[Gate 2a] Dead continuum imports (0 symbol usages): {len(gate2_dead_imports)}")
    for d in gate2_dead_imports[:20]:
        print(f"  - {d}")
    print(f"[Gate 2b] Suspicious law binders (non-refutation): {len(gate2_binders)}")
    for b in gate2_binders[:20]:
        print(f"  - {b}")
    print(f"[Gate 2b] Valid refutation binders (-> False): {len(refutation_law_binders)}")
    for rb in refutation_law_binders[:10]:
        print(f"  - {rb}")

    print(f"[Gate 3b] Syntactic X=X / X↔X tautology conjuncts: {len(gate3_taut)}")
    print(f"[Gate 3c] Degenerate (0,1) trig witnesses: {len(gate3_degen_trig)}")
    print(f"[Gate 3d] Misnamed _iff theorems without ↔: {len(gate3_misnamed_iff)}")
    print(f"[Gate 3e] And.intro (@... / fun ...) pointer ledgers: {len(gate3_and_intro)}")
    print(f"[Gate 3f] Vacuous fake-KCL binders / Fin.elim0 audits: {len(gate3_vacuous)}")
    for v in gate3_vacuous[:20]:
        print(f"  - {v}")

    print("[Gate 4] Balanced-parser non-degenerate law witnesses:")
    missing_witnesses: List[str] = []
    for k in TARGET_LAW_STRUCTURES:
        cnt = len(gate4_witnesses[k])
        print(f"  - {k}: {cnt}")
        if cnt == 0:
            missing_witnesses.append(k)

    hard_errors = len(gate1_errors) + len(missing_witnesses) + len(gate2_binders)
    semantic_errors = (
        len(isolated)
        + len(gate2_dead_imports)
        + len(gate2_binders)
        + len(gate3_taut)
        + len(gate3_degen_trig)
        + len(gate3_misnamed_iff)
        + len(gate3_and_intro)
        + len(gate3_vacuous)
    )

    if args.strict and hard_errors > 0:
        print(f"[FAIL] --strict failed with {hard_errors} hard error(s).")
        return 1
    if args.strict_semantic and semantic_errors > 0:
        print(f"[FAIL] --strict-semantic failed with {semantic_errors} semantic finding(s).")
        return 1
    print(
        f"\nSummary: hard_errors={hard_errors}, semantic_findings={semantic_errors}, "
        f"strict={args.strict}, strict_semantic={args.strict_semantic}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
