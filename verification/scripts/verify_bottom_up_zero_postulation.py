#!/usr/bin/env python3
"""
Hardened 12-Gate Bottom-Up Zero-Postulation, Continuum Congruence, Anti-Clone, Hardware-Spec & Physics-Soundness Integrity Verifier.

Gates:
  [Gate 1] 17-Rule Prohibited Tokens / Zero Custom Axioms / Isolated `#print axioms`
  [Gate 2] Continuum Connectivity (Zero Islands / Zero Dead Imports) & Suspicious Law Binders
  [Gate 3] Anti-Ledger & Tautology Guard (Unused Fields, Tautologies, Mixed `rfl`-Evasion Tuples, Rational Padding, Docstring Fraud)
  [Gate 4] Balanced-Parser Non-Degenerate Constructive Law Witnesses
  [Gate 5] Hardware, RV32I ISA, Forwarding Pipeline, EDA (Left-Edge/VCG, Per-Sink Elmore) & Target-Bound Spec Fidelity
  [Gate 6] General Pairwise Prefix-Normalized Suite-Clone Detector & Redundant Global `GF5` Tables/Shadowing
  [Gate 7] Continuum `CauchyReal` Setoid Congruences, `SetoidOrderedFieldHom` & Non-Linear FTC (`ftc_constructive_sq`)
  [Gate 8] Structure-Field Law-Smuggling Audit & Constructive Witness Enforcement
  [Gate 9] Dimensional Homogeneity & Non-Ordered Carrier Physics Gate
  [Gate 10] Anti-Hypothesis-Smuggling & IR Topology Preservation Gate
  [Gate 11] Private Ring-Clone & File-Size Ceiling Gate
  [Gate 12] Universal Zero-Axiom Mathematical Core, Carrier Unification, Dynamic Special-Angle Bridges & Lookup-Table Gate
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

TARGET_LAW_STRUCTURES = [
    "OrderedField",
    "NonOrderedField",
    "BoltzmannExpLaw",
    "HomomorphicBoltzmannExpLaw",
    "BrillouinTanhLaw",
    "JosephsonTrigLaw",
    "zeroPi_CosSinAdditionLaw",
    "IsDriftDiffusionDiode",
    "ExperimentalFieldComplex",
]

CONTINUUM_MODULES = [
    "FieldLean.Analysis.QuadraticExtension",
    "FieldLean.Analysis.CauchyReal",
    "FieldLean.Analysis.ExponentialHyperbolic",
    "FieldLean.Analysis.TrigonometryPi",
    "FieldLean.Analysis.RiemannIntegralFTC",
    "FieldLean.Analysis.NonlinearMnaOde",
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
    "stray #print axioms in library": r"^\s*#print\s+axioms\b",
}

ALLOW_PARTIAL = {"FieldLean/Audit/DiscoveryCli.lean", "FieldLean/Automation/URingAuto.lean"}
ALLOW_PRINT_AXIOMS = {"FieldLean/Audit/AxiomAudit.lean", "FieldLean/Automation/URingAutoTests.lean"}

SUSPICIOUS_BINDER_RE = re.compile(
    r"[\(\{]\s*(h_?(?:laws?|boltzmann|brillouin|josephson|shockley|trig|"
    r"sin_?add[A-Za-z0-9_]*|cos_?add[A-Za-z0-9_]*|exp_?add[A-Za-z0-9_]*|"
    r"tanh_?law|diode_?law|clausius|carnot|first_?law|first\b|second_?law|landauer_?law))\s*:",
    re.IGNORECASE,
)

DECL_START_RE = re.compile(
    r"^[ \t]*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|instance|abbrev|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_.']*)",
    re.MULTILINE,
)

DEGEN_TRIG_RE = re.compile(
    r"(?:JosephsonTrigLaw|CosSinAdditionLaw)[\s\S]{0,400}?(?:fun\s+_\s*=>\s*\(?0\b)",
)
AND_INTRO_AT_RE = re.compile(r"And\.intro\s+\((?:@[A-Za-z_]|fun\b)")
RFL_TUPLE_LEDGER_RE = re.compile(r"⟨(?:\s*rfl\s*,){4,}\s*rfl\s*⟩")

FAKE_KCL_RE = re.compile(
    r"\(\s*hkcl\s*:[^)]*\bforall\b|\(\s*hkcl\s*:[^)]*∀\s+\w+\s*:\s*Fin\s+\w+\s*,\s*i\s+\w+\s*(?:=|≈ᵣ)\s*(?:0|realZero)"
)
FIN_ELIM0_RE = re.compile(r"\bFin\.elim0\b")
DEAD_IMPORT_MOD_RE = re.compile(
    r"^FieldLean\.Analysis\.(?:QuadraticExtension|CauchyReal|ExponentialHyperbolic|TrigonometryPi|RiemannIntegralFTC|NonlinearMnaOde)$"
)

SUITE_BLOCK_RE = re.compile(r"section\s+(Suite_[A-Za-z0-9_]+)\b([\s\S]*?)end\s+\1\b")
SUITE_PREFIX_NORM_RE = re.compile(
    r"\b(?:m\d+[a-z0-9_]*?|pohS\d+|pv_s\d+|p\d+[a-z0-9_]*?|b\d+[a-z0-9_]*?|s\d+|t\d+|spec\d+[a-z0-9_]*?|lift\d+|cross\d+)_"
)
REDUNDANT_GF5_OP_DEF_RE = re.compile(
    r"^[ \t]*(?:private\s+|protected\s+)?def\s+([A-Za-z_][A-Za-z0-9_']*gf5_?(?:add|sub|mul|neg|inv|Add|Sub|Mul|Neg|Inv|ring|Ring|field|Field)\b)",
    re.MULTILINE,
)
SHADOWED_GF5_INSTANCE_RE = re.compile(
    r"^[ \t]*(?:local\s+)?(?:private\s+)?(?:def|instance)\b[\s\S]{0,240}?:\s*(NonOrderedField\s+GF5|smc_CommRingCore\s+GF5)\s*(?::=|where\b)",
    re.MULTILINE,
)

STRUCT_FIELD_START_RE = re.compile(r"^[ \t]{2,8}\(?([A-Za-z_][A-Za-z0-9_']*)\s*:", re.MULTILINE)
ALGEBRAIC_STRUCT_RE = re.compile(
    r"(?:AlgBimodule|Bimodule|RModule|Group|RingCore|SemiringCore|"
    r"OrderedField|NonOrderedField|AssocAlgOver|Monoid|Lattice|"
    r"ECategory|EFunctor|EAdjunction|Groupoid)$"
)
ZERO_SIMP_CLAIM_RE = re.compile(r"(?:\b0\b|\bzero\b|\bno\b)\s+`?simp`?(?!_)", re.IGNORECASE)
EXEC_SIMP_RE = re.compile(r"\bsimp\b")
SCRATCH_NOTE_RE = re.compile(r"\?\s*Check:")
PRINT_AXIOMS_RE = re.compile(r"#print\s+axioms\b")
PURE_ARITH_ALLOWED_IDENTS = {"Nat", "Int", "List", "finRange", "length", "ofNat"}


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


def extract_decl_signature_and_body(stripped: str, start_idx: int, next_idx: int) -> Tuple[str, str, str]:
    n = len(stripped)
    depth_p = depth_b = depth_c = 0
    in_let = False
    i = start_idx
    colon_top = -1
    limit = min(n, next_idx, start_idx + 20000)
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
                nxt_ok = i + 3 < n and stripped[i + 3].isspace()
                if prev_ok and nxt_ok:
                    in_let = True
            if ch == ":" and i + 1 < n and stripped[i + 1] == "=":
                if in_let:
                    in_let = False
                    i += 2
                    continue
                sig = stripped[start_idx:i]
                ret = stripped[colon_top + 1 : i] if colon_top != -1 else sig
                body = stripped[i + 2 : next_idx]
                return sig, ret, body
            if ch == ":" and (i + 1 >= n or stripped[i + 1] != "="):
                if colon_top == -1:
                    colon_top = i
            if stripped.startswith("where", i):
                prev_ok = i == 0 or not (stripped[i - 1].isalnum() or stripped[i - 1] == "_")
                nxt_ok = i + 5 >= n or not (stripped[i + 5].isalnum() or stripped[i + 5] == "_")
                if prev_ok and nxt_ok:
                    sig = stripped[start_idx:i]
                    ret = stripped[colon_top + 1 : i] if colon_top != -1 else sig
                    body = stripped[i + 5 : next_idx]
                    return sig, ret, body
        i += 1
    sig = stripped[start_idx:limit]
    ret = stripped[colon_top + 1 : limit] if colon_top != -1 else sig
    return sig, ret, ""


def split_top_conjuncts(expr: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    last = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0 and ch == "∧":
            parts.append(expr[last:i].strip())
            last = i + 1
        i += 1
    tail = expr[last:].strip()
    if tail:
        parts.append(tail)
    return parts


def split_angle_tuple_elems(b_clean: str) -> List[str]:
    if not (b_clean.startswith("⟨") and b_clean.endswith("⟩")):
        return []
    inner = b_clean[1:-1]
    elems: List[str] = []
    depth = 0
    last = 0
    for idx, ch in enumerate(inner):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0 and ch == ",":
            elems.append(inner[last:idx].strip())
            last = idx + 1
    tail = inner[last:].strip()
    if tail:
        elems.append(tail)
    return elems


def strip_outer_parens(s: str) -> str:
    s = s.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        ok = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    ok = False
                    break
        if ok and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def has_syntactic_tautology_conjunct(ret: str) -> bool:
    norm_ws = lambda x: " ".join(strip_outer_parens(x).split())
    for conj in split_top_conjuncts(ret):
        c = strip_outer_parens(conj)
        if c == "True":
            return True
        depth = 0
        for idx, ch in enumerate(c):
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩" and depth > 0:
                depth -= 1
            elif depth == 0:
                if ch == "=" and (idx == 0 or c[idx - 1] not in ":<>!≈") and (idx + 1 < len(c) and c[idx + 1] not in "=>"):
                    lhs = norm_ws(c[:idx])
                    rhs = norm_ws(c[idx + 1 :])
                    if lhs and lhs == rhs:
                        return True
                elif ch == "↔":
                    lhs = norm_ws(c[:idx])
                    rhs = norm_ws(c[idx + 1 :])
                    if lhs and lhs == rhs:
                        return True
    return False


def has_closed_arithmetic_conjunct(sig: str, ret: str) -> bool:
    head_before_colon = sig.split(":", 1)[0]
    if "(" not in head_before_colon and "{" not in head_before_colon:
        return False
    conjs = split_top_conjuncts(ret)
    if len(conjs) < 2:
        return False
    ident_re = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")
    for conj in conjs:
        c = strip_outer_parens(conj)
        if not any(op in c for op in ("=", "<", "≤", ">", "≥", "≠")):
            continue
        if not re.search(r"\b\d+\b", c):
            continue
        idents = set(ident_re.findall(c))
        if idents <= PURE_ARITH_ALLOWED_IDENTS:
            return True
    return False


def extract_preceding_docstring(raw: str, decl_start: int) -> str:
    prefix = raw[max(0, decl_start - 2500) : decl_start]
    end_idx = prefix.rfind("-/")
    if end_idx == -1:
        return ""
    between = prefix[end_idx + 2 :].strip()
    if between and not between.startswith("@["):
        return ""
    start_idx = prefix.rfind("/--", 0, end_idx)
    if start_idx == -1:
        return ""
    return prefix[start_idx + 3 : end_idx]


def check_docstring_fraud(rel: str, ln: int, name: str, doc: str, sig: str, ret: str) -> List[str]:
    issues: List[str] = []
    if not doc:
        return issues
    doc_l = doc.lower()
    stmt = (sig + " " + ret).lower()
    if "abcd" in doc_l and "determinant" in doc_l:
        if not any(tok in stmt for tok in ("abcd", "det", "mat", "a *", "* d", "ad - bc", "a1 a2", "za1 za2")):
            issues.append(f"{rel}:{ln}: {name}: docstring claims ABCD determinant conservation absent from statement")
    if "two exact midpoint steps" in doc_l and "j2 = 0" in doc_l:
        if "step" not in stmt and "j2" not in stmt and "j0" not in stmt:
            issues.append(f"{rel}:{ln}: {name}: docstring claims 2-step midpoint dynamics & j2=0 absent from statement")
    if "galois correspondence" in doc_l and "null-cone" in doc_l and "bijection" in name.lower():
        if "nullcone" not in stmt.replace("_", "") and "null" not in ret.lower():
            issues.append(f"{rel}:{ln}: {name}: claims Weyl null-cone bijection without null-cone domain/codomain")
    if name.endswith("_exact_bijection"):
        if "↔" not in ret and "bijective" not in stmt and "xb" not in ret.split("=")[-1]:
            if ret.count("=") <= 2 and "xb" not in ret.split("∧")[0].split("=")[-1]:
                issues.append(f"{rel}:{ln}: {name}: named `_exact_bijection` without proving full inverse/bijection")
    if name.endswith("_orderedField_bridge_and_duality_transfer"):
        if ("wheatstone" in doc_l or "mosfet" in doc_l or "boucherot" in doc_l or "conservation" in doc_l):
            if "* 0 = 0" in ret or "* (0 * 0) = 0" in ret or "c.mul c.zero" in ret or ".mul a c.zero = c.zero" in ret:
                issues.append(f"{rel}:{ln}: {name}: docstring claims circuit/conservation law while proving multiplication by zero")
    return issues


def check_hardware_and_math_fidelity(root: Path, raw_by_rel: Dict[str, str], stripped_by_rel: Dict[str, str]) -> List[str]:
    findings: List[str] = []

    for spec_rel, pfx in [
        ("FieldLean/Hardware/Specs/ComplexSpefGf5FoundrySoc.lean", "spec13"),
        ("FieldLean/Hardware/Specs/KurokawaYeeCauerBistSoc.lean", "spec14"),
    ]:
        s = stripped_by_rel.get(spec_rel, "")
        if s:
            if re.search(r"\|\s*\.par\s+g1\s+g2\s*=>[^\n]*\bcomp\b", s):
                findings.append(f"{spec_rel}: `.par g1 g2` lowered identically to sequential `comp`")
            if re.search(rf"def\s+{pfx}CritCombDelayPs[\s\S]{{0,350}}?\|\s*\.par\s+g1\s+g2\s*=>\s*{pfx}CritCombDelayPs\s+g1\s*\+\s*{pfx}CritCombDelayPs\s+g2", s):
                findings.append(f"{spec_rel}: `{pfx}CritCombDelayPs` adds parallel `.par` delays instead of `Nat.max`")
            if re.search(rf"\|\s*\.feedback_comb\b[^=\n]*=>\s*{pfx}LowerGraphToSyncIr\s+g\b", s):
                findings.append(f"{spec_rel}: `.feedback_comb` silently drops feedback loop during lowering")

    s189 = stripped_by_rel.get("FieldLean/Hardware/Specs/SyncStreamIrBase.lean", "")
    if s189 and re.search(r"def\s+primCutsDigitalCombLoop[\s\S]{0,300}?\|\s*_\s*=>\s*true", s189):
        findings.append("FieldLean/Hardware/Specs/SyncStreamIrBase.lean: `primCutsDigitalCombLoop` uses unsound wildcard `| _ => true`")

    s187 = stripped_by_rel.get("FieldLean/Hardware/Specs/PcbTileIrBase.lean", "")
    if s187:
        m = re.search(r"structure\s+RationalVal\s+where([\s\S]{0,200}?)(?:deriving|\n\n)", s187)
        if m and "den_pos" not in m.group(1) and "0 < den" not in m.group(1) and "den ≠ 0" not in m.group(1):
            findings.append("FieldLean/Hardware/Specs/PcbTileIrBase.lean: `RationalVal` lacks `0 < den` / `den ≠ 0` invariant")

    shw = stripped_by_rel.get("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean", "")
    if shw:
        if re.search(r"def\s+stepPipe[\s\S]{0,900}?\|\s*some\s*\(\s*_\s*,\s*[A-Za-z0-9_']+\s*\)", shw):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `stepPipe` discards pipeline latch PC `(_, inst)`")
        if re.search(r"theorem\s+rv32i_alu_to_alu_forwarding_matches_sequential[\s\S]{0,900}?rd\s*:=\s*none", shw):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: forwarding theorem hardcodes `memWb := { rd := none }`")
        # Part B Check 5.19: LUI and AUIPC explicit wrap32 in stepArchRv32i
        m_arch = re.search(r"def\s+stepArchRv32i\b([\s\S]{0,1200}?)\|\s*\.jType\b", shw)
        if not m_arch or not re.search(r"\.uType\s+\.lui\b[^\n]*\bwrap32\s*\(", m_arch.group(1)) or not re.search(r"\.uType\s+\.auipc\b[^\n]*\bwrap32\s*\(", m_arch.group(1)):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `stepArchRv32i` omits explicit `wrap32` on `LUI` / `AUIPC`")
        if "theorem rv32i_auipc_lui_wrap32_overflow_safe" not in shw:
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: missing `rv32i_auipc_lui_wrap32_overflow_safe`")
        # Part B Check 5.20: Unified data-carrying 5-stage forwarding pipeline
        if "structure ForwardPipeState" not in shw or "def stepForwardPipe" not in shw or "theorem stepForwardPipe_alu_chain_matches_arch" not in shw:
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `ForwardLatch` not integrated into unified 5-stage `ForwardPipeState` / `stepForwardPipe`")
        else:
            m_fp = re.search(r"def\s+stepForwardPipe\b([\s\S]{0,2600}?)(?:theorem|end\s+VerifiedFoundry)", shw)
            if not m_fp or "evalExForwardLatch" not in m_fp.group(1):
                findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `stepForwardPipe` does not evaluate EX bypass latches via `evalExForwardLatch`")
            else:
                fp_body = m_fp.group(1)
                if re.search(r"evalExForwardLatch\s+p\.arch\.regs\b", fp_body) or re.search(
                    r"evalExControlWithForward\s+p\.arch\.regs\b", fp_body
                ):
                    findings.append(
                        "FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `stepForwardPipe` passes pre-WB `p.arch.regs` instead of post-WB `sAfterWb.regs` (breaks load-use forwarding)"
                    )
        if "theorem stepForwardPipe_load_use_hazard_matches_arch" not in shw:
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: missing `stepForwardPipe_load_use_hazard_matches_arch`")

        # Part B Check 5.26: RV32I signed JAL (21-bit) and B-type branch (13-bit) offset sign extension
        if "def signExt13To32" not in shw or "def signExt21To32" not in shw:
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: missing `signExt13To32` / `signExt21To32` for RV32I branch/JAL offsets")
        m_arch_full = re.search(r"def\s+stepArchRv32i\b([\s\S]*?)\n(?:private\s+)?(?:def|structure|theorem)\s+", shw)
        if not m_arch_full or not re.search(r"\|\s*\.jType\b[\s\S]{0,220}?signExt21To32", m_arch_full.group(1)) or not re.search(
            r"\|\s*\.bType\b[\s\S]{0,300}?signExt13To32", m_arch_full.group(1)
        ):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `stepArchRv32i` omits `signExt21To32` / `signExt13To32` on `JAL` / `B-type` PC targets")
        m_ex_ctrl = re.search(r"def\s+evalExControlWithForward\b([\s\S]*?)\n(?:private\s+)?(?:def|structure|theorem)\s+", shw)
        if not m_ex_ctrl or not re.search(r"\|\s*\.jType\b[\s\S]{0,220}?signExt21To32", m_ex_ctrl.group(1)) or not re.search(
            r"\|\s*\.bType\b[\s\S]{0,300}?signExt13To32", m_ex_ctrl.group(1)
        ):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `evalExControlWithForward` omits `signExt21To32` / `signExt13To32` on `JAL` / `B-type` redirects")
        if "theorem rv32i_backward_jal_and_branch_signext_redirect" not in shw:
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: missing `rv32i_backward_jal_and_branch_signext_redirect`")

        # Part B Check 5.27: 32-bit wrap32 byte-offset wrapping in readMem*/writeMem* & dead hazard check in stepPipe
        for mem_fn in (
            "readMemByte",
            "writeMemByte",
            "readMemHalf",
            "writeMemHalf",
            "readMemWord",
            "writeMemWord",
        ):
            mm = re.search(rf"def\s+{mem_fn}\b([\s\S]*?)\n(?:private\s+)?(?:def|structure|theorem|end)\s+", shw)
            if not mm:
                findings.append(f"FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: missing `{mem_fn}`")
            else:
                mbody = re.sub(r"wrap32\s*\(\s*addr\s*\+\s*[123]\s*\)", "WRAPPED_OFFSET", mm.group(1))
                if "wrap32" not in mm.group(1) and "WRAPPED_OFFSET" not in mbody:
                    findings.append(f"FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `{mem_fn}` lacks `wrap32` on 32-bit byte address offsets")
                elif re.search(r"\baddr\s*\+\s*[123]\b", mbody):
                    findings.append(f"FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `{mem_fn}` passes unwrapped `addr + k` without `wrap32`")

        m_sp = re.search(r"def\s+stepPipe\b([\s\S]*?)\n(?:private\s+)?(?:def|structure|theorem)\s+", shw)
        if m_sp and re.search(r"\|\s*none\s*=>[\s\S]{0,250}?isLoadUseHazard", m_sp.group(1)):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `stepPipe` contains dead `isLoadUseHazard` branch inside `| none =>`")

        # Part B Check 5.28: Calma GDSII v6.0 binary stream record framing & closed-box verification
        m_units = re.search(r"def\s+gdsUnitsRec\b([\s\S]{0,260}?)(?:private\s+def|def)\s+", shw)
        if not m_units or "replicate 16 0" in m_units.group(1):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `gdsUnitsRec` emits all-zero `0.0` IBM excess-64 scale factors")
        m_gstr = re.search(r"def\s+encodeGdsStringRec\b([\s\S]{0,200}?)(?:private\s+def|def)\s+", shw)
        if not m_gstr or "4 + cs.length" not in m_gstr.group(1):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `encodeGdsStringRec` omits 4-byte record header from GDSII record length")
        if re.search(r"\[\s*0x00\s*,\s*0x0[aA]\s*,\s*0x0[eE]\s*,\s*0x02\s*\]", shw):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: invalid 10-byte `DATATYPE` (`0x0E02`) record header in GDSII encoder/decoder")
        for gfn in ("encodeGdsStruct", "compileLayoutToGdsiiBytes"):
            mg = re.search(rf"def\s+{gfn}\b([\s\S]{{0,500}}?)(?:private\s+def|def|theorem)\s+", shw)
            if mg and re.search(r"encodeU16BE\s+[A-Za-z0-9_.]+\.length", mg.group(1)):
                findings.append(f"FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `{gfn}` injects non-standard un-headered count prefix into GDSII stream")
        m_drect = re.search(r"def\s+decodeGdsRect\b([\s\S]*?)\n(?:private\s+)?(?:def|structure|theorem)\s+", shw)
        if not m_drect or re.search(r"decode[UI]32(?:BE|Pair)[\s\S]{0,120}?some\s*\(\s*(?:_\b|[^,)]+,\s*_\b)", m_drect.group(1)) or "x0 == x4" not in m_drect.group(1) or "y0 == y4" not in m_drect.group(1):
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: `decodeGdsRect` discards `XY` polygon coordinates without closure validation")
        if "theorem decodeGdsRect_rejects_unclosed_xy" not in shw:
            findings.append("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean: missing `decodeGdsRect_rejects_unclosed_xy`")

    sbio = stripped_by_rel.get("FieldLean/Hardware/Specs/Rv32iEdgeAiBiomedicalSoc.lean", "")
    if sbio:
        if re.search(r"\|\s*51\s*,\s*2\s*=>[\s\S]{0,160}?Nat\.blt", sbio):
            findings.append("FieldLean/Hardware/Specs/Rv32iEdgeAiBiomedicalSoc.lean: signed `SLT` (opcode 51, funct3 2) implemented with unsigned `Nat.blt`")
        # Part B Check 5.21: funct7 SUB vs ADD discrimination in biomedRv32iStep
        m_bstep = re.search(r"def\s+biomedRv32iStep\b([\s\S]{0,8000}?)def\s+biomedRv32iRun\b", sbio)
        if not m_bstep or "funct7" not in m_bstep.group(1) or not re.search(r"\|\s*51\s*,\s*0\s*=>[\s\S]{0,260}?funct7\s+32", m_bstep.group(1)):
            findings.append("FieldLean/Hardware/Specs/Rv32iEdgeAiBiomedicalSoc.lean: `biomedRv32iStep` ignores `funct7` (`SUB` vs `ADD`) on opcode `(51, 0)`")
        if "theorem biomed_rv32i_sub_vs_add_funct7_discrimination" not in sbio:
            findings.append("FieldLean/Hardware/Specs/Rv32iEdgeAiBiomedicalSoc.lean: missing `biomed_rv32i_sub_vs_add_funct7_discrimination`")

    szob = stripped_by_rel.get("FieldLean/Hardware/Specs/ZobelRfAfe.lean", "")
    if szob and "r0_ohm := 100" in szob and re.search(r"let\s+r0\b[^\n]*mkRat\s+50\s+1", szob):
        findings.append("FieldLean/Hardware/Specs/ZobelRfAfe.lean: spec `r0_ohm := 100` contradicted by signoff `r0 := 50`")

    ssol = stripped_by_rel.get("FieldLean/Hardware/Specs/SolarMpptDabMicrogrid.lean", "")
    if ssol and "dab_bridge 96000 48000" in ssol and re.search(r"let\s+v1\b[^\n]*mkRat\s+400\s+1", ssol):
        findings.append("FieldLean/Hardware/Specs/SolarMpptDabMicrogrid.lean: spec `96V->48V` contradicted by signoff `v1 := 400`")

    skur = stripped_by_rel.get("FieldLean/Hardware/Specs/KurokawaYeeCauerBistSoc.lean", "")
    if skur and "period_ps := 4000" in skur and "10000" in skur:
        if re.search(r"spec14_concrete_sta_dag[\s\S]{0,800}?10000", skur):
            findings.append("FieldLean/Hardware/Specs/KurokawaYeeCauerBistSoc.lean: 250 MHz (`4000 ps`) spec signed off against `10000 ps` STA budget")

    sddc = stripped_by_rel.get("FieldLean/Hardware/Specs/DdcSdrRadarBasebandSoc.lean", "")
    if sddc and "cic_decimator 18 4 32" in sddc and re.search(r"let\s+R\s*:=\s*8\b", sddc):
        findings.append("FieldLean/Hardware/Specs/DdcSdrRadarBasebandSoc.lean: spec `CIC(M=4,R=32)` contradicted by signoff `R := 8, M := 3`")

    secg_raw = raw_by_rel.get("FieldLean/Hardware/Specs/BiomedicalEcgAiSoc.lean", "")
    if secg_raw and "sar_adc_cdac 10 " in secg_raw and "12-bit SAR-ADC" in secg_raw:
        findings.append("FieldLean/Hardware/Specs/BiomedicalEcgAiSoc.lean: 10-bit `sar_adc_cdac 10` mislabeled `12-bit SAR-ADC`")

    # Part B Check 5.25: Spec 01 & Spec 03 concrete_rat_signoff bound directly to target efficiency_min_pct
    ssmp = stripped_by_rel.get("FieldLean/Hardware/Specs/Smps1Kw400vTo48v.lean", "")
    if ssmp:
        m01 = re.search(
            r"theorem\s+spec_1kw_smps_concrete_rat_signoff\b([\s\S]{0,1600}?)(?=\n(?:private\s+|protected\s+)?(?:theorem|lemma|def|end\s+AxiomaticCircuits)|$)",
            ssmp,
        )
        if not m01 or "smps_1kw_power_target" not in m01.group(1) or "efficiency_min_pct" not in m01.group(1) or "mkRat 95 100" in m01.group(1):
            findings.append("FieldLean/Hardware/Specs/Smps1Kw400vTo48v.lean: `spec_1kw_smps_concrete_rat_signoff` decoupled from `smps_1kw_power_target.efficiency_min_pct` (96%)")

    sev = stripped_by_rel.get("FieldLean/Hardware/Specs/EvZvsLlc3Kw2.lean", "")
    if sev:
        m03 = re.search(
            r"theorem\s+spec_3kw2_800v_ev_concrete_rat_signoff\b([\s\S]{0,1600}?)(?=\n(?:private\s+|protected\s+)?(?:theorem|lemma|def|end\s+AxiomaticCircuits)|$)",
            sev,
        )
        if not m03 or "ev_3kw2_power_target" not in m03.group(1) or "efficiency_min_pct" not in m03.group(1) or "mkRat 120 1" in m03.group(1) or "mkRat 96 100" in m03.group(1):
            findings.append("FieldLean/Hardware/Specs/EvZvsLlc3Kw2.lean: `spec_3kw2_800v_ev_concrete_rat_signoff` decoupled from `ev_3kw2_power_target.efficiency_min_pct` (97%)")

    # Part B Check 5.24: Spec 15 semantic directional arm-clone check
    s3dic = stripped_by_rel.get("FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean", "")
    if s3dic:
        if re.search(r"def\s+spec15s43_branchZ[^\n]*\(_dir\s*:\s*Bool\)", s3dic):
            findings.append("FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean: `spec15s43_branchZ` ignores `_dir : Bool` making zero-skew vacuous `rfl`")
        for m_arm in re.finditer(r"let\s+armPos\s*:=\s*([\s\S]{10,400}?)\s+let\s+armNeg\s*:=\s*([\s\S]{10,400}?)\s+match\s+dir\s+with", s3dic):
            pos_norm = " ".join(m_arm.group(1).split())
            neg_norm = " ".join(m_arm.group(2).split())
            if pos_norm == neg_norm:
                findings.append("FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean: `armPos` and `armNeg` are syntactically identical clones (tautological directional symmetry)")
        if "structure spec15s43_DirCTree64Params" not in s3dic or "def spec15s43_trueDirDelay64" not in s3dic or "theorem spec15s43_trueDirDelay64_balanced_zero_skew" not in s3dic:
            findings.append("FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean: missing genuine two-arm `spec15s43_DirCTree64Params` / `spec15s43_trueDirDelay64_balanced_zero_skew`")

    # Part B Check 5.22: M188 forward Left-Edge sweep, membership iff & VCG acyclicity
    sm188 = stripped_by_rel.get("FieldLean/Hardware/TracedMonoidalRtlRouter.lean", "")
    if sm188:
        m = re.search(r"def\s+rtl_assignLeftEdgeTracks([\s\S]{0,400}?)(?:theorem|def|private)", sm188)
        if m and "sort" not in m.group(1).lower():
            findings.append("FieldLean/Hardware/TracedMonoidalRtlRouter.lean: `rtl_assignLeftEdgeTracks` omits left-edge coordinate sorting")
        if re.search(r"def\s+rtl_assignSortedTracks\b[\s\S]{0,250}?\|\s*iv\s*::\s*rest\s*=>\s*rtl_insertIntoTracks\b[^\n]*\(rtl_assignSortedTracks\b", sm188):
            findings.append("FieldLean/Hardware/TracedMonoidalRtlRouter.lean: `rtl_assignSortedTracks` packs right-to-left (`foldr`) instead of forward left-to-right")
        if "def rtl_assignSortedTracksAcc" not in sm188 or "theorem rtl_assignLeftEdgeTracks_mem_iff" not in sm188:
            findings.append("FieldLean/Hardware/TracedMonoidalRtlRouter.lean: missing forward `rtl_assignSortedTracksAcc` or `rtl_assignLeftEdgeTracks_mem_iff`")
        if "def rtl_vcgOrderValid" not in sm188 or "theorem rtl_vcg_topological_track_order_no_vertical_overlap" not in sm188:
            findings.append("FieldLean/Hardware/TracedMonoidalRtlRouter.lean: missing VCG vertical constraint soundness `rtl_vcgOrderValid` / `rtl_vcg_topological_track_order_no_vertical_overlap`")

    # Part B Check 5.23: M189 cSeg inclusion + per-sink path Elmore delay
    sm189 = stripped_by_rel.get("FieldLean/Hardware/SynchronousStreamCoalgebra.lean", "")
    if sm189:
        if re.search(r"def\s+syncSpef_rcTreeElmoreDelay\b[\s\S]{0,220}?\|\s*\.branch\s+rSeg\s+_\s+children\b", sm189):
            findings.append("FieldLean/Hardware/SynchronousStreamCoalgebra.lean: `syncSpef_rcTreeElmoreDelay` discards segment capacitance `cSeg` (`.branch rSeg _ children`)")
        if "def syncSpef_rcTreeSinkPathDelay" not in sm189 or "theorem syncSpef_rcTreeSinkPathDelay_le_treeElmoreDelay" not in sm189:
            findings.append("FieldLean/Hardware/SynchronousStreamCoalgebra.lean: missing per-sink path-addressed Elmore delay `syncSpef_rcTreeSinkPathDelay`")

    sdag = stripped_by_rel.get("FieldLean/Hardware/UnifiedHardwareCompiler.lean", "")
    if sdag:
        if "combDelay" in sdag and len(re.findall(r"\bcombDelay\b", sdag)) <= 1:
            findings.append("FieldLean/Hardware/UnifiedHardwareCompiler.lean: `SeqGraph.combDelay` declared in retiming graph but never used")
        if re.search(r"theorem\s+e12_decade_coverage_within_10pct[\s\S]{0,250}?\(hhi\s*:\s*t\s*≤\s*82\)", sdag):
            findings.append("FieldLean/Hardware/UnifiedHardwareCompiler.lean: `e12_decade_coverage_within_10pct` truncates decade at `t ≤ 82` (missing `83..99` wrap-around)")

    scat = stripped_by_rel.get("FieldLean/Algebra/SymmetricMonoidalCategory.lean", "")
    if scat:
        m = re.search(r"structure\s+AssocAlgOver\s+\{R\s*:\s*Type\s+u\}\s*\(C\s*:\s*smc_CommRingCore\s+R\)([\s\S]{0,600}?)structure\s+AlgBimodule", scat)
        if m and "smul" not in m.group(1):
            findings.append("FieldLean/Algebra/SymmetricMonoidalCategory.lean: `AssocAlgOver` takes phantom `{R} (C : smc_CommRingCore R)` without `smul` scalar action")

    sb08_raw = raw_by_rel.get("FieldLean/Synthesis/MonoidalCoherenceCohomology.lean", "")
    sb08 = stripped_by_rel.get("FieldLean/Synthesis/MonoidalCoherenceCohomology.lean", "")
    if sb08 and "mac_lane" in sb08 and "pentagon" not in sb08 and "triangle" not in sb08:
        if "coherence" in sb08_raw.lower():
            findings.append("FieldLean/Synthesis/MonoidalCoherenceCohomology.lean: claims Mac Lane coherence without ever invoking `pentagon` or `triangle`")

    scr = stripped_by_rel.get("FieldLean/Analysis/CauchyReal.lean", "")
    if scr:
        m = re.search(r"structure\s+SetoidOrderedField[\s\S]{0,4500}?\b(?:theorem|def)\s+", scr)
        if m and "pos_congr" not in m.group(0):
            findings.append("FieldLean/Analysis/CauchyReal.lean: `SetoidOrderedField` lacks `pos_congr` / `lt_congr` congruence fields")

    sw01 = stripped_by_rel.get("FieldLean/Circuits/ElectrodynamicConservation.lean", "")
    if sw01 and "def jjWeierstrassRationalJosephsonTrigLaw" in sw01:
        m = re.search(r"def\s+jjWeierstrassRationalJosephsonTrigLaw[\s\S]{0,300}", sw01)
        if m and "JosephsonTrigLaw" in m.group(0):
            raw_w01 = raw_by_rel.get("FieldLean/Circuits/ElectrodynamicConservation.lean", "")
            idx = sw01.find("def jjWeierstrassRationalJosephsonTrigLaw")
            doc_near = raw_w01[max(0, idx - 400) : idx + 200].lower()
            if "non-periodic" not in doc_near and "stereographic" not in doc_near:
                findings.append("FieldLean/Circuits/ElectrodynamicConservation.lean: `jjWeierstrassRationalJosephsonTrigLaw` claims Josephson trig without disclosing non-periodic stereographic model")

    sm191_raw = raw_by_rel.get("FieldLean/Topology/HigherDimLinksSheavesFractons.lean", "")
    sm191 = stripped_by_rel.get("FieldLean/Topology/HigherDimLinksSheavesFractons.lean", "")
    if sm191 and "def t07_hyp73Boundary" in sm191 and "t07_hyp73_cheeger_linear_bound" in sm191:
        idx = sm191.find("def t07_hyp73Boundary")
        if "FinGraph" not in sm191[idx : idx + 6500] or "recurrence" not in sm191_raw[max(0, idx - 300) : idx + 3500].lower():
            findings.append("FieldLean/Topology/HigherDimLinksSheavesFractons.lean: `t07_hyp73_cheeger_linear_bound` proves 1D recurrence without graph cut or recurrence qualification")
    if sm191 and (
        "def t07_hyp73Degree3PatchGraph" not in sm191
        or "theorem t07_hyp73_degree3_patch_trivalent_and_cheeger" not in sm191
    ):
        findings.append("FieldLean/Topology/HigherDimLinksSheavesFractons.lean: missing degree-3 trivalent `{7,3}` patch graph `t07_hyp73Degree3PatchGraph` / `t07_hyp73_degree3_patch_trivalent_and_cheeger`")

    if sm188 and (
        "def rtl_columnDensityAt" not in sm188
        or "theorem rtl_assignLeftEdgeTracks_achieves_clique_density" not in sm188
    ):
        findings.append("FieldLean/Hardware/TracedMonoidalRtlRouter.lean: missing constructive Left-Edge clique-density attainment `rtl_columnDensityAt` / `rtl_assignLeftEdgeTracks_achieves_clique_density`")

    if sdag and (
        "theorem retiming_zero_reg_path_arrival_telescope" not in sdag
        or "theorem retiming_bellman_ford_arrival_certifies_clock_period_feasible" not in sdag
    ):
        findings.append("FieldLean/Hardware/UnifiedHardwareCompiler.lean: missing multi-hop Bellman-Ford arrival-time retiming `retiming_zero_reg_path_arrival_telescope` / `retiming_bellman_ford_arrival_certifies_clock_period_feasible`")

    if scat and (
        not re.search(r"\bRLinearHochschild2Cocycle\b", scat)
        or not re.search(r"\bRLinearHochschildH2Setoid\b", scat)
    ):
        findings.append("FieldLean/Algebra/SymmetricMonoidalCategory.lean: missing `R`-linear Hochschild cohomology `RLinearHochschild2Cocycle` / `RLinearHochschildH2Setoid`")

    sb11 = stripped_by_rel.get("FieldLean/Synthesis/CategoricalStockSynthesis.lean", "")
    if sb11 and "theorem b11_truncCubic_nontrivial_in_rlinear_hochschildH2Setoid" not in sb11:
        findings.append("FieldLean/Synthesis/CategoricalStockSynthesis.lean: missing `b11_truncCubic_nontrivial_in_rlinear_hochschildH2Setoid`")

    sm184 = stripped_by_rel.get("FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean", "")
    if sm184 and "theorem mre_kapitza_berry_second_law_carnot_work_bound" not in sm184:
        findings.append("FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean: missing Second-Law Clausius-Carnot work bound `mre_kapitza_berry_second_law_carnot_work_bound`")

    sm178 = stripped_by_rel.get("FieldLean/Physics/SymplecticCapacitiveDesalination.lean", "")
    if sm178 and "theorem cdi_continuum_logarithmic_gibbs_mixing_pos" not in sm178:
        findings.append("FieldLean/Physics/SymplecticCapacitiveDesalination.lean: missing continuum `CauchyReal` logarithmic Gibbs theorem `cdi_continuum_logarithmic_gibbs_mixing_pos`")

    return findings


def check_clone_suites(stripped_by_rel: Dict[str, str]) -> List[str]:
    findings: List[str] = []
    sm192 = stripped_by_rel.get("FieldLean/Topology/PolytopesOctonionsHaahCode.lean", "")
    if "Suite_M192_S12" in sm192 and "Suite_M192_S22" in sm192:
        if re.search(r"def\s+pohS12_octMul\b", sm192) and re.search(r"def\s+pohS22_octMul\b", sm192):
            findings.append("FieldLean/Topology/PolytopesOctonionsHaahCode.lean: `Suite_M192_S22` is a 95% renamed clone of `Suite_M192_S12` (`pohS12_*` -> `pohS22_*`)")

    # General pairwise prefix-normalized Suite_* clone detector across all .lean files
    suites: List[Tuple[str, str, int, Set[str]]] = []
    for rel, s in sorted(stripped_by_rel.items()):
        for m in SUITE_BLOCK_RE.finditer(s):
            sname = m.group(1)
            norm_lines = [
                " ".join(SUITE_PREFIX_NORM_RE.sub("SUITE_", ln).split())
                for ln in m.group(2).splitlines()
            ]
            norm_lines = [
                ln for ln in norm_lines
                if len(ln) >= 12 and not ln.startswith(("section ", "end ", "variable ", "open ", "set_option "))
            ]
            if len(norm_lines) >= 70:
                suites.append((rel, sname, len(norm_lines), set(norm_lines)))

    for i in range(len(suites)):
        r1, n1, c1, s1 = suites[i]
        for j in range(i + 1, len(suites)):
            r2, n2, c2, s2 = suites[j]
            ov = len(s1 & s2) / min(len(s1), len(s2))
            thresh = 0.60 if r1 == r2 else 0.65
            if ov >= thresh:
                findings.append(
                    f"{r1}:{n1} ({c1} lines) <-> {r2}:{n2} ({c2} lines): "
                    f"{ov * 100:.1f}% normalized line overlap (threshold {thresh * 100:.0f}%)"
                )

    allowed_gf5_op_files = {
        "FieldLean/Algebra/OrderedAndFiniteFields.lean",
        "FieldLean/Algebra/HochschildAndMultiSystem.lean",
        "FieldLean/Core/Functors/QuotientAndFiniteFields.lean",
    }
    for rel, s in sorted(stripped_by_rel.items()):
        if rel not in allowed_gf5_op_files:
            op_hits = [m.group(1) for m in REDUNDANT_GF5_OP_DEF_RE.finditer(s)]
            if op_hits:
                findings.append(
                    f"{rel}: {len(op_hits)} redundant suite/module-local GF5 arithmetic/ring/field `def`s (use `GF5.*` or `univGF5CommRingCore`): {op_hits[:5]}"
                )
        for m in SHADOWED_GF5_INSTANCE_RE.finditer(s):
            cls = " ".join(m.group(1).split())
            if cls == "NonOrderedField GF5" and rel != "FieldLean/Algebra/OrderedAndFiniteFields.lean":
                ln = s.count("\n", 0, m.start()) + 1
                findings.append(f"{rel}:{ln}: forbidden shadowing `NonOrderedField GF5` instance/def outside OrderedAndFiniteFields.lean")
            elif cls == "smc_CommRingCore GF5" and rel != "FieldLean/Algebra/HochschildAndMultiSystem.lean":
                ln = s.count("\n", 0, m.start()) + 1
                findings.append(f"{rel}:{ln}: forbidden duplicate `smc_CommRingCore GF5` def outside HochschildAndMultiSystem.lean (use `univGF5CommRingCore`)")
    return findings


def check_continuum_setoid_congruences(stripped_by_rel: Dict[str, str]) -> List[str]:
    """Gate 7: Verify Part C CauchyReal setoid congruences, SetoidOrderedFieldHom, and non-linear FTC."""
    findings: List[str] = []

    sexp = stripped_by_rel.get("FieldLean/Analysis/ExponentialHyperbolic.lean", "")
    for sym in (
        "realInvPos_congr",
        "realCosh_congr",
        "realSinh_congr",
        "realTanh_congr",
        "realShockleyCurrent_congr",
        "realTanh_bounds",
    ):
        if not re.search(rf"\b(?:theorem|def)\s+{sym}\b", sexp):
            findings.append(f"FieldLean/Analysis/ExponentialHyperbolic.lean: missing exported `{sym}`")
    m_tb = re.search(r"(?:theorem|def)\s+realTanh_bounds\b([\s\S]{0,300}?):=", sexp)
    if m_tb and "<ᵣ" not in m_tb.group(1):
        findings.append("FieldLean/Analysis/ExponentialHyperbolic.lean: `realTanh_bounds` lacks strict `<ᵣ` constructive bounds")

    strig = stripped_by_rel.get("FieldLean/Analysis/TrigonometryPi.lean", "")
    for sym in (
        "realCos_congr",
        "realSin_congr",
        "realSinc_congr",
        "realSincHalfDiff_congr",
    ):
        if not re.search(rf"\b(?:theorem|def)\s+{sym}\b", strig):
            findings.append(f"FieldLean/Analysis/TrigonometryPi.lean: missing exported `{sym}`")
    m_jlaw = re.search(r"structure\s+RealJosephsonTrigLaw\b[^=\n]*?\bwhere\b([\s\S]{0,2000}?)(?:theorem|def)\s+", strig)
    if not m_jlaw:
        findings.append("FieldLean/Analysis/TrigonometryPi.lean: missing `structure RealJosephsonTrigLaw`")
    else:
        for fld in ("sin_congr", "cos_congr", "sincHalfDiff_congr"):
            if fld not in m_jlaw.group(1):
                findings.append(f"FieldLean/Analysis/TrigonometryPi.lean: `RealJosephsonTrigLaw` missing congruence field `{fld}`")

    scalc = stripped_by_rel.get("FieldLean/Analysis/RiemannIntegralFTC.lean", "")
    for sym in ("realLnPos_congr", "hasUniformDeriv_sq", "ftc_constructive_sq"):
        if not re.search(rf"\b(?:theorem|def)\s+{sym}\b", scalc):
            findings.append(f"FieldLean/Analysis/RiemannIntegralFTC.lean: missing exported `{sym}`")

    sbud = stripped_by_rel.get("FieldLean/Analysis/ThermodynamicBounds.lean", "")
    for dup_sym in ("bud_realLnPos_congr", "bud_realInvPos_congr"):
        if re.search(rf"\b(?:theorem|def)\s+{dup_sym}\b", sbud):
            findings.append(f"FieldLean/Analysis/ThermodynamicBounds.lean: duplicate private `{dup_sym}` not unified with `ConstructiveCalculus.realLnPos_congr`")

    scan = stripped_by_rel.get("FieldLean/Synthesis/ContinuumEquivalence.lean", "")
    if "structure SetoidOrderedFieldHom" not in scan or "def ratToCauchyRealSetoidOrderedFieldHom" not in scan:
        findings.append("FieldLean/Synthesis/ContinuumEquivalence.lean: missing `SetoidOrderedFieldHom` or `ratToCauchyRealSetoidOrderedFieldHom`")

    return findings


def check_structure_field_law_smuggling(
    stripped_by_rel: Dict[str, str],
    decl_records: List[Tuple[str, str, str, int, str, str, str]],
) -> Tuple[List[str], int]:
    """Gate 8: Programmatically audit all structures/classes with embedded law fields."""
    findings: List[str] = []

    # Fast O(N) index of all constructive structure witnesses across the codebase:
    # 1) Any def/instance/theorem/abbrev whose return type mentions `S`
    # 2) Any explicit `S.mk` constructor call
    ret_type_idents: Set[str] = set()
    mk_idents: Set[str] = set()
    ident_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\b")
    mk_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\.mk\b")

    for _rel, kind, _name, _ln, _sig, ret, body in decl_records:
        if kind in ("def", "instance", "theorem", "abbrev"):
            ret_type_idents.update(ident_re.findall(ret))
        mk_idents.update(mk_re.findall(body))

    witnessed_names = ret_type_idents | mk_idents
    total_law_structs = 0

    for rel, kind, sname, ln, _sig, _ret, body in decl_records:
        if kind not in ("structure", "class"):
            continue
        if _ret.strip() == "Prop":
            continue
        fms = list(STRUCT_FIELD_START_RE.finditer(body))
        law_fields: List[str] = []
        short = sname.split(".")[-1]
        for idx, fm in enumerate(fms):
            fn = fm.group(1)
            end = fms[idx + 1].start() if idx + 1 < len(fms) else len(body)
            fty = body[fm.end() : end]
            if (
                any(op in fty for op in ("=", "≤", "<", "≠", "↔", "≈ᵣ", "≤ᵣ", "<ᵣ", "Prop", ".equiv", "Setoid.r"))
                and ":=" not in fty.split("\n")[0]
            ):
                law_fields.append(fn)

        # 8c: Every algebraic/categorical abstraction structure MUST carry >= 1 equational/equivalence law field
        if not law_fields:
            if ALGEBRAIC_STRUCT_RE.search(short) and "extends" not in _sig:
                findings.append(
                    f"{rel}:{ln}: algebraic/categorical structure `{short}` carries 0 equational law fields (lawless carrier record)"
                )
            continue

        total_law_structs += 1

        # 8a: Zero law-bundling structures permitted in FieldLean/Hardware/Specs/* (except RationalVal.den_pos)
        if rel.startswith("FieldLean/Hardware/Specs/") and short != "RationalVal":
            findings.append(f"{rel}:{ln}: spec structure `{short}` bundles embedded law field(s) {law_fields}")
            continue

        # 8b: Every law-carrying structure in Synthesis, Analysis, or Core Hardware Compilers/Codecs
        # (plus any *Law/*Axiom/*Postulate in Physics, Topology, or M186–M189 Hardware modules) MUST be witnessed
        core_hardware_compilers = {
            "FieldLean/Hardware/UnifiedHardwareCompiler.lean",
            "FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean",
            "FieldLean/Hardware/Sky130GdsiiCompiler.lean",
            "FieldLean/Hardware/Rv32iFiveStagePipeline.lean",
        }
        frontier_domain_file = (
            rel.startswith("FieldLean/Physics/")
            or rel.startswith("FieldLean/Topology/")
            or (
                rel.startswith("FieldLean/Hardware/")
                and not rel.startswith("FieldLean/Hardware/Specs/")
                and rel not in core_hardware_compilers
            )
        )
        must_be_witnessed = (
            rel.startswith("FieldLean/Synthesis/")
            or rel.startswith("FieldLean/Analysis/")
            or rel in core_hardware_compilers
            or (frontier_domain_file and bool(re.search(r"(?:Law|Axiom|Postulate)s?$", short)))
        )
        if must_be_witnessed and short not in witnessed_names:
            findings.append(f"{rel}:{ln}: law-carrying structure `{short}` ({law_fields[:4]}) has 0 constructive witnesses")

    return findings, total_law_structs


def check_unused_struct_fields(stripped_by_rel: Dict[str, str]) -> List[str]:
    findings: List[str] = []
    ident_counts: Counter[str] = Counter()
    ident_re = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*")
    for s in stripped_by_rel.values():
        ident_counts.update(ident_re.findall(s))
    struct_re = re.compile(
        r"structure\s+([A-Za-z_][A-Za-z0-9_']*)\b[^:=\n]*?\bwhere\b([\s\S]{0,2500}?)(?=\n(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|section|namespace|end\b)|$)"
    )
    field_re = re.compile(r"^\s*\(?\s*([A-Za-z_][A-Za-z0-9_']*)\s*:", re.MULTILINE)
    for rel, s in stripped_by_rel.items():
        for sm in struct_re.finditer(s):
            sname = sm.group(1)
            block = sm.group(2)
            for fm in field_re.finditer(block):
                fname = fm.group(1)
                if fname in ("toFun", "invFun", "hom", "inv", "obj", "map"):
                    continue
                if ident_counts[fname] <= 1:
                    ln = s.count("\n", 0, sm.start()) + 1
                    findings.append(f"{rel}:{ln}: structure `{sname}` has completely unused field `{fname}`")
    return findings


MAX_NEW_FILE_LINES = 2500

POWER_IDENT_RE = re.compile(r"\b(?:P_in|P_loss|P_out|P_diss|P_load|P_src)\b")
ENERGY_IDENT_RE = re.compile(r"\b(?:E1\s*-\s*E0|E_1\s*-\s*E_0|Q_rad|Q_tail|Q_heat|E_in|E_out)\b")
DT_FACTOR_RE = re.compile(r"(?:\*|/|·)\s*(?:dt|Δt|delta_t|deltaT)\b|\b(?:dt|Δt|delta_t|deltaT)\s*(?:\*|/)")
ENERGY_ALIAS_RE = re.compile(r"\b(?:pMain|edLHS|edRHS)\b")
VOLTAGE_OR_SHEAF_RE = re.compile(r"\b(?:g_out|v_out|sheafInner|innerProd|sheaf_inner)\b")
NON_ORDERED_THERMO_NAME_RE = re.compile(r"(?:second_law|dissipation_nonneg|passivity)", re.IGNORECASE)

SMUGGLED_THM_NAME_RE = re.compile(r"_(?:carnot|second_law|zvs|grand_hodge|manley_rowe)(?:_|$)", re.IGNORECASE)
SMUGGLED_HYP_BINDER_RE = re.compile(
    r"[\(\{]\s*(hS_gen|h_sgen_nn|hZvs|h_gc|h_gh|h_ch)\s*:",
    re.IGNORECASE,
)

PRIVATE_RING_CLONE_RE = re.compile(
    r"^[ \t]*private\s+(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*?(_(?:mul_zero|zero_mul|two_mul|sq_div|neg_mul)))\b",
    re.MULTILINE,
)

IR_GRAPH_STRUCT_RE = re.compile(
    r"\b(?:nodes|edges|ports|adj|connect|comp|par|wires|nets|vertices|src|dst|inPort|outPort|nodeCount|edgeCount|graphDepth|graphMaxFanout|compileHwGraphToNetlistIr)\b"
)


def check_dimensional_homogeneity_and_carriers(
    stripped_by_rel: Dict[str, str],
    decl_records: List[Tuple[str, str, str, int, str, str, str]],
) -> List[str]:
    """Gate 9: Dimensional homogeneity (no W+J without dt; no energy+voltage/sheaf) & no thermo laws over GF5."""
    findings: List[str] = []

    for rel, s in sorted(stripped_by_rel.items()):
        for ln, line in enumerate(s.splitlines(), start=1):
            if "+" not in line and "-" not in line:
                continue
            has_power = bool(POWER_IDENT_RE.search(line))
            has_energy = bool(ENERGY_IDENT_RE.search(line))
            if has_power and has_energy and not DT_FACTOR_RE.search(line):
                findings.append(
                    f"{rel}:{ln}: mixed-unit additive expression combines power [W] and energy/heat [J] without `* dt` / `/ dt`"
                )
            if ENERGY_ALIAS_RE.search(line) and VOLTAGE_OR_SHEAF_RE.search(line):
                if re.search(
                    r"(?:pMain|edLHS|edRHS)\s*[+-]\s*(?:g_out|v_out|sheafInner|innerProd|sheaf_inner)"
                    r"|(?:g_out|v_out|sheafInner|innerProd|sheaf_inner)\s*[+-]\s*(?:pMain|edLHS|edRHS)",
                    line,
                ):
                    findings.append(
                        f"{rel}:{ln}: mixed-unit additive expression combines energy (`pMain`/`edLHS`) directly with voltage/sheaf inner product"
                    )

    for rel, kind, name, ln, sig, ret, _body in decl_records:
        if kind not in ("theorem", "lemma"):
            continue
        if NON_ORDERED_THERMO_NAME_RE.search(name):
            if re.search(r"\bGF5\b", sig) or re.search(r"\bGF5\b", ret):
                findings.append(
                    f"{rel}:{ln}: `{name}` claims thermodynamic/passivity law over non-ordered finite field `GF5`"
                )

    return findings


LEGACY_SMUGGLE_PAIRED_DERIVED: Dict[str, str] = {
    "rsw_second_law_active_radiative_heat_pump_minimum_work": "rsw_derived_fourier_entropy_production_and_active_carnot_work",
    "mre_kapitza_berry_second_law_carnot_work_bound": "mre_kapitza_berry_joule_derived_carnot_work_bound",
    "spec_3kw2_llc_nonlinear_qoss_zvs_deadtime_sufficient": "spec_3kw2_llc_derived_imag_zvs_and_thermal_budget",
    "invented_hodgeG_grand_hodge_simplicial_three_subspace_pythagorean_master": "hodgeG_derived_simplicial_hodge_helmholtz_pythagorean",
}

B10_REL_PATH = "FieldLean/Synthesis/ThreeDicFoundryTopology.lean"
B10_MAX_PRIVATE_THEOREMS = 155
PRIVATE_THEOREM_RE = re.compile(r"^[ \t]*private\s+theorem\b", re.MULTILINE)


def check_hypothesis_smuggling_and_ir_topology(
    stripped_by_rel: Dict[str, str],
    decl_records: List[Tuple[str, str, str, int, str, str, str]],
) -> List[str]:
    """Gate 10: Reject target-inequality hypothesis smuggling & verify `lowerSpecToGraphHom` preserves graph structure."""
    findings: List[str] = []

    for rel, kind, name, ln, sig, ret, _body in decl_records:
        if kind not in ("theorem", "lemma"):
            continue
        if is_refutation_return_type(ret):
            continue
        if SMUGGLED_THM_NAME_RE.search(name):
            paired = LEGACY_SMUGGLE_PAIRED_DERIVED.get(name)
            if paired is not None:
                file_src = stripped_by_rel.get(rel, "")
                if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(paired)}\b", file_src):
                    continue
            for bm in SMUGGLED_HYP_BINDER_RE.finditer(sig):
                findings.append(
                    f"{rel}:{ln}: `{name}` smuggles target inequality/orthogonality `{bm.group(1)}` directly as a hypothesis binder"
                )

    s188_ir = stripped_by_rel.get("FieldLean/Hardware/Specs/TracedRtlIrBase.lean", "")
    if s188_ir:
        m = re.search(
            r"def\s+lowerSpecToGraphHom\b([\s\S]*?)(?=\n(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|section|namespace|end\b)|$)",
            s188_ir,
        )
        if m:
            fn_body = m.group(1)
            if "countPrimCells" in fn_body and not IR_GRAPH_STRUCT_RE.search(fn_body):
                ln = s188_ir.count("\n", 0, m.start()) + 1
                findings.append(
                    f"FieldLean/Hardware/Specs/TracedRtlIrBase.lean:{ln}: `lowerSpecToGraphHom` collapses spec to scalar `countPrimCells` without referencing graph structure"
                )

    return findings


def _detect_added_lean_files(root: Path, base_ref: Optional[str] = None) -> Set[str]:
    """Return repo-relative paths of newly added `.lean` files via git (committed diff + staged + untracked)."""
    found: Set[str] = set()
    # Always include untracked & staged newly added FieldLean/*.lean files so Gate 11 catches oversized
    # new modules BEFORE commit (not only post-commit in CI!).
    try:
        untracked = subprocess.check_output(
            ["git", "ls-files", "--others", "--exclude-standard", "--", "FieldLean"],
            cwd=root,
            text=True,
            stderr=subprocess.DEVNULL,
        )
        for ln in untracked.splitlines():
            s = ln.strip()
            if s.startswith("FieldLean/") and s.endswith(".lean"):
                found.add(s)
    except (OSError, subprocess.SubprocessError):
        pass
    try:
        staged = subprocess.check_output(
            ["git", "diff", "--cached", "-M", "--name-only", "--diff-filter=A"],
            cwd=root,
            text=True,
            stderr=subprocess.DEVNULL,
        )
        for ln in staged.splitlines():
            s = ln.strip()
            if s.startswith("FieldLean/") and s.endswith(".lean"):
                found.add(s)
    except (OSError, subprocess.SubprocessError):
        pass

    candidates: List[str] = []
    if base_ref:
        candidates.append(base_ref)
    for env_key in ("BASE_SHA", "GITHUB_BASE_REF"):
        val = os.environ.get(env_key, "").strip()
        if val and val != "0000000000000000000000000000000000000000":
            candidates.append(val)
    candidates.extend(["origin/main", "HEAD~1"])

    for ref in candidates:
        try:
            chk = subprocess.run(
                ["git", "cat-file", "-e", f"{ref}^{{commit}}"],
                cwd=root,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                check=False,
            )
            if chk.returncode != 0:
                continue
            out = subprocess.check_output(
                ["git", "diff", "-M", "--name-only", "--diff-filter=A", f"{ref}", "HEAD"],
                cwd=root,
                text=True,
                stderr=subprocess.DEVNULL,
            )
            for ln in out.splitlines():
                s = ln.strip()
                if s.startswith("FieldLean/") and s.endswith(".lean"):
                    found.add(s)
            break
        except (OSError, subprocess.SubprocessError):
            continue
    return found


# Strict non-regression ratchet for pre-existing legacy monoliths (0 new clones permitted;
# Emergent/, Bridges/B01..B09,B11, and all newly added files enforce strict 0).
LEGACY_PRIVATE_RING_CLONE_CEILINGS: Dict[Tuple[str, str], int] = {
    ("FieldLean/Synthesis/ThreeDicFoundryTopology.lean", "_mul_zero"): 2,
    ("FieldLean/Synthesis/ThreeDicFoundryTopology.lean", "_neg_mul"): 2,
    ("FieldLean/Synthesis/ThreeDicFoundryTopology.lean", "_zero_mul"): 2,
    ("FieldLean/Algebra/SymmetricMonoidalCategory.lean", "_mul_zero"): 6,
    ("FieldLean/Algebra/SymmetricMonoidalCategory.lean", "_neg_mul"): 7,
    ("FieldLean/Algebra/SymmetricMonoidalCategory.lean", "_sq_div"): 3,
    ("FieldLean/Algebra/SymmetricMonoidalCategory.lean", "_two_mul"): 5,
    ("FieldLean/Algebra/SymmetricMonoidalCategory.lean", "_zero_mul"): 5,
    ("FieldLean/Algebra/OrderedAndFiniteFields.lean", "_mul_zero"): 5,
    ("FieldLean/Algebra/OrderedAndFiniteFields.lean", "_neg_mul"): 4,
    ("FieldLean/Algebra/OrderedAndFiniteFields.lean", "_sq_div"): 2,
    ("FieldLean/Algebra/OrderedAndFiniteFields.lean", "_two_mul"): 9,
    ("FieldLean/Algebra/OrderedAndFiniteFields.lean", "_zero_mul"): 5,
    ("FieldLean/WeilJets/MultiSystemBaseChange.lean", "_mul_zero"): 2,
    ("FieldLean/WeilJets/MultiSystemBaseChange.lean", "_neg_mul"): 2,
    ("FieldLean/WeilJets/MultiSystemBaseChange.lean", "_zero_mul"): 2,
    ("FieldLean/Physics/RadiativeSkyWindowCooling.lean", "_sq_div"): 2,
    ("FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean", "_two_mul"): 2,
    ("FieldLean/Physics/CasimirLevitationAndEpSensors.lean", "_mul_zero"): 3,
    ("FieldLean/Physics/CasimirLevitationAndEpSensors.lean", "_neg_mul"): 8,
    ("FieldLean/Physics/CasimirLevitationAndEpSensors.lean", "_sq_div"): 3,
    ("FieldLean/Physics/CasimirLevitationAndEpSensors.lean", "_two_mul"): 5,
    ("FieldLean/Physics/CasimirHochschildCocycles.lean", "_neg_mul"): 7,
    ("FieldLean/Physics/CasimirHochschildCocycles.lean", "_sq_div"): 2,
    ("FieldLean/Physics/CasimirHochschildCocycles.lean", "_two_mul"): 10,
    ("FieldLean/Hardware/CotsCatalogMonoidal.lean", "_neg_mul"): 6,
    ("FieldLean/Hardware/CotsCatalogMonoidal.lean", "_two_mul"): 6,
    ("FieldLean/Hardware/PcbTileGuardBandDrc.lean", "_neg_mul"): 4,
    ("FieldLean/Hardware/PcbTileGuardBandDrc.lean", "_two_mul"): 6,
    ("FieldLean/Hardware/TracedMonoidalRtlRouter.lean", "_neg_mul"): 4,
    ("FieldLean/Hardware/TracedMonoidalRtlRouter.lean", "_two_mul"): 5,
    ("FieldLean/Hardware/SynchronousStreamCoalgebra.lean", "_mul_zero"): 2,
    ("FieldLean/Hardware/SynchronousStreamCoalgebra.lean", "_two_mul"): 7,
    ("FieldLean/Physics/PhotovoltaicMultisystem.lean", "_mul_zero"): 12,
    ("FieldLean/Physics/PhotovoltaicMultisystem.lean", "_neg_mul"): 10,
    ("FieldLean/Physics/PhotovoltaicMultisystem.lean", "_sq_div"): 2,
    ("FieldLean/Physics/PhotovoltaicMultisystem.lean", "_two_mul"): 3,
    ("FieldLean/Physics/PhotovoltaicMultisystem.lean", "_zero_mul"): 10,
    ("FieldLean/Topology/HigherDimLinksSheavesFractons.lean", "_mul_zero"): 34,
    ("FieldLean/Topology/HigherDimLinksSheavesFractons.lean", "_neg_mul"): 22,
    ("FieldLean/Topology/HigherDimLinksSheavesFractons.lean", "_zero_mul"): 24,
    ("FieldLean/Topology/PolytopesOctonionsHaahCode.lean", "_mul_zero"): 40,
    ("FieldLean/Topology/PolytopesOctonionsHaahCode.lean", "_neg_mul"): 29,
    ("FieldLean/Topology/PolytopesOctonionsHaahCode.lean", "_zero_mul"): 29,
    ("FieldLean/Circuits/ElectrodynamicConservation.lean", "_two_mul"): 2,
    ("FieldLean/Circuits/ThreePhaseAndPowerStages.lean", "_sq_div"): 4,
    ("FieldLean/Circuits/ThreePhaseAndPowerStages.lean", "_two_mul"): 8,
    ("FieldLean/Circuits/PassivityFosterReciprocity.lean", "_sq_div"): 3,
    ("FieldLean/Circuits/PassivityFosterReciprocity.lean", "_two_mul"): 8,
    ("FieldLean/Circuits/TopolectricAndWaveguides.lean", "_sq_div"): 8,
    ("FieldLean/Circuits/TopolectricAndWaveguides.lean", "_two_mul"): 12,
    ("FieldLean/Circuits/TopolectricAndWaveguides.lean", "_zero_mul"): 2,
    ("FieldLean/Circuits/SwitchedCapAndMetamaterials.lean", "_neg_mul"): 2,
    ("FieldLean/Circuits/SwitchedCapAndMetamaterials.lean", "_sq_div"): 7,
    ("FieldLean/Circuits/SwitchedCapAndMetamaterials.lean", "_two_mul"): 13,
    ("FieldLean/Circuits/SwitchedCapAndMetamaterials.lean", "_zero_mul"): 2,
    ("FieldLean/Circuits/EnergyHarvestingCycles.lean", "_sq_div"): 4,
    ("FieldLean/Circuits/EnergyHarvestingCycles.lean", "_two_mul"): 8,
    ("FieldLean/Circuits/IndustrialMagneticsAndBic.lean", "_two_mul"): 2,
    ("FieldLean/Circuits/SuperconductingSymplecticBraiding.lean", "_sq_div"): 4,
    ("FieldLean/Circuits/SuperconductingSymplecticBraiding.lean", "_two_mul"): 4,
    ("FieldLean/Circuits/RingBalancingAndConverters.lean", "_sq_div"): 6,
    ("FieldLean/Circuits/RingBalancingAndConverters.lean", "_two_mul"): 4,
    ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean", "_sq_div"): 7,
    ("FieldLean/Circuits/ChargeFluxBraidNetworks.lean", "_zero_mul"): 2,
    ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean", "_sq_div"): 3,
    ("FieldLean/Circuits/ChiralFluctuationAndParametric.lean", "_two_mul"): 6,
    ("FieldLean/Circuits/NonconservativeOpenSystems.lean", "_sq_div"): 3,
    ("FieldLean/Circuits/NonconservativeOpenSystems.lean", "_two_mul"): 4,
    ("FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean", "_mul_zero"): 7,
    ("FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean", "_neg_mul"): 4,
    ("FieldLean/Hardware/Specs/ThreeDicThueMorseCloakedSoc.lean", "_zero_mul"): 7,
}


def check_private_ring_clones_and_file_size(
    raw_by_rel: Dict[str, str],
    stripped_by_rel: Dict[str, str],
    added_files: Optional[Set[str]] = None,
    max_new_file_lines: int = MAX_NEW_FILE_LINES,
) -> List[str]:
    """Gate 11: Reject duplicate private ring-axiom boilerplate (0 in Emergent/, Bridges/B01..B09,B11 & new files; strict ratchet on legacy files), enforce B10 cap <= 155, and cap new `.lean` file lines."""
    findings: List[str] = []

    for rel, s in sorted(stripped_by_rel.items()):
        if rel == B10_REL_PATH:
            priv_thm_count = len(PRIVATE_THEOREM_RE.findall(s))
            if priv_thm_count > B10_MAX_PRIVATE_THEOREMS:
                findings.append(
                    f"{rel}: {priv_thm_count} `private theorem` declarations exceed ceiling {B10_MAX_PRIVATE_THEOREMS}"
                )
        hits = list(PRIVATE_RING_CLONE_RE.finditer(s))
        if not hits:
            continue
        strict_zero_dir = (
            (rel.startswith("FieldLean/WeilJets/") and rel != "FieldLean/WeilJets/MultiSystemBaseChange.lean")
            or (rel.startswith("FieldLean/Synthesis/") and rel != B10_REL_PATH)
            or (added_files is not None and rel in added_files)
        )
        if strict_zero_dir:
            for m in hits:
                ln = s.count("\n", 0, m.start()) + 1
                findings.append(
                    f"{rel}:{ln}: forbidden private ring-axiom clone `{m.group(1)}` (0 allowed in Emergent/, Bridges/B01..B09,B11, and newly added files)"
                )
        else:
            by_suffix: Counter[str] = Counter(m.group(2) for m in hits)
            for sfx, cnt in sorted(by_suffix.items()):
                ceiling = LEGACY_PRIVATE_RING_CLONE_CEILINGS.get((rel, sfx), 1)
                if cnt > ceiling:
                    findings.append(
                        f"{rel}: {cnt} duplicate private ring-axiom boilerplate theorems matching `*{sfx}` (exceeds ceiling {ceiling})"
                    )

    if added_files:
        for rel in sorted(added_files):
            raw = raw_by_rel.get(rel)
            if raw is None:
                continue
            line_count = len(raw.splitlines())
            if line_count > max_new_file_lines:
                findings.append(
                    f"{rel}: newly added `.lean` file has {line_count} lines (exceeds MAX_NEW_FILE_LINES={max_new_file_lines})"
                )

    return findings


UNIVERSAL_CORE_REQUIRED_FILES: Tuple[str, ...] = (
    "FieldLean/Core/Meta/SetoidSIP.lean",
    "FieldLean/Core/Meta/CategoriesAndDuality.lean",
    "FieldLean/Core/Meta/TransferCalculus.lean",
    "FieldLean/Core/Theories/Lattice.lean",
    "FieldLean/Core/Functors/GrothendieckAndLocalization.lean",
    "FieldLean/Core/Functors/QuotientAndFiniteFields.lean",
    "FieldLean/Core/Functors/CayleyDicksonAndJets.lean",
    "FieldLean/Core/Functors/TropicalAndPadic.lean",
    "FieldLean/Core/Normalizers.lean",
    "FieldLean/Core/DiracSheafTheory.lean",
    "FieldLean/Synthesis/UniversalCoreBridge.lean",
)

FORBIDDEN_DUPLICATE_CARRIER_STRUCT_RE = re.compile(
    r"(?:^|_)(?:Jet2|Jet3|Quat|Quat8|Oct|ComplexPhasor|DualNum|s10_Dual|Scatter2Port|RgScatter2Port|Scattering2Port|ZPair|galGap_SInt)$"
)
FORBIDDEN_CARRIER_EXT_THM_RE = re.compile(
    r"(?:^|_|\.)(?:jet2|Jet2|TrigJet2|quat|Quat|oct|Oct|scatter2Port|Scatter2Port|rgScatter|RgScatter)_?[eE]xt$"
)
SPECIAL_ANGLE_OR_PHI_CONST_RE = re.compile(
    r"^(?:[A-Za-z][A-Za-z0-9_]*?_)?((?:cos|sin|tan)\d+|goldenPhi)$"
)
NUMERIC_LOOKUP_BRANCH_RE = re.compile(
    r"\|\s*\d+\s*=>\s*(?:\(\s*)?-?\d+(?:\s*/\s*\d+)?\b"
)
ORPHANED_DOCSTRING_RE = re.compile(
    r"/--(?![-=])(?:(?!-/)[\s\S])*?-/\s*(?:/--(?![-=])|--\s*END\b|\bend\b|\bsection\b|\bnamespace\b|/-!|\Z)"
)


def check_universal_core_carrier_unification(
    stripped_by_rel: Dict[str, str],
    decl_records: List[Tuple[str, str, str, int, str, str, str]],
    raw_by_rel: Optional[Dict[str, str]] = None,
) -> List[str]:
    """Gate 12: Enforce Universal Zero-Axiom Mathematical Core (`FieldLean/Core/` + `UniversalCoreBridge.lean`)
    presence, `0 simp` compliance across the Universal Core, `0` ad-hoc `*Jet2`/`*Jet3`/`*Quat*`/`*Oct`/`*ComplexPhasor`/
    `*DualNum`/`*Scatter2Port`/`*ZPair` `structure`/`inductive` carrier clones outside `FieldLean/Core/`,
    constructive power-series special-angle trigonometry + continuum `CauchyReal` physical law witnesses,
    full Universal Core connectivity across all `Synthesis/*.lean` & `Hardware/Specs/*IrBase.lean` bridges,
    and root/audit wiring in `All.lean` & `AxiomAudit.lean`."""
    findings: List[str] = []

    for req_rel in UNIVERSAL_CORE_REQUIRED_FILES:
        s = stripped_by_rel.get(req_rel)
        if not s:
            findings.append(f"{req_rel}: missing required Universal Core module")
            continue
        for m in EXEC_SIMP_RE.finditer(s):
            ln = s.count("\n", 0, m.start()) + 1
            findings.append(f"{req_rel}:{ln}: executable `simp` tactic forbidden in Universal Core")

    for rel, kind, name, ln, _sig, _ret, _body in decl_records:
        if rel.startswith("FieldLean/Core/"):
            continue
        if kind in ("structure", "inductive"):
            short = name.split(".")[-1]
            if FORBIDDEN_DUPLICATE_CARRIER_STRUCT_RE.search(short):
                findings.append(
                    f"{rel}:{ln}: ad-hoc `{kind} {name}` duplicates canonical `FieldLean.Core` carrier (use `abbrev` onto `FieldLean.Core`)"
                )
        elif kind in ("theorem", "lemma"):
            if FORBIDDEN_CARRIER_EXT_THM_RE.search(name):
                findings.append(
                    f"{rel}:{ln}: ad-hoc carrier extensionality `{kind} {name}` duplicates `FieldLean.Core` `.ext` theorem"
                )
        elif kind == "def" and not rel.startswith("FieldLean/Hardware/") and not rel.startswith("FieldLean/Audit/"):
            lookup_branches = NUMERIC_LOOKUP_BRANCH_RE.findall(_body)
            if len(lookup_branches) >= 6:
                findings.append(
                    f"{rel}:{ln}: `{kind} {name}` has {len(lookup_branches)} hardcoded numeric literal lookup branches outside `FieldLean/Hardware/`"
                )

    for rel, s in sorted(stripped_by_rel.items()):
        if rel.startswith("FieldLean/Synthesis/") or (
            rel.startswith("FieldLean/Hardware/Specs/") and rel.endswith("IrBase.lean")
        ):
            if "import FieldLean.Core." not in s and "import FieldLean.Synthesis.UniversalCoreBridge" not in s:
                findings.append(f"{rel}: disconnected from Universal Core (`FieldLean.Core` / `UniversalCoreBridge`)")

    ce_s = stripped_by_rel.get("FieldLean/Synthesis/ContinuumEquivalence.lean", "")
    ub_s = stripped_by_rel.get("FieldLean/Synthesis/UniversalCoreBridge.lean", "")
    tp_s = stripped_by_rel.get("FieldLean/Analysis/TrigonometryPi.lean", "")
    if "FieldLean/Synthesis/ContinuumEquivalence.lean" in stripped_by_rel:
        bridge_corpus = "\n".join((ce_s, tp_s, ub_s))
        bridge_thm_chunks = re.findall(
            r"\b(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_.']*[\s\S]*?:=",
            bridge_corpus,
        )
        for rel, kind, name, ln, sig, ret, _body in decl_records:
            if kind in ("def", "abbrev"):
                short = name.split(".")[-1]
                if SPECIAL_ANGLE_OR_PHI_CONST_RE.match(short):
                    after_name = sig.split(name, 1)[-1]
                    if "(" not in after_name and ret.strip() not in ("Nat", "String", "Bool", "Char"):
                        bridged = any(
                            re.search(rf"\b{re.escape(short)}\b", chk)
                            and ("≈ᵣ" in chk or "realEquiv" in chk)
                            and ("realCos" in chk or "realSin" in chk or "realSqrt" in chk)
                            for chk in bridge_thm_chunks
                        )
                        if not bridged:
                            findings.append(
                                f"{rel}:{ln}: 0-ary special-angle/radical constant `{name}` lacks a `≈ᵣ` continuum `realCos`/`realSin`/`realSqrt` bridge theorem"
                            )

    if raw_by_rel:
        for rel, raw in sorted(raw_by_rel.items()):
            for m in ORPHANED_DOCSTRING_RE.finditer(raw):
                ln = raw.count("\n", 0, m.start()) + 1
                findings.append(f"{rel}:{ln}: orphaned `/-- ... -/` declaration doc-comment without target declaration")
    for req_rel, src_text, req_syms in (
        (
            "FieldLean/Analysis/TrigonometryPi.lean",
            tp_s,
            ("realCos_halfPi_zero", "realSin_halfPi_one"),
        ),
        (
            "FieldLean/Synthesis/ContinuumEquivalence.lean",
            ce_s,
            (
                "realCos_pi_div_four",
                "realSin_pi_div_six",
                "realCos_pi_div_five",
                "quadExtRat2_cos45_eq_realCos_pi_div_four",
                "quadExtRat3_cos30_eq_realCos_pi_div_six",
                "quadExtRat5_cos72_eq_realCos_two_pi_div_five",
                "quadExtRat5_half_goldenPhi_eq_realCos_pi_div_five",
                "uRealBrillouinTanhLaw_witness",
                "uRealCosSinAdditionLaw_witness",
            ),
        ),
        (
            "FieldLean/Synthesis/UniversalCoreBridge.lean",
            ub_s,
            (
                "uQuadExtRatToCauchyRealOrderedFieldHom",
                "uRealConvexBoltzmannExpLaw_witness",
                "uRealIntercalationGibbsLaw_witness",
                "uRealBertottiExcessLaw_witness",
            ),
        ),
    ):
        if req_rel not in stripped_by_rel:
            continue
        for sym in req_syms:
            if sym not in src_text:
                findings.append(f"{req_rel}: missing required zero-axiom constructive bridge/witness `{sym}`")

    all_s = stripped_by_rel.get("FieldLean/All.lean", "")
    if all_s:
        for req_tok in (
            "import FieldLean.Core.DiracSheafTheory",
            "import FieldLean.Synthesis.UniversalCoreBridge",
            "field_lean_universal_zero_axiom_math_core_synthesis",
            "b11_universal_core_kirchhoff_weiljet_and_foundry",
            "b11_universal_core_special_angle_trig_and_mna_ode",
            "b11_universal_core_continuum_physical_laws",
            "uQuadExtRatToCauchyRealOrderedFieldHom",
        ):
            if req_tok not in all_s:
                findings.append(f"FieldLean/All.lean: missing Universal Core root wiring `{req_tok}`")

    audit_s = stripped_by_rel.get("FieldLean/Audit/AxiomAudit.lean", "")
    if audit_s:
        for req_ax in (
            "FieldLean.Core.transport_forall_iff",
            "FieldLean.Core.uCommRingNorm_decide",
            "FieldLean.Core.uDirac_base_change_preserves_kcl_and_power",
            "AxiomaticCircuits.uDyadicRealIsoCauchyReal",
            "AxiomaticCircuits.uMaslovAdd_dequantization_sandwich",
            "AxiomaticCircuits.realCos_pi_div_four",
            "AxiomaticCircuits.realSin_pi_div_six",
            "AxiomaticCircuits.realCos_pi_div_five",
            "AxiomaticCircuits.uQuadExtRatToCauchyRealOrderedFieldHom",
            "AxiomaticCircuits.uRealConvexBoltzmannExpLaw_witness",
            "AxiomaticCircuits.uRealBrillouinTanhLaw_witness",
            "AxiomaticCircuits.uRealCosSinAdditionLaw_witness",
            "AxiomaticCircuits.uRealIntercalationGibbsLaw_witness",
            "AxiomaticCircuits.uRealBertottiExcessLaw_witness",
            "AxiomaticCircuits.b11_universal_core_kirchhoff_weiljet_and_foundry",
            "AxiomaticCircuits.b11_universal_core_special_angle_trig_and_mna_ode",
            "AxiomaticCircuits.b11_universal_core_continuum_physical_laws",
        ):
            if req_ax not in audit_s:
                findings.append(f"FieldLean/Audit/AxiomAudit.lean: missing `#print axioms {req_ax}`")

    return findings


def module_to_rel_path(mod: str) -> str:
    return mod.replace(".", "/") + ".lean"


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
    ap.add_argument("--base-ref", default=None, help="Git ref used by Gate 11 to detect newly added .lean files")
    args = ap.parse_args()

    root = Path(args.repo_root).resolve()
    lean_dir = root / "FieldLean"
    lean_files = sorted(lean_dir.rglob("*.lean"))
    if not lean_files:
        print(f"[FAIL] No .lean files found under {lean_dir}")
        return 1

    gate1_errors: List[str] = []
    gate2_importers: Dict[str, Set[str]] = {m: set() for m in CONTINUUM_MODULES}
    gate2_dead_imports: List[str] = []
    gate2_binders: List[str] = []
    refutation_law_binders: List[str] = []
    gate3_unused_fields: List[str] = []
    gate3_taut: List[str] = []
    gate3_degen_trig: List[str] = []
    gate3_misnamed_iff: List[str] = []
    gate3_and_intro: List[str] = []
    gate3_vacuous: List[str] = []
    gate3_doc_fraud: List[str] = []
    gate4_witnesses: Dict[str, List[str]] = {k: [] for k in TARGET_LAW_STRUCTURES}
    decl_records: List[Tuple[str, str, str, int, str, str, str]] = []

    import_re = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)

    raw_by_rel: Dict[str, str] = {}
    stripped_by_rel: Dict[str, str] = {}
    for p in lean_files:
        rel = p.relative_to(root).as_posix()
        raw = p.read_text(encoding="utf-8", errors="replace")
        raw_by_rel[rel] = raw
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
            escaped = sorted((re.escape(s) for s in syms if len(s) >= 3), key=len, reverse=True)
            continuum_symbol_res[mod] = re.compile(r"\b(?:" + "|".join(escaped) + r")\b") if escaped else None
        else:
            continuum_symbol_res[mod] = None

    for p in lean_files:
        rel = p.relative_to(root).as_posix()
        raw = raw_by_rel[rel]
        stripped = stripped_by_rel[rel]
        body_no_imports = import_re.sub("", stripped)

        for label, pat in PROHIBITED_PATTERNS.items():
            if label == "partial def" and rel in ALLOW_PARTIAL:
                continue
            if label == "stray #print axioms in library" and rel in ALLOW_PRINT_AXIOMS:
                continue
            for m in re.finditer(pat, stripped, re.MULTILINE):
                ln = stripped.count("\n", 0, m.start()) + 1
                gate1_errors.append(f"{rel}:{ln}: {label}")

        if ZERO_SIMP_CLAIM_RE.search(raw):
            for m in EXEC_SIMP_RE.finditer(stripped):
                ln = stripped.count("\n", 0, m.start()) + 1
                gate1_errors.append(f"{rel}:{ln}: executable `simp` tactic violates file `0 simp` banner claim")

        for m in SCRATCH_NOTE_RE.finditer(raw):
            ln = raw.count("\n", 0, m.start()) + 1
            gate1_errors.append(f"{rel}:{ln}: unresolved scratch note `{m.group(0).strip()}`")

        if rel not in (ALLOW_PRINT_AXIOMS | ALLOW_PARTIAL) and not PRINT_AXIOMS_RE.search(stripped):
            for m in PRINT_AXIOMS_RE.finditer(raw):
                ln = raw.count("\n", 0, m.start()) + 1
                gate1_errors.append(f"{rel}:{ln}: orphaned `#print axioms` header/comment claim with 0 executable `#print axioms`")

        if rel != "FieldLean/All.lean":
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

        for m in AND_INTRO_AT_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_and_intro.append(f"{rel}:{ln}: And.intro (@/fun)")

        for m in DEGEN_TRIG_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_degen_trig.append(f"{rel}:{ln}")

        for m in FAKE_KCL_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_vacuous.append(f"{rel}:{ln}: fake-KCL binder")
        if rel in ("FieldLean/Audit/AxiomAudit.lean", "FieldLean/All.lean"):
            for m in FIN_ELIM0_RE.finditer(stripped):
                ln = stripped.count("\n", 0, m.start()) + 1
                gate3_vacuous.append(f"{rel}:{ln}: Fin.elim0 in {rel}")

        decl_matches = list(DECL_START_RE.finditer(stripped))
        for idx_m, m in enumerate(decl_matches):
            kind = m.group(1)
            name = m.group(2)
            ln = stripped.count("\n", 0, m.start()) + 1
            next_start = decl_matches[idx_m + 1].start() if idx_m + 1 < len(decl_matches) else len(stripped)
            sig, ret, _body = extract_decl_signature_and_body(stripped, m.start(), next_start)
            decl_records.append((rel, kind, name, ln, sig, ret, _body))
            doc = extract_preceding_docstring(raw, m.start())

            if kind in ("theorem", "lemma", "def", "instance", "abbrev"):
                for bm in SUSPICIOUS_BINDER_RE.finditer(sig):
                    entry = f"{rel}:{ln}: {name} ({bm.group(1)})"
                    if is_refutation_return_type(ret):
                        refutation_law_binders.append(entry)
                    else:
                        gate2_binders.append(entry)

            if "_over" + "unity_" in name.lower():
                gate1_errors.append(f"{rel}:{ln}: {name}: prohibited over-unity identifier naming")

            if kind in ("theorem", "lemma"):
                if has_syntactic_tautology_conjunct(ret):
                    gate3_taut.append(f"{rel}:{ln}: {name}")
                is_hub_bridge_or_emergent = (
                    rel == "FieldLean/All.lean"
                    or rel.startswith("FieldLean/Synthesis/")
                    or rel.startswith("FieldLean/WeilJets/")
                )
                if is_hub_bridge_or_emergent and has_closed_arithmetic_conjunct(sig, ret):
                    gate3_taut.append(f"{rel}:{ln}: {name} (closed numeric literal padding conjunct)")
                b_clean = _body.strip()
                if b_clean.startswith("by"):
                    b_clean = b_clean[2:].strip()
                if b_clean.startswith("exact"):
                    b_clean = b_clean[5:].strip()
                is_hub_or_bridge = (
                    rel == "FieldLean/All.lean"
                    or rel.startswith("FieldLean/Synthesis/")
                    or rel.endswith("All.lean")
                )
                if is_hub_or_bridge and RFL_TUPLE_LEDGER_RE.fullmatch(b_clean):
                    gate3_and_intro.append(f"{rel}:{ln}: {name} (pure 5+ rfl tuple ledger)")
                if is_hub_or_bridge and (
                    name.endswith("_cross_bridge")
                    or name.endswith("_zero_axiom")
                    or name.endswith("_root")
                    or name.endswith("_capstone")
                    or name.endswith("_synthesis")
                    or rel == "FieldLean/Synthesis/CategoricalStockSynthesis.lean"
                ):
                    elems = split_angle_tuple_elems(b_clean)
                    if len(elems) >= 4:
                        rfl_cnt = sum(
                            1 for e in elems if e == "rfl" or (e.startswith("fun ") and e.endswith("=> rfl"))
                        )
                        if rfl_cnt >= 2 or rfl_cnt * 5 >= len(elems) * 3:
                            gate3_and_intro.append(
                                f"{rel}:{ln}: {name} (mixed rfl-evasion tuple: {rfl_cnt}/{len(elems)} rfl leaves)"
                            )
                if rel == "FieldLean/All.lean" and name in (
                    "field_lean_all_191_modules_topology_2d_3d_4d_nd_zero_axiom",
                    "field_lean_all_192_modules_3dic_topological_foundry_soc_zero_axiom",
                ):
                    if "field_lean_rat_zero_lt_one_third" in _body:
                        gate3_and_intro.append(
                            f"{rel}:{ln}: {name} (gratuitous `0 < 1/3` rational padding instead of domain synthesis)"
                        )
                if is_hub_or_bridge:
                    deep_hits = re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*(?:\.(?:1|2)){6,}\b", _body)
                    if len(deep_hits) >= 2:
                        gate3_and_intro.append(f"{rel}:{ln}: {name} (deep projection ledger: {deep_hits[:2]})")
                if name.endswith("_iff") or "_iff_" in name:
                    if "↔" not in ret and "<->" not in ret and not re.search(r"\bIff\b", ret):
                        gate3_misnamed_iff.append(f"{rel}:{ln}: {name}")
                gate3_doc_fraud.extend(check_docstring_fraud(rel, ln, name, doc, sig, ret))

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

    gate3_unused_fields = check_unused_struct_fields(stripped_by_rel)
    gate5_hw_math = check_hardware_and_math_fidelity(root, raw_by_rel, stripped_by_rel)
    gate6_clones = check_clone_suites(stripped_by_rel)
    gate7_continuum = check_continuum_setoid_congruences(stripped_by_rel)
    gate8_struct_laws, law_struct_count = check_structure_field_law_smuggling(stripped_by_rel, decl_records)
    gate9_dim_carrier = check_dimensional_homogeneity_and_carriers(stripped_by_rel, decl_records)
    gate10_smuggle_ir = check_hypothesis_smuggling_and_ir_topology(stripped_by_rel, decl_records)
    added_lean_files = _detect_added_lean_files(root, args.base_ref)
    gate11_ring_size = check_private_ring_clones_and_file_size(raw_by_rel, stripped_by_rel, added_lean_files)
    gate12_univ_core = check_universal_core_carrier_unification(stripped_by_rel, decl_records, raw_by_rel)

    print(f"=== FieldLean Hardened 12-Gate Verification ({len(lean_files)} .lean files) ===")
    print(f"[Gate 1] Prohibited tokens / stray #print axioms: {len(gate1_errors)}")
    for e in gate1_errors[:15]:
        print(f"  - {e}")

    isolated = [m for m, imps in gate2_importers.items() if len(imps) == 0]
    print(f"[Gate 2a] Isolated continuum islands (outside All.lean): {len(isolated)} {isolated}")
    print(f"[Gate 2a] Dead continuum imports (0 symbol usages): {len(gate2_dead_imports)}")
    for d in gate2_dead_imports[:10]:
        print(f"  - {d}")
    print(f"[Gate 2b] Suspicious law binders (non-refutation): {len(gate2_binders)}")
    for b in gate2_binders[:15]:
        print(f"  - {b}")
    print(f"[Gate 2b] Valid refutation binders (-> False): {len(refutation_law_binders)}")

    print(f"[Gate 3a] Unused structure fields: {len(gate3_unused_fields)}")
    for u in gate3_unused_fields[:15]:
        print(f"  - {u}")
    print(f"[Gate 3b] Syntactic LHS=RHS / LHS↔RHS / True tautology conjuncts: {len(gate3_taut)}")
    for t in gate3_taut[:15]:
        print(f"  - {t}")
    print(f"[Gate 3c] Degenerate (0,1) trig witnesses: {len(gate3_degen_trig)}")
    print(f"[Gate 3d] Misnamed _iff theorems without ↔: {len(gate3_misnamed_iff)}")
    print(f"[Gate 3e] Pointer ledgers (And.intro / mixed rfl-evasion / rational padding / 6+-deep .2): {len(gate3_and_intro)}")
    for a in gate3_and_intro[:15]:
        print(f"  - {a}")
    print(f"[Gate 3f] Vacuous fake-KCL / Fin.elim0 / Docstring fraud: {len(gate3_vacuous) + len(gate3_doc_fraud)}")
    for v in (gate3_vacuous + gate3_doc_fraud)[:15]:
        print(f"  - {v}")

    print("[Gate 4] Balanced-parser non-degenerate law witnesses:")
    missing_witnesses: List[str] = []
    for k in TARGET_LAW_STRUCTURES:
        cnt = len(gate4_witnesses[k])
        print(f"  - {k}: {cnt}")
        if cnt == 0:
            missing_witnesses.append(k)

    print(f"[Gate 5] Hardware, ISA, Pipeline, EDA, Spec & Math Fidelity errors: {len(gate5_hw_math)}")
    for h in gate5_hw_math[:25]:
        print(f"  - {h}")

    print(f"[Gate 6] Pairwise Suite-Clone Overlap & Duplicate Carrier Tables: {len(gate6_clones)}")
    for c in gate6_clones[:15]:
        print(f"  - {c}")

    print(f"[Gate 7] Continuum CauchyReal Setoid Congruences, Hom & Non-Linear FTC errors: {len(gate7_continuum)}")
    for g7 in gate7_continuum[:15]:
        print(f"  - {g7}")

    print(
        f"[Gate 8] Structure-Field Law-Smuggling, Unwitnessed Law-Structures & Lawless Algebraic Structures: "
        f"{len(gate8_struct_laws)} (audited law structures: {law_struct_count})"
    )
    for g8 in gate8_struct_laws[:15]:
        print(f"  - {g8}")

    print(f"[Gate 9] Dimensional Homogeneity & Non-Ordered Carrier Physics errors: {len(gate9_dim_carrier)}")
    for g9 in gate9_dim_carrier[:15]:
        print(f"  - {g9}")

    print(f"[Gate 10] Anti-Hypothesis-Smuggling & IR Topology Preservation errors: {len(gate10_smuggle_ir)}")
    for g10 in gate10_smuggle_ir[:15]:
        print(f"  - {g10}")

    print(
        f"[Gate 11] Private Ring-Clone & New-File Size Ceiling errors: {len(gate11_ring_size)} "
        f"(max_new_file_lines={MAX_NEW_FILE_LINES}, added_lean_files={len(added_lean_files)})"
    )
    for g11 in gate11_ring_size[:15]:
        print(f"  - {g11}")

    print(f"[Gate 12] Universal Zero-Axiom Mathematical Core & Carrier Unification errors: {len(gate12_univ_core)}")
    for g12 in gate12_univ_core[:15]:
        print(f"  - {g12}")

    hard_errors = (
        len(gate1_errors)
        + len(missing_witnesses)
        + len(gate2_binders)
        + len(gate5_hw_math)
        + len(gate7_continuum)
        + len(gate8_struct_laws)
        + len(gate9_dim_carrier)
        + len(gate10_smuggle_ir)
        + len(gate11_ring_size)
        + len(gate12_univ_core)
    )
    semantic_errors = (
        len(isolated)
        + len(gate2_dead_imports)
        + len(gate2_binders)
        + len(gate3_unused_fields)
        + len(gate3_taut)
        + len(gate3_degen_trig)
        + len(gate3_misnamed_iff)
        + len(gate3_and_intro)
        + len(gate3_vacuous)
        + len(gate3_doc_fraud)
        + len(gate5_hw_math)
        + len(gate6_clones)
        + len(gate7_continuum)
        + len(gate8_struct_laws)
        + len(gate9_dim_carrier)
        + len(gate10_smuggle_ir)
        + len(gate11_ring_size)
        + len(gate12_univ_core)
    )

    print(
        f"\nSummary: hard_errors={hard_errors}, semantic_findings={semantic_errors}, "
        f"strict={args.strict}, strict_semantic={args.strict_semantic}"
    )
    if args.strict and hard_errors > 0:
        print(f"[FAIL] --strict failed with {hard_errors} hard error(s).")
        return 1
    if args.strict_semantic and semantic_errors > 0:
        print(f"[FAIL] --strict-semantic failed with {semantic_errors} semantic finding(s).")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
