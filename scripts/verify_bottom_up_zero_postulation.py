#!/usr/bin/env python3
"""
Hardened 8-Gate Bottom-Up Zero-Postulation, Continuum Congruence, Anti-Clone & Hardware-Spec Integrity Verifier.

Gates:
  [Gate 1] 17-Rule Prohibited Tokens / Zero Custom Axioms / Isolated `#print axioms`
  [Gate 2] Continuum Connectivity (Zero Islands / Zero Dead Imports) & Suspicious Law Binders
  [Gate 3] Anti-Ledger & Tautology Guard (Unused Fields, Tautologies, Mixed `rfl`-Evasion Tuples, Rational Padding, Docstring Fraud)
  [Gate 4] Balanced-Parser Non-Degenerate Constructive Law Witnesses
  [Gate 5] Hardware, RV32I ISA, Forwarding Pipeline, EDA (Left-Edge/VCG, Per-Sink Elmore) & Target-Bound Spec Fidelity
  [Gate 6] General Pairwise Prefix-Normalized Suite-Clone Detector & Redundant Carrier Tables
  [Gate 7] Continuum `CauchyReal` Setoid Congruences, `SetoidOrderedFieldHom` & Non-Linear FTC (`ftc_constructive_sq`)
  [Gate 8] Structure-Field Law-Smuggling Audit & Constructive Witness Enforcement
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import Counter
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
    "stray #print axioms in library": r"^\s*#print\s+axioms\b",
}

ALLOW_PARTIAL = {"lean/FieldLean/Discovery.lean"}
ALLOW_PRINT_AXIOMS = {"lean/FieldLean/FrontierAxiomAudit.lean"}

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
    r"^FieldLean\.(?:AlgebraicReal|Constructive[A-Za-z0-9_]*)$"
)

SUITE_BLOCK_RE = re.compile(r"section\s+(Suite_[A-Za-z0-9_]+)\b([\s\S]*?)end\s+\1\b")
SUITE_PREFIX_NORM_RE = re.compile(r"\b(?:m\d+s\d+|b\d+s\d+|spec\d+s\d+|t\d+)_")

STRUCT_FIELD_START_RE = re.compile(r"^[ \t]{2,8}\(?([A-Za-z_][A-Za-z0-9_']*)\s*:", re.MULTILINE)
LEGACY_LAW_STRUCT_CEILING = 195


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
        ("lean/specs/spec_multisystem_complex_spef_gf5_foundry_soc.lean", "spec13"),
        ("lean/specs/spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc.lean", "spec14"),
    ]:
        s = stripped_by_rel.get(spec_rel, "")
        if s:
            if re.search(r"\|\s*\.par\s+g1\s+g2\s*=>[^\n]*\bcomp\b", s):
                findings.append(f"{spec_rel}: `.par g1 g2` lowered identically to sequential `comp`")
            if re.search(rf"def\s+{pfx}CritCombDelayPs[\s\S]{{0,350}}?\|\s*\.par\s+g1\s+g2\s*=>\s*{pfx}CritCombDelayPs\s+g1\s*\+\s*{pfx}CritCombDelayPs\s+g2", s):
                findings.append(f"{spec_rel}: `{pfx}CritCombDelayPs` adds parallel `.par` delays instead of `Nat.max`")
            if re.search(rf"\|\s*\.feedback_comb\b[^=\n]*=>\s*{pfx}LowerGraphToSyncIr\s+g\b", s):
                findings.append(f"{spec_rel}: `.feedback_comb` silently drops feedback loop during lowering")

    s189 = stripped_by_rel.get("lean/specs/spec_m189_ir_base.lean", "")
    if s189 and re.search(r"def\s+primCutsDigitalCombLoop[\s\S]{0,300}?\|\s*_\s*=>\s*true", s189):
        findings.append("lean/specs/spec_m189_ir_base.lean: `primCutsDigitalCombLoop` uses unsound wildcard `| _ => true`")

    s187 = stripped_by_rel.get("lean/specs/spec_m187_ir_base.lean", "")
    if s187:
        m = re.search(r"structure\s+RationalVal\s+where([\s\S]{0,200}?)(?:deriving|\n\n)", s187)
        if m and "den_pos" not in m.group(1) and "0 < den" not in m.group(1) and "den ≠ 0" not in m.group(1):
            findings.append("lean/specs/spec_m187_ir_base.lean: `RationalVal` lacks `0 < den` / `den ≠ 0` invariant")

    shw = stripped_by_rel.get("lean/FieldLean/HardwareSerialization.lean", "")
    if shw:
        if re.search(r"def\s+stepPipe[\s\S]{0,900}?\|\s*some\s*\(\s*_\s*,\s*[A-Za-z0-9_']+\s*\)", shw):
            findings.append("lean/FieldLean/HardwareSerialization.lean: `stepPipe` discards pipeline latch PC `(_, inst)`")
        if re.search(r"theorem\s+rv32i_alu_to_alu_forwarding_matches_sequential[\s\S]{0,900}?rd\s*:=\s*none", shw):
            findings.append("lean/FieldLean/HardwareSerialization.lean: forwarding theorem hardcodes `memWb := { rd := none }`")
        # Part B Check 5.19: LUI and AUIPC explicit wrap32 in stepArchRv32i
        m_arch = re.search(r"def\s+stepArchRv32i\b([\s\S]{0,1200}?)\|\s*\.jType\b", shw)
        if not m_arch or not re.search(r"\.uType\s+\.lui\b[^\n]*\bwrap32\s*\(", m_arch.group(1)) or not re.search(r"\.uType\s+\.auipc\b[^\n]*\bwrap32\s*\(", m_arch.group(1)):
            findings.append("lean/FieldLean/HardwareSerialization.lean: `stepArchRv32i` omits explicit `wrap32` on `LUI` / `AUIPC`")
        if "theorem rv32i_auipc_lui_wrap32_overflow_safe" not in shw:
            findings.append("lean/FieldLean/HardwareSerialization.lean: missing `rv32i_auipc_lui_wrap32_overflow_safe`")
        # Part B Check 5.20: Unified data-carrying 5-stage forwarding pipeline
        if "structure ForwardPipeState" not in shw or "def stepForwardPipe" not in shw or "theorem stepForwardPipe_alu_chain_matches_arch" not in shw:
            findings.append("lean/FieldLean/HardwareSerialization.lean: `ForwardLatch` not integrated into unified 5-stage `ForwardPipeState` / `stepForwardPipe`")
        else:
            m_fp = re.search(r"def\s+stepForwardPipe\b([\s\S]{0,2200}?)(?:theorem|end\s+VerifiedFoundry)", shw)
            if not m_fp or "evalExForwardLatch" not in m_fp.group(1):
                findings.append("lean/FieldLean/HardwareSerialization.lean: `stepForwardPipe` does not evaluate EX bypass latches via `evalExForwardLatch`")

    sbio = stripped_by_rel.get("lean/specs/spec_sync_rv32i_edge_ai_biomedical_soc.lean", "")
    if sbio:
        if re.search(r"\|\s*51\s*,\s*2\s*=>[\s\S]{0,160}?Nat\.blt", sbio):
            findings.append("lean/specs/spec_sync_rv32i_edge_ai_biomedical_soc.lean: signed `SLT` (opcode 51, funct3 2) implemented with unsigned `Nat.blt`")
        # Part B Check 5.21: funct7 SUB vs ADD discrimination in biomedRv32iStep
        m_bstep = re.search(r"def\s+biomedRv32iStep\b([\s\S]{0,8000}?)def\s+biomedRv32iRun\b", sbio)
        if not m_bstep or "funct7" not in m_bstep.group(1) or not re.search(r"\|\s*51\s*,\s*0\s*=>[\s\S]{0,260}?funct7\s+32", m_bstep.group(1)):
            findings.append("lean/specs/spec_sync_rv32i_edge_ai_biomedical_soc.lean: `biomedRv32iStep` ignores `funct7` (`SUB` vs `ADD`) on opcode `(51, 0)`")
        if "theorem biomed_rv32i_sub_vs_add_funct7_discrimination" not in sbio:
            findings.append("lean/specs/spec_sync_rv32i_edge_ai_biomedical_soc.lean: missing `biomed_rv32i_sub_vs_add_funct7_discrimination`")

    szob = stripped_by_rel.get("lean/specs/spec_precision_zobel_rf_afe.lean", "")
    if szob and "r0_ohm := 100" in szob and re.search(r"let\s+r0\b[^\n]*mkRat\s+50\s+1", szob):
        findings.append("lean/specs/spec_precision_zobel_rf_afe.lean: spec `r0_ohm := 100` contradicted by signoff `r0 := 50`")

    ssol = stripped_by_rel.get("lean/specs/spec_universal_solar_mppt_dab_microgrid.lean", "")
    if ssol and "dab_bridge 96000 48000" in ssol and re.search(r"let\s+v1\b[^\n]*mkRat\s+400\s+1", ssol):
        findings.append("lean/specs/spec_universal_solar_mppt_dab_microgrid.lean: spec `96V->48V` contradicted by signoff `v1 := 400`")

    skur = stripped_by_rel.get("lean/specs/spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc.lean", "")
    if skur and "period_ps := 4000" in skur and "10000" in skur:
        if re.search(r"spec14_concrete_sta_dag[\s\S]{0,800}?10000", skur):
            findings.append("lean/specs/spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc.lean: 250 MHz (`4000 ps`) spec signed off against `10000 ps` STA budget")

    sddc = stripped_by_rel.get("lean/specs/spec_sync_ddc_sdr_radar_baseband_soc.lean", "")
    if sddc and "cic_decimator 18 4 32" in sddc and re.search(r"let\s+R\s*:=\s*8\b", sddc):
        findings.append("lean/specs/spec_sync_ddc_sdr_radar_baseband_soc.lean: spec `CIC(M=4,R=32)` contradicted by signoff `R := 8, M := 3`")

    secg_raw = raw_by_rel.get("lean/specs/spec_universal_biomedical_ecg_ai_soc.lean", "")
    if secg_raw and "sar_adc_cdac 10 " in secg_raw and "12-bit SAR-ADC" in secg_raw:
        findings.append("lean/specs/spec_universal_biomedical_ecg_ai_soc.lean: 10-bit `sar_adc_cdac 10` mislabeled `12-bit SAR-ADC`")

    # Part B Check 5.25: Spec 01 & Spec 03 concrete_rat_signoff bound directly to target efficiency_min_pct
    ssmp = stripped_by_rel.get("lean/specs/spec_1kw_smps_400v_to_48v.lean", "")
    if ssmp:
        m01 = re.search(r"theorem\s+spec_1kw_smps_concrete_rat_signoff\b([\s\S]{0,1200}?)(?:end\s+AxiomaticCircuits|$)", ssmp)
        if not m01 or "smps_1kw_power_target" not in m01.group(1) or "efficiency_min_pct" not in m01.group(1) or "mkRat 95 100" in m01.group(1):
            findings.append("lean/specs/spec_1kw_smps_400v_to_48v.lean: `spec_1kw_smps_concrete_rat_signoff` decoupled from `smps_1kw_power_target.efficiency_min_pct` (96%)")

    sev = stripped_by_rel.get("lean/specs/spec_3kw2_800v_ev_to_48v_zvs_llc.lean", "")
    if sev:
        m03 = re.search(r"theorem\s+spec_3kw2_800v_ev_concrete_rat_signoff\b([\s\S]{0,1400}?)(?:end\s+AxiomaticCircuits|$)", sev)
        if not m03 or "ev_3kw2_power_target" not in m03.group(1) or "efficiency_min_pct" not in m03.group(1) or "mkRat 120 1" in m03.group(1) or "mkRat 96 100" in m03.group(1):
            findings.append("lean/specs/spec_3kw2_800v_ev_to_48v_zvs_llc.lean: `spec_3kw2_800v_ev_concrete_rat_signoff` decoupled from `ev_3kw2_power_target.efficiency_min_pct` (97%)")

    # Part B Check 5.24: Spec 15 semantic directional arm-clone check
    s3dic = stripped_by_rel.get("lean/specs/spec_3dic_topological_cloaked_thue_morse_foundry_soc.lean", "")
    if s3dic:
        if re.search(r"def\s+spec15s43_branchZ[^\n]*\(_dir\s*:\s*Bool\)", s3dic):
            findings.append("lean/specs/spec_3dic_topological_cloaked_thue_morse_foundry_soc.lean: `spec15s43_branchZ` ignores `_dir : Bool` making zero-skew vacuous `rfl`")
        for m_arm in re.finditer(r"let\s+armPos\s*:=\s*([\s\S]{10,400}?)\s+let\s+armNeg\s*:=\s*([\s\S]{10,400}?)\s+match\s+dir\s+with", s3dic):
            pos_norm = " ".join(m_arm.group(1).split())
            neg_norm = " ".join(m_arm.group(2).split())
            if pos_norm == neg_norm:
                findings.append("lean/specs/spec_3dic_topological_cloaked_thue_morse_foundry_soc.lean: `armPos` and `armNeg` are syntactically identical clones (tautological directional symmetry)")
        if "structure spec15s43_DirCTree64Params" not in s3dic or "def spec15s43_trueDirDelay64" not in s3dic or "theorem spec15s43_trueDirDelay64_balanced_zero_skew" not in s3dic:
            findings.append("lean/specs/spec_3dic_topological_cloaked_thue_morse_foundry_soc.lean: missing genuine two-arm `spec15s43_DirCTree64Params` / `spec15s43_trueDirDelay64_balanced_zero_skew`")

    # Part B Check 5.22: M188 forward Left-Edge sweep, membership iff & VCG acyclicity
    sm188 = stripped_by_rel.get("lean/FieldLean/Frontier/M188.lean", "")
    if sm188:
        m = re.search(r"def\s+m188_assignLeftEdgeTracks([\s\S]{0,400}?)(?:theorem|def|private)", sm188)
        if m and "sort" not in m.group(1).lower():
            findings.append("lean/FieldLean/Frontier/M188.lean: `m188_assignLeftEdgeTracks` omits left-edge coordinate sorting")
        if re.search(r"def\s+m188_assignSortedTracks\b[\s\S]{0,250}?\|\s*iv\s*::\s*rest\s*=>\s*m188_insertIntoTracks\b[^\n]*\(m188_assignSortedTracks\b", sm188):
            findings.append("lean/FieldLean/Frontier/M188.lean: `m188_assignSortedTracks` packs right-to-left (`foldr`) instead of forward left-to-right")
        if "def m188_assignSortedTracksAcc" not in sm188 or "theorem m188_assignLeftEdgeTracks_mem_iff" not in sm188:
            findings.append("lean/FieldLean/Frontier/M188.lean: missing forward `m188_assignSortedTracksAcc` or `m188_assignLeftEdgeTracks_mem_iff`")
        if "def m188_vcgOrderValid" not in sm188 or "theorem m188_vcg_topological_track_order_no_vertical_overlap" not in sm188:
            findings.append("lean/FieldLean/Frontier/M188.lean: missing VCG vertical constraint soundness `m188_vcgOrderValid` / `m188_vcg_topological_track_order_no_vertical_overlap`")

    # Part B Check 5.23: M189 cSeg inclusion + per-sink path Elmore delay
    sm189 = stripped_by_rel.get("lean/FieldLean/Frontier/M189.lean", "")
    if sm189:
        if re.search(r"def\s+m189g_rcTreeElmoreDelay\b[\s\S]{0,220}?\|\s*\.branch\s+rSeg\s+_\s+children\b", sm189):
            findings.append("lean/FieldLean/Frontier/M189.lean: `m189g_rcTreeElmoreDelay` discards segment capacitance `cSeg` (`.branch rSeg _ children`)")
        if "def m189g_rcTreeSinkPathDelay" not in sm189 or "theorem m189g_rcTreeSinkPathDelay_le_treeElmoreDelay" not in sm189:
            findings.append("lean/FieldLean/Frontier/M189.lean: missing per-sink path-addressed Elmore delay `m189g_rcTreeSinkPathDelay`")

    sdag = stripped_by_rel.get("lean/FieldLean/HardwareDag.lean", "")
    if sdag:
        if "combDelay" in sdag and len(re.findall(r"\bcombDelay\b", sdag)) <= 1:
            findings.append("lean/FieldLean/HardwareDag.lean: `SeqGraph.combDelay` declared in retiming graph but never used")
        if re.search(r"theorem\s+e12_decade_coverage_within_10pct[\s\S]{0,250}?\(hhi\s*:\s*t\s*≤\s*82\)", sdag):
            findings.append("lean/FieldLean/HardwareDag.lean: `e12_decade_coverage_within_10pct` truncates decade at `t ≤ 82` (missing `83..99` wrap-around)")

    scat = stripped_by_rel.get("lean/FieldLean/Categorical.lean", "")
    if scat:
        m = re.search(r"structure\s+AssocAlgOver\s+\{R\s*:\s*Type\s+u\}\s*\(C\s*:\s*m177_CommRingCore\s+R\)([\s\S]{0,600}?)structure\s+AlgBimodule", scat)
        if m and "smul" not in m.group(1):
            findings.append("lean/FieldLean/Categorical.lean: `AssocAlgOver` takes phantom `{R} (C : m177_CommRingCore R)` without `smul` scalar action")

    sb08_raw = raw_by_rel.get("lean/FieldLean/Bridges/B08_FrontierCohomology.lean", "")
    sb08 = stripped_by_rel.get("lean/FieldLean/Bridges/B08_FrontierCohomology.lean", "")
    if sb08 and "mac_lane" in sb08 and "pentagon" not in sb08 and "triangle" not in sb08:
        if "coherence" in sb08_raw.lower():
            findings.append("lean/FieldLean/Bridges/B08_FrontierCohomology.lean: claims Mac Lane coherence without ever invoking `pentagon` or `triangle`")

    scr = stripped_by_rel.get("lean/FieldLean/ConstructiveReal.lean", "")
    if scr:
        m = re.search(r"structure\s+SetoidOrderedField[\s\S]{0,4500}?\b(?:theorem|def)\s+", scr)
        if m and "pos_congr" not in m.group(0):
            findings.append("lean/FieldLean/ConstructiveReal.lean: `SetoidOrderedField` lacks `pos_congr` / `lt_congr` congruence fields")

    sw01 = stripped_by_rel.get("lean/FieldLean/Waves/W01.lean", "")
    if sw01 and "def jjWeierstrassRationalJosephsonTrigLaw" in sw01:
        m = re.search(r"def\s+jjWeierstrassRationalJosephsonTrigLaw[\s\S]{0,300}", sw01)
        if m and "JosephsonTrigLaw" in m.group(0):
            raw_w01 = raw_by_rel.get("lean/FieldLean/Waves/W01.lean", "")
            idx = sw01.find("def jjWeierstrassRationalJosephsonTrigLaw")
            doc_near = raw_w01[max(0, idx - 400) : idx + 200].lower()
            if "non-periodic" not in doc_near and "stereographic" not in doc_near:
                findings.append("lean/FieldLean/Waves/W01.lean: `jjWeierstrassRationalJosephsonTrigLaw` claims Josephson trig without disclosing non-periodic stereographic model")

    sm191_raw = raw_by_rel.get("lean/FieldLean/Frontier/M191.lean", "")
    sm191 = stripped_by_rel.get("lean/FieldLean/Frontier/M191.lean", "")
    if sm191 and "def t07_hyp73Boundary" in sm191 and "t07_hyp73_cheeger_linear_bound" in sm191:
        idx = sm191.find("def t07_hyp73Boundary")
        if "FinGraph" not in sm191[idx : idx + 6500] or "recurrence" not in sm191_raw[max(0, idx - 300) : idx + 3500].lower():
            findings.append("lean/FieldLean/Frontier/M191.lean: `t07_hyp73_cheeger_linear_bound` proves 1D recurrence without graph cut or recurrence qualification")

    return findings


def check_clone_suites(stripped_by_rel: Dict[str, str]) -> List[str]:
    findings: List[str] = []
    sm192 = stripped_by_rel.get("lean/FieldLean/Frontier/M192.lean", "")
    if "Suite_M192_S12" in sm192 and "Suite_M192_S22" in sm192:
        if re.search(r"def\s+m192s12_octMul\b", sm192) and re.search(r"def\s+m192s22_octMul\b", sm192):
            findings.append("lean/FieldLean/Frontier/M192.lean: `Suite_M192_S22` is a 95% renamed clone of `Suite_M192_S12` (`m192s12_*` -> `m192s22_*`)")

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
            if len(norm_lines) >= 120:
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

    for rel, pat, label in [
        ("lean/FieldLean/Bridges/B10_Topology3DIcFoundry.lean", r"def\s+b10s\d+_gf5(?:Add|Field|Ring)", "B10 suite-local GF5 re-definitions"),
        ("lean/specs/spec_3dic_topological_cloaked_thue_morse_foundry_soc.lean", r"def\s+spec15s\d+_gf5_?[aA]dd", "Spec 15 slice-local GF5 re-definitions"),
    ]:
        s = stripped_by_rel.get(rel, "")
        hits = re.findall(pat, s)
        if len(hits) >= 2:
            findings.append(f"{rel}: {len(hits)} redundant {label}: {hits[:5]}")
    return findings


def check_continuum_setoid_congruences(stripped_by_rel: Dict[str, str]) -> List[str]:
    """Gate 7: Verify Part C CauchyReal setoid congruences, SetoidOrderedFieldHom, and non-linear FTC."""
    findings: List[str] = []

    sexp = stripped_by_rel.get("lean/FieldLean/ConstructiveAnalysisExp.lean", "")
    for sym in (
        "realInvPos_congr",
        "realCosh_congr",
        "realSinh_congr",
        "realTanh_congr",
        "realShockleyCurrent_congr",
        "realTanh_bounds",
    ):
        if not re.search(rf"\b(?:theorem|def)\s+{sym}\b", sexp):
            findings.append(f"lean/FieldLean/ConstructiveAnalysisExp.lean: missing exported `{sym}`")
    m_tb = re.search(r"(?:theorem|def)\s+realTanh_bounds\b([\s\S]{0,300}?):=", sexp)
    if m_tb and "<ᵣ" not in m_tb.group(1):
        findings.append("lean/FieldLean/ConstructiveAnalysisExp.lean: `realTanh_bounds` lacks strict `<ᵣ` constructive bounds")

    strig = stripped_by_rel.get("lean/FieldLean/ConstructiveTrig.lean", "")
    for sym in (
        "realCos_congr",
        "realSin_congr",
        "realSinc_congr",
        "realSincHalfDiff_congr",
    ):
        if not re.search(rf"\b(?:theorem|def)\s+{sym}\b", strig):
            findings.append(f"lean/FieldLean/ConstructiveTrig.lean: missing exported `{sym}`")
    m_jlaw = re.search(r"structure\s+RealJosephsonTrigLaw\b[^=\n]*?\bwhere\b([\s\S]{0,2000}?)(?:theorem|def)\s+", strig)
    if not m_jlaw:
        findings.append("lean/FieldLean/ConstructiveTrig.lean: missing `structure RealJosephsonTrigLaw`")
    else:
        for fld in ("sin_congr", "cos_congr", "sincHalfDiff_congr"):
            if fld not in m_jlaw.group(1):
                findings.append(f"lean/FieldLean/ConstructiveTrig.lean: `RealJosephsonTrigLaw` missing congruence field `{fld}`")

    scalc = stripped_by_rel.get("lean/FieldLean/ConstructiveCalculus.lean", "")
    for sym in ("realLnPos_congr", "hasUniformDeriv_sq", "ftc_constructive_sq"):
        if not re.search(rf"\b(?:theorem|def)\s+{sym}\b", scalc):
            findings.append(f"lean/FieldLean/ConstructiveCalculus.lean: missing exported `{sym}`")

    sbud = stripped_by_rel.get("lean/FieldLean/BottomUpDerivations.lean", "")
    for dup_sym in ("bud_realLnPos_congr", "bud_realInvPos_congr"):
        if re.search(rf"\b(?:theorem|def)\s+{dup_sym}\b", sbud):
            findings.append(f"lean/FieldLean/BottomUpDerivations.lean: duplicate private `{dup_sym}` not unified with `ConstructiveCalculus.realLnPos_congr`")

    scan = stripped_by_rel.get("lean/FieldLean/CanonicalEquivalence.lean", "")
    if "structure SetoidOrderedFieldHom" not in scan or "def ratToCauchyRealSetoidOrderedFieldHom" not in scan:
        findings.append("lean/FieldLean/CanonicalEquivalence.lean: missing `SetoidOrderedFieldHom` or `ratToCauchyRealSetoidOrderedFieldHom`")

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
        for idx, fm in enumerate(fms):
            fn = fm.group(1)
            end = fms[idx + 1].start() if idx + 1 < len(fms) else len(body)
            fty = body[fm.end() : end]
            if any(op in fty for op in ("=", "≤", "<", "≠", "↔", "≈ᵣ", "≤ᵣ", "<ᵣ", "Prop")) and ":=" not in fty.split("\n")[0]:
                law_fields.append(fn)
        if not law_fields:
            continue

        total_law_structs += 1
        short = sname.split(".")[-1]

        # 8a: Zero law-bundling structures permitted in lean/specs/* (except RationalVal.den_pos)
        if rel.startswith("lean/specs/") and short != "RationalVal":
            findings.append(f"{rel}:{ln}: spec structure `{short}` bundles embedded law field(s) {law_fields}")
            continue

        # 8b: Every law-carrying structure in Bridges, Continuum, or Hardware (plus any *Law/*Axiom/*Postulate in Frontier) MUST be witnessed
        must_be_witnessed = (
            rel.startswith("lean/FieldLean/Bridges/")
            or "Constructive" in rel
            or "AlgebraicReal" in rel
            or "RationalModel" in rel
            or "CanonicalEquivalence" in rel
            or "BottomUpDerivations" in rel
            or "Hardware" in rel
            or (rel.startswith("lean/FieldLean/Frontier/") and bool(re.search(r"(?:Law|Axiom|Postulate)s?$", short)))
        )
        if must_be_witnessed and short not in witnessed_names:
            findings.append(f"{rel}:{ln}: law-carrying structure `{short}` ({law_fields[:4]}) has 0 constructive witnesses")

    if total_law_structs > LEGACY_LAW_STRUCT_CEILING:
        findings.append(
            f"Repository law-carrying structure count {total_law_structs} exceeds strict ceiling {LEGACY_LAW_STRUCT_CEILING}"
        )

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

        for m in AND_INTRO_AT_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_and_intro.append(f"{rel}:{ln}: And.intro (@/fun)")

        for m in DEGEN_TRIG_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_degen_trig.append(f"{rel}:{ln}")

        for m in FAKE_KCL_RE.finditer(stripped):
            ln = stripped.count("\n", 0, m.start()) + 1
            gate3_vacuous.append(f"{rel}:{ln}: fake-KCL binder")
        if rel in ("lean/FieldLean/FrontierAxiomAudit.lean", "lean/FieldLean/All.lean"):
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

            if kind in ("theorem", "lemma"):
                if has_syntactic_tautology_conjunct(ret):
                    gate3_taut.append(f"{rel}:{ln}: {name}")
                b_clean = _body.strip()
                if b_clean.startswith("by"):
                    b_clean = b_clean[2:].strip()
                if b_clean.startswith("exact"):
                    b_clean = b_clean[5:].strip()
                is_hub_or_bridge = (
                    rel == "lean/FieldLean/All.lean"
                    or rel.startswith("lean/FieldLean/Bridges/")
                    or rel.endswith("All.lean")
                )
                if is_hub_or_bridge and RFL_TUPLE_LEDGER_RE.fullmatch(b_clean):
                    gate3_and_intro.append(f"{rel}:{ln}: {name} (pure 5+ rfl tuple ledger)")
                if is_hub_or_bridge and (
                    name.endswith("_cross_bridge")
                    or name.endswith("_zero_axiom")
                    or rel == "lean/FieldLean/Bridges/B11_CategoricalStockHub.lean"
                ):
                    elems = split_angle_tuple_elems(b_clean)
                    if len(elems) >= 4:
                        rfl_cnt = sum(
                            1 for e in elems if e == "rfl" or (e.startswith("fun ") and e.endswith("=> rfl"))
                        )
                        if rfl_cnt * 5 >= len(elems) * 3:
                            gate3_and_intro.append(
                                f"{rel}:{ln}: {name} (mixed rfl-evasion tuple: {rfl_cnt}/{len(elems)} rfl leaves)"
                            )
                if rel == "lean/FieldLean/All.lean" and name in (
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

    print(f"=== FieldLean Hardened 8-Gate Verification ({len(lean_files)} .lean files) ===")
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
        f"[Gate 8] Structure-Field Law-Smuggling & Unwitnessed Law-Structure errors: "
        f"{len(gate8_struct_laws)} (audited law structures: {law_struct_count}/{LEGACY_LAW_STRUCT_CEILING})"
    )
    for g8 in gate8_struct_laws[:15]:
        print(f"  - {g8}")

    hard_errors = (
        len(gate1_errors)
        + len(missing_witnesses)
        + len(gate2_binders)
        + len(gate5_hw_math)
        + len(gate7_continuum)
        + len(gate8_struct_laws)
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
