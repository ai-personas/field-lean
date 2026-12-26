#!/usr/bin/env python3
"""
Regression and mutation-kill test suite for FieldLean repository audit engines
(`scripts/verify_bottom_up_zero_postulation.py`, `scripts/sync_and_verify_extracts.py`)
and Calma GDSII v6.0 binary record framing emitted by `FieldLean.HardwareSerialization`.
"""

from __future__ import annotations

import os
import struct
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "verification" / "scripts"))

import sync_and_verify_extracts as sync_guard  # noqa: E402
import verify_bottom_up_zero_postulation as eight_gate  # noqa: E402


def _load_repo_maps() -> tuple[dict[str, str], dict[str, str]]:
    raw_by_rel: dict[str, str] = {}
    stripped_by_rel: dict[str, str] = {}
    for rel in (
        "FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean",
        "FieldLean/Hardware/UnifiedHardwareCompiler.lean",
        "FieldLean/Algebra/SymmetricMonoidalCategory.lean",
        "FieldLean/Synthesis/CategoricalStockSynthesis.lean",
        "FieldLean/Physics/SymplecticCapacitiveDesalination.lean",
        "FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean",
        "FieldLean/Hardware/TracedMonoidalRtlRouter.lean",
        "FieldLean/Hardware/SynchronousStreamCoalgebra.lean",
        "FieldLean/Topology/HigherDimLinksSheavesFractons.lean",
    ):
        raw = (REPO_ROOT / rel).read_text(encoding="utf-8")
        raw_by_rel[rel] = raw
        stripped_by_rel[rel] = eight_gate.strip_comments_and_strings(raw)
    return raw_by_rel, stripped_by_rel


def test_clean_repo_passes_both_python_verifiers() -> None:
    """Assert the canonical repository passes both Python audit scripts with 0 findings."""
    p1 = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verification" / "scripts" / "sync_and_verify_extracts.py"), "--repo-root", str(REPO_ROOT)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert p1.returncode == 0, f"sync_and_verify_extracts failed:\n{p1.stdout}\n{p1.stderr}"

    p2 = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "verification" / "scripts" / "verify_bottom_up_zero_postulation.py"),
            "--repo-root",
            str(REPO_ROOT),
            "--strict",
            "--strict-semantic",
        ],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert p2.returncode == 0, f"verify_bottom_up_zero_postulation failed:\n{p2.stdout}\n{p2.stderr}"


def test_gate5_catches_rv32i_signext_mem_wrap_and_load_use_regressions() -> None:
    """Inject RV32I sign-extension, 32-bit memory wrap, dead hazard, and pre-WB regfile bugs."""
    raw_by_rel, stripped_by_rel = _load_repo_maps()
    hw_rel = "FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean"
    orig_hw = stripped_by_rel[hw_rel]

    # 1. Missing signExt21To32 in stepArchRv32i
    mut1 = dict(stripped_by_rel)
    mut1[hw_rel] = orig_hw.replace("signExt21To32", "id")
    f1 = eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, mut1)
    assert any("signExt21To32" in x for x in f1), f"Expected signExt21To32 failure, got: {f1}"

    # 2. Unwrapped (addr + 1) in readMemWord
    mut2 = dict(stripped_by_rel)
    mut2[hw_rel] = orig_hw.replace("readMemByte mem (wrap32 (addr + 1))", "readMemByte mem (addr + 1)", 1)
    f2 = eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, mut2)
    assert any("readMemWord" in x and "wrap32" in x for x in f2), f"Expected readMemWord wrap32 failure, got: {f2}"

    # 3. Pre-WB p.arch.regs passed to evalExForwardLatch in stepForwardPipe
    mut3 = dict(stripped_by_rel)
    mut3[hw_rel] = orig_hw.replace("evalExForwardLatch sAfterWb.regs", "evalExForwardLatch p.arch.regs", 1)
    f3 = eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, mut3)
    assert any("p.arch.regs" in x for x in f3), f"Expected load-use pre-WB regs failure, got: {f3}"

    # 4. Dead isLoadUseHazard branch inside `| none =>` of stepPipe
    import re as _re
    mut4 = dict(stripped_by_rel)
    mut4[hw_rel], n_sub4 = _re.subn(
        r"(def\s+stepPipe\b[\s\S]*?\|\s*none\s*=>)",
        r"\1\n      let _h := isLoadUseHazard none p.ifId",
        orig_hw,
        count=1,
    )
    assert n_sub4 == 1
    f4 = eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, mut4)
    assert any("isLoadUseHazard" in x for x in f4), f"Expected dead isLoadUseHazard failure, got: {f4}"


def test_gate5_catches_gdsii_v6_binary_codec_regressions() -> None:
    """Inject all 5 GDSII v6.0 binary format bugs and assert Gate 5 flags each one."""
    raw_by_rel, stripped_by_rel = _load_repo_maps()
    hw_rel = "FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean"
    orig_hw = stripped_by_rel[hw_rel]

    # 1. Zeroed IBM excess-64 UNITS
    m_u = dict(stripped_by_rel)
    m_u[hw_rel] = orig_hw.replace(
        "[0x00, 0x14, 0x03, 0x05,\n   0x3E, 0x41, 0x89, 0x37, 0x4B, 0xC6, 0xA7, 0xEF,\n   0x39, 0x44, 0xB8, 0x2F, 0xA0, 0x9B, 0x5A, 0x51]",
        "[0x00, 0x14, 0x03, 0x05] ++ List.replicate 16 0",
    )
    assert any("gdsUnitsRec" in x for x in eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, m_u))

    # 2. Missing +4 header bytes in encodeGdsStringRec
    m_s = dict(stripped_by_rel)
    m_s[hw_rel] = orig_hw.replace("encodeU16BE (4 + cs.length)", "encodeU16BE cs.length")
    assert any("encodeGdsStringRec" in x for x in eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, m_s))

    # 3. Invalid 10-byte DATATYPE header [0x00, 0x0A, 0x0E, 0x02]
    m_d = dict(stripped_by_rel)
    m_d[hw_rel] = orig_hw.replace("[0x00, 0x06, 0x0E, 0x02]", "[0x00, 0x0A, 0x0E, 0x02]", 1)
    assert any("DATATYPE" in x for x in eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, m_d))

    # 4. Non-standard un-headered count prefix in encodeGdsStruct
    m_c = dict(stripped_by_rel)
    m_c[hw_rel] = orig_hw.replace("gdsBgnStrRec ++", "gdsBgnStrRec ++ encodeU16BE st.rects.length ++", 1)
    assert any("un-headered count" in x for x in eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, m_c))

    # 5. Discarded XY vertex coordinates in decodeGdsRect
    m_xy = dict(stripped_by_rel)
    assert "| some (x4, y4, r10) =>" in orig_hw
    m_xy[hw_rel] = orig_hw.replace("| some (x4, y4, r10) =>", "| some (_, _, r10) =>", 1)
    assert any("decodeGdsRect" in x for x in eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, m_xy))


def test_gate5_catches_math_eda_topology_and_thermo_theorem_deletions() -> None:
    """Ensure removal of any newly added domain fidelity theorem is caught by Gate 5."""
    raw_by_rel, stripped_by_rel = _load_repo_maps()
    cases = [
        ("FieldLean/Algebra/SymmetricMonoidalCategory.lean", "RLinearHochschildH2Setoid", "RemovedSetoid"),
        ("FieldLean/Synthesis/CategoricalStockSynthesis.lean", "b11_truncCubic_nontrivial_in_rlinear_hochschildH2Setoid", "removed_b11"),
        ("FieldLean/Hardware/TracedMonoidalRtlRouter.lean", "m188_assignLeftEdgeTracks_achieves_clique_density", "removed_left_edge"),
        ("FieldLean/Hardware/UnifiedHardwareCompiler.lean", "retiming_bellman_ford_arrival_certifies_clock_period_feasible", "removed_retiming"),
        ("FieldLean/Topology/HigherDimLinksSheavesFractons.lean", "t07_hyp73Degree3PatchGraph", "removed_patch"),
        ("FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean", "m184_kapitza_berry_second_law_carnot_work_bound", "removed_carnot"),
        ("FieldLean/Physics/SymplecticCapacitiveDesalination.lean", "m178_continuum_logarithmic_gibbs_mixing_pos", "removed_gibbs"),
    ]
    for rel, target, replacement in cases:
        mut = dict(stripped_by_rel)
        mut[rel] = mut[rel].replace(target, replacement)
        findings = eight_gate.check_hardware_and_math_fidelity(REPO_ROOT, raw_by_rel, mut)
        assert any(rel in f for f in findings), f"Expected Gate 5 finding for {rel} ({target}), got: {findings}"


def test_gate8c_catches_lawless_algebraic_structures() -> None:
    """Ensure a lawless AlgBimodule / RingCore record with 0 equational laws fails Gate 8c."""
    sample = """
structure BadLawlessAlgBimodule (R A M : Type) where
  add : M → M → M
  zero : M
  smulL : A → M → M
  smulR : M → A → M
"""
    stripped = eight_gate.strip_comments_and_strings(sample)
    ms = list(eight_gate.DECL_START_RE.finditer(stripped))
    assert len(ms) == 1
    sig, ret, body = eight_gate.extract_decl_signature_and_body(stripped, ms[0].start(), len(stripped))
    records = [("FieldLean/Synthesis/CategoricalStockSynthesis.lean", "structure", "BadLawlessAlgBimodule", 2, sig, ret, body)]
    findings, _ = eight_gate.check_structure_field_law_smuggling({"FieldLean/Synthesis/CategoricalStockSynthesis.lean": stripped}, records)
    assert any("BadLawlessAlgBimodule" in f and "0 equational law fields" in f for f in findings), findings


def test_hygiene_and_closed_arith_padding_detectors(tmp_path: Path) -> None:
    """Verify 0-simp banner lies, scratch markers, orphaned #print axioms, and closed numeric hub padding fail."""
    fl_dir = tmp_path / "FieldLean"
    fl_dir.mkdir(parents=True)

    bad_file = fl_dir / "BadHygiene.lean"
    bad_file.write_text(
        "/-! Module header claiming 0 `simp` and #print axioms audit. ? Check: scratchpad -/\n"
        "theorem demo (x : Nat) : x = x := by\n"
        "  simp only []\n",
        encoding="utf-8",
    )
    assert sync_guard.check_hygiene(fl_dir) == 3

    # Closed numeric literal conjunct inside parameterized bridge theorem
    assert eight_gate.has_closed_arithmetic_conjunct(
        "theorem pad_bridge (x : F)",
        "x = x ∧ 6 < 15 ∧ 2 * 2 * 4 = 3 * 5 + 1",
    )
    assert eight_gate.has_closed_arithmetic_conjunct(
        "theorem pad_b11 {F : Type} (x : F)",
        "f x = g x ∧ 1681 > 20 * 84",
    )
    # Legitimate domain constant comparison must NOT trigger false positive
    assert not eight_gate.has_closed_arithmetic_conjunct(
        "theorem real_bridge (x : F)",
        "t06_gf5_count_null_all = 25 ∧ spec15_count x = 16",
    )


def test_gdsii_v6_binary_record_stream_framing(tmp_path: Path) -> None:
    """If Lean 4.15.0 + HardwareSerialization.olean are present, parse every binary GDSII v6.0 record."""
    from check_lean_gds_gerber_roundtrip import _build_export_probe, _find_lean_bin, _has_compiled_hw_serialization, _run_lean_probe

    if _find_lean_bin() is None or not _has_compiled_hw_serialization():
        pytest.skip("Lean runtime not on PATH; covered in CI verify-lean job")

    out_gds = tmp_path / "framing_check.gds"
    out_gbr = tmp_path / "framing_check.gbr"
    proc = _run_lean_probe(tmp_path, _build_export_probe(out_gds, out_gbr))
    assert proc.returncode == 0, proc.stderr

    data = out_gds.read_bytes()
    pos = 0
    tags: list[int] = []
    while pos < len(data):
        assert pos + 4 <= len(data), f"Truncated GDSII record header at byte {pos}"
        rec_len, rec_tag = struct.unpack(">HH", data[pos : pos + 4])
        assert rec_len >= 4, f"Invalid GDSII record length {rec_len} < 4 at byte {pos}"
        assert pos + rec_len <= len(data), f"GDSII record length {rec_len} overflows stream at {pos}/{len(data)}"
        payload = data[pos + 4 : pos + rec_len]
        tags.append(rec_tag)
        if rec_tag == 0x0305:  # UNITS
            assert len(payload) == 16 and any(b != 0 for b in payload), "GDSII UNITS has zero scale factors"
        elif rec_tag == 0x0E02:  # DATATYPE
            assert rec_len == 6, f"GDSII DATATYPE must be 6 bytes, got {rec_len}"
        elif rec_tag == 0x2F03:  # PLEX
            assert rec_len == 8, f"GDSII PLEX must be 8 bytes, got {rec_len}"
        elif rec_tag == 0x1003:  # XY
            assert rec_len == 44, f"GDSII 5-vertex XY box must be 44 bytes, got {rec_len}"
            coords = struct.unpack(">10i", payload)
            assert (coords[0], coords[1]) == (coords[8], coords[9]), f"Unclosed GDSII XY box: {coords}"
        pos += rec_len

    assert pos == len(data), "Unconsumed trailing bytes in GDSII stream"
    assert tags[0] == 0x0002 and tags[-1] == 0x0400, f"Unexpected GDSII framing tags: {tags}"
    assert 0x0700 in tags and 0x0E02 in tags and 0x2F03 in tags


def test_gate12_catches_duplicate_carrier_clones_and_missing_core_wiring() -> None:
    """Ensure Gate 12 rejects ad-hoc Jet2/Quat/Oct structures outside FieldLean/Core/ and missing All.lean wiring."""
    base_stripped = {
        rel: (REPO_ROOT / rel).read_text(encoding="utf-8")
        for rel in (
            *eight_gate.UNIVERSAL_CORE_REQUIRED_FILES,
            "FieldLean/All.lean",
            "FieldLean/Audit/AxiomAudit.lean",
        )
    }
    base_stripped = {k: eight_gate.strip_comments_and_strings(v) for k, v in base_stripped.items()}
    assert eight_gate.check_universal_core_carrier_unification(base_stripped, []) == []

    bad_records = [
        ("FieldLean/Physics/PhotovoltaicMultisystem.lean", "structure", "m190_s07_Jet2", 10, "structure m190_s07_Jet2", "", ""),
        ("FieldLean/Physics/MultiSystemBaseChange.lean", "structure", "m187j_Scatter2Port", 20, "structure m187j_Scatter2Port", "", ""),
        ("FieldLean/Algebra/RingPolynomials.lean", "structure", "DualNum", 30, "structure DualNum", "", ""),
    ]
    f_dup = eight_gate.check_universal_core_carrier_unification(base_stripped, bad_records)
    assert any("m190_s07_Jet2" in x for x in f_dup), f"Expected duplicate Jet2 failure, got: {f_dup}"
    assert any("m187j_Scatter2Port" in x for x in f_dup), f"Expected duplicate Scatter2Port failure, got: {f_dup}"
    assert any("DualNum" in x for x in f_dup), f"Expected duplicate DualNum failure, got: {f_dup}"

    mut_trig = dict(base_stripped)
    mut_trig["FieldLean/Synthesis/ContinuumEquivalence.lean"] = (
        eight_gate.strip_comments_and_strings(
            (REPO_ROOT / "FieldLean/Synthesis/ContinuumEquivalence.lean").read_text(encoding="utf-8")
        ).replace("quadExtRat2_cos45_eq_realCos_pi_div_four", "removed_cos45_bridge")
    )
    f_trig = eight_gate.check_universal_core_carrier_unification(mut_trig, [])
    assert any("quadExtRat2_cos45_eq_realCos_pi_div_four" in x for x in f_trig), (
        f"Expected special-angle bridge failure, got: {f_trig}"
    )

    mut_all = dict(base_stripped)
    mut_all["FieldLean/All.lean"] = mut_all["FieldLean/All.lean"].replace(
        "field_lean_universal_zero_axiom_math_core_synthesis", "removed_core_synthesis"
    )
    f_wire = eight_gate.check_universal_core_carrier_unification(mut_all, [])
    assert any("field_lean_universal_zero_axiom_math_core_synthesis" in x for x in f_wire), f"Expected wiring failure, got: {f_wire}"


def test_gate6_and_gate12_catch_gf5_shadowing_unbridged_trig_lookup_ext_and_orphan_docs() -> None:
    """Verify global GF5 shadowing/re-def, unbridged special-angle constants, numeric lookup tables,
    duplicate carrier .ext theorems, and orphaned /-- ... -/ docstrings are all rejected."""
    # 1. Gate 6: Suite/module-local GF5 op & NonOrderedField GF5 shadowing in ANY non-canonical file
    bad_gf5_map = {
        "FieldLean/Topology/PolytopesOctonionsHaahCode.lean": (
            "def m192s99_gf5_add (a b : GF5) : GF5 := a\n"
            "local instance (priority := 10000) m192s99_inst : NonOrderedField GF5 where\n"
        )
    }
    f_gf5 = eight_gate.check_clone_suites(bad_gf5_map)
    assert any("m192s99_gf5_add" in x for x in f_gf5), f"Expected GF5 op rejection, got: {f_gf5}"
    assert any("NonOrderedField GF5" in x for x in f_gf5), f"Expected NonOrderedField GF5 shadowing rejection, got: {f_gf5}"

    # 2. Gate 12: Unbridged 0-ary special-angle constant, 6-branch numeric lookup table, duplicate .ext, orphaned /-- ... -/
    base_stripped = {
        rel: eight_gate.strip_comments_and_strings((REPO_ROOT / rel).read_text(encoding="utf-8"))
        for rel in (
            *eight_gate.UNIVERSAL_CORE_REQUIRED_FILES,
            "FieldLean/Analysis/TrigonometryPi.lean",
            "FieldLean/Synthesis/ContinuumEquivalence.lean",
            "FieldLean/All.lean",
            "FieldLean/Audit/AxiomAudit.lean",
        )
    }
    lookup_body = "\n".join(f"  | {k} => {k * 17} / 1000" for k in range(6))
    adv_records = [
        ("FieldLean/Analysis/QuadraticExtension.lean", "def", "cos15", 100, "def cos15", "FieldLeanRat", "966 / 1000"),
        ("FieldLean/Physics/PhotovoltaicMultisystem.lean", "def", "fakeSinLookup", 120, "def fakeSinLookup (k : Nat)", "FieldLeanRat", lookup_body),
        ("FieldLean/Analysis/ExponentialHyperbolic.lean", "theorem", "Jet2_ext", 140, "theorem Jet2_ext", "x = y", "rfl"),
    ]
    bad_raw = {
        "FieldLean/Topology/PolytopesOctonionsHaahCode.lean": "/-- Orphaned doc-comment left after deleting def. -/\n/-- Next real doc. -/\ndef ok : Nat := 1\n"
    }
    f_g12 = eight_gate.check_universal_core_carrier_unification(base_stripped, adv_records, bad_raw)
    assert any("cos15" in x and "bridge" in x for x in f_g12), f"Expected unbridged cos15 failure, got: {f_g12}"
    assert any("fakeSinLookup" in x and "lookup" in x for x in f_g12), f"Expected lookup table failure, got: {f_g12}"
    assert any("Jet2_ext" in x for x in f_g12), f"Expected duplicate Jet2_ext failure, got: {f_g12}"
    assert any("orphaned" in x for x in f_g12), f"Expected orphaned doc-comment failure, got: {f_g12}"
