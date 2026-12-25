#!/usr/bin/env python3
"""
Pytest-discoverable Lean-to-Disk GDSII v6.0 & RS-274X Gerber Export Bridge Check.

Locates the repository root dynamically via `Path(__file__).resolve().parents[3]`
(overrideable via `FIELD_LEAN_REPO_ROOT` for out-of-tree staging tests), invokes
Lean 4 directly against the compiled `FieldLean.HardwareSerialization` module
(checking both `.lake/build/lib/lean` and `.lake/build/lib` on `LEAN_PATH`),
writes GDSII/Gerber output into pytest's `tmp_path` (or a `TemporaryDirectory`
when run as a script), and asserts binary round-trip integrity plus strict
zero-axiom compliance across all core `AxiomaticCircuits.VerifiedFoundry`
theorems and byte emitters.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

try:
    import pytest
except ImportError:  # pragma: no cover - standalone script execution
    pytest = None  # type: ignore[assignment]

REPO_ROOT = Path(os.environ.get("FIELD_LEAN_REPO_ROOT", Path(__file__).resolve().parents[3]))


def _find_lean_bin() -> Path | None:
    which_lean = shutil.which("lean")
    if which_lean:
        return Path(which_lean)
    elan_lean = Path(os.environ.get("HOME", "~")).expanduser() / ".elan" / "bin" / "lean"
    return elan_lean if elan_lean.is_file() else None


def _has_compiled_hw_serialization() -> bool:
    search_dirs: list[Path] = []
    if "LEAN_PATH" in os.environ:
        search_dirs.extend(Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p)
    search_dirs.extend([
        REPO_ROOT / ".lake" / "build" / "lib" / "lean",
        REPO_ROOT / ".lake" / "build" / "lib",
    ])
    return any((d / "FieldLean" / "Hardware" / "GdsiiGerberVerilogCodecs.olean").is_file() for d in search_dirs)


def _require_lean_runtime_or_skip() -> Path:
    lean_bin = _find_lean_bin()
    if lean_bin is None or not _has_compiled_hw_serialization():
        reason = (
            "Lean 4.15.0 binary or compiled FieldLean/Hardware/GdsiiGerberVerilogCodecs.olean not present "
            "(verified live in verify-lean.yml after `lake build`)"
        )
        if pytest is not None and os.environ.get("PYTEST_CURRENT_TEST"):
            pytest.skip(reason)
        raise AssertionError(reason)
    return lean_bin

REQUIRED_REPO_FILES = (
    Path("FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean"),
    Path("verification/simulator/m187_lean_to_fab_foundry_compiler.py"),
    Path("verification/simulator/m188_universal_ir_pcb_and_gdsii_compiler.py"),
    Path("verification/simulator/m189_sync_rtl_sta_cts_mixed_signal_gdsii_compiler.py"),
)

REQUIRED_ZERO_AXIOM_SYMBOLS = (
    "AxiomaticCircuits.VerifiedFoundry.byteToUInt8",
    "AxiomaticCircuits.VerifiedFoundry.compileLayoutToGdsiiStream",
    "AxiomaticCircuits.VerifiedFoundry.gdsii_bytes_roundtrip",
    "AxiomaticCircuits.VerifiedFoundry.gerber_rs274x_roundtrip",
    "AxiomaticCircuits.VerifiedFoundry.gdsii_drc_preserved_after_binary_roundtrip",
    "AxiomaticCircuits.VerifiedFoundry.demo_gdsii_decoded_lvs_exact_recovery",
    "AxiomaticCircuits.VerifiedFoundry.rv32i_encode_decode_utype",
    "AxiomaticCircuits.VerifiedFoundry.rv32i_encode_decode_itype",
    "AxiomaticCircuits.VerifiedFoundry.rv32i_encode_decode_rtype",
    "AxiomaticCircuits.VerifiedFoundry.rv32i_encode_decode_load",
    "AxiomaticCircuits.VerifiedFoundry.rv32i_encode_decode_store",
    "AxiomaticCircuits.VerifiedFoundry.rv32i_encode_decode_branch",
    "AxiomaticCircuits.VerifiedFoundry.rv32i_encode_decode_jal",
)


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    if "LEAN_PATH" not in env:
        candidates = [
            REPO_ROOT / ".lake" / "build" / "lib" / "lean",
            REPO_ROOT / ".lake" / "build" / "lib",
        ]
        existing = [str(p) for p in candidates if p.is_dir()]
        if existing:
            env["LEAN_PATH"] = os.pathsep.join(existing)
        else:
            env["LEAN_PATH"] = os.pathsep.join(str(p) for p in candidates)
    return env


def _run_lean_probe(tmp_dir: Path, lean_source: str) -> subprocess.CompletedProcess[str]:
    lean_bin = _require_lean_runtime_or_skip()
    probe_path = tmp_dir / "probe.lean"
    probe_path.write_text(lean_source, encoding="utf-8")
    return subprocess.run(
        [str(lean_bin), "-DwarningAsError=true", "--tstack=131072", str(probe_path)],
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=180,
    )


def _build_export_probe(out_gds: Path, out_gbr: Path) -> str:
    return f"""import FieldLean.Hardware.GdsiiGerberVerilogCodecs

open AxiomaticCircuits.VerifiedFoundry

#eval show IO Unit from do
  let gdsBytes : List UInt8 := compileLayoutToGdsiiStream demoGdsLib
  let gbrDoc : GerberDoc := {{
    apertures := [{{ dcode := 10, shape := GerberShape.circle 25 }}]
    cmds := [
      GerberCmd.selectAperture 10,
      GerberCmd.moveTo 0 0,
      GerberCmd.drawTo 100 0,
      GerberCmd.drawTo 100 100
    ]
  }}
  let gbrChars : List Char := compileGerberRs274x gbrDoc
  IO.println s!"GDS_BYTES_LEN={{gdsBytes.length}}"
  IO.println s!"GERBER_CHARS_LEN={{gbrChars.length}}"
  IO.println s!"GDS_ROUNDTRIP_OK={{(parseGdsiiBytes (bytesToNats gdsBytes)).isSome}}"
  IO.println s!"GBR_ROUNDTRIP_OK={{(parseGerberRs274x gbrChars).isSome}}"
  IO.FS.writeBinFile "{out_gds}" (ByteArray.mk gdsBytes.toArray)
  IO.FS.writeFile "{out_gbr}" (String.mk gbrChars)
"""


def _build_axiom_probe() -> str:
    lines = ["import FieldLean.Hardware.GdsiiGerberVerilogCodecs", ""]
    for sym in REQUIRED_ZERO_AXIOM_SYMBOLS:
        lines.append(f"#print axioms {sym}")
    return "\n".join(lines) + "\n"


def test_repo_foundry_files_present() -> None:
    """Verify HardwareSerialization.lean and m187-m189 Python compiler scripts exist under REPO_ROOT."""
    missing = [str(rel) for rel in REQUIRED_REPO_FILES if not (REPO_ROOT / rel).is_file()]
    assert not missing, f"Missing expected repo files under {REPO_ROOT}: {missing}"


def test_lean_gdsii_gerber_export_writes_valid_streams(tmp_path: Path) -> None:
    """Emit GDSII v6.0 binary and RS-274X Gerber ASCII directly from Lean into tmp_path."""
    out_gds = tmp_path / "demo_verified.gds"
    out_gbr = tmp_path / "demo_verified.gbr"

    proc = _run_lean_probe(tmp_path, _build_export_probe(out_gds, out_gbr))
    assert proc.returncode == 0, f"Lean export failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"

    assert out_gds.is_file() and out_gds.stat().st_size > 0
    assert out_gbr.is_file() and out_gbr.stat().st_size > 0

    gds_raw = out_gds.read_bytes()
    assert gds_raw[:4] == b"\x00\x06\x00\x02", f"Unexpected GDSII HEADER prefix: {gds_raw[:4]!r}"
    assert gds_raw[-4:] == b"\x00\x04\x04\x00", f"Unexpected GDSII ENDLIB suffix: {gds_raw[-4:]!r}"

    gbr_text = out_gbr.read_text(encoding="utf-8")
    assert "%FSLAX24Y24*%" in gbr_text
    assert "%MOMM*%" in gbr_text
    assert gbr_text.strip().endswith("M02*")


def test_lean_gdsii_gerber_roundtrip_eval(tmp_path: Path) -> None:
    """Confirm Lean's own binary/ASCII parsers successfully decode the emitted GDSII and Gerber streams."""
    out_gds = tmp_path / "rt_verified.gds"
    out_gbr = tmp_path / "rt_verified.gbr"

    proc = _run_lean_probe(tmp_path, _build_export_probe(out_gds, out_gbr))
    assert proc.returncode == 0, f"Lean round-trip eval failed:\n{proc.stderr}"
    assert "GDS_ROUNDTRIP_OK=true" in proc.stdout
    assert "GBR_ROUNDTRIP_OK=true" in proc.stdout


def test_lean_verified_foundry_zero_axioms(tmp_path: Path) -> None:
    """Confirm every VerifiedFoundry byte emitter, GDSII/Gerber/DRC/LVS, and RV32I theorem has zero axioms."""
    proc = _run_lean_probe(tmp_path, _build_axiom_probe())
    assert proc.returncode == 0, f"Lean axiom probe failed:\n{proc.stderr}"

    for sym in REQUIRED_ZERO_AXIOM_SYMBOLS:
        expected = f"'{sym}' does not depend on any axioms"
        assert expected in proc.stdout, f"Missing zero-axiom output: {expected}\nGot:\n{proc.stdout}"


def main() -> int:
    test_repo_foundry_files_present()
    with tempfile.TemporaryDirectory() as td:
        tmp_path = Path(td)
        test_lean_gdsii_gerber_export_writes_valid_streams(tmp_path)
        test_lean_gdsii_gerber_roundtrip_eval(tmp_path)
        test_lean_verified_foundry_zero_axioms(tmp_path)
    print(f"OK: All 4 Lean GDSII/Gerber bridge checks passed against {REPO_ROOT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
