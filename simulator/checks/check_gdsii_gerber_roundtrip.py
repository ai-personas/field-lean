#!/usr/bin/env python3
"""
Deterministic Byte-Level GDSII v6.0 & RS-274X Gerber Round-Trip Check Suite.

Verifies that:
  1. `m188_universal_ir_pcb_and_gdsii_compiler.BinaryGdsiiWriter` and
     `m189_sync_rtl_sta_cts_mixed_signal_gdsii_compiler.BinaryGdsWriter` emit
     identical big-endian Calma GDSII v6.0 binary framing across all 13 core
     record opcodes (`HEADER 0x0002`, `BGNLIB 0x0102`, `LIBNAME 0x0206`,
     `UNITS 0x0305`, `BGNSTR 0x0502`, `STRNAME 0x0606`, `BOUNDARY 0x0800`,
     `LAYER 0x0D02`, `DATATYPE 0x0E02`, `XY 0x1003` 5-point closed contour,
     `ENDEL 0x1100`, `ENDSTR 0x0700`, `ENDLIB 0x0400`).
  2. `m188.decode_binary_gdsii_stream` recovers every boundary box, layer,
     datatype, closed 5-point coordinate sequence, and signed negative XY
     coordinate verbatim, matching `FieldLean.HardwareSerialization` framing
     invariants (even-length NUL padding, `len >= 4`, `pt[4] == pt[0]`).
  3. `m187_lean_to_fab_foundry_compiler.GerberWriter` produces valid RS-274X
     Gerber streams (`%FSLAX46Y46*%`, `%MOMM*%`, `%ADD...%`, `D<n>*`,
     `D02*`/`D01*`/`D03*`, `G36*`/`G37*`, `M02*`) that round-trip cleanly
     through an independent parser with zero unclosed regions or orphan ops.
"""

from __future__ import annotations

import re
import struct
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Tuple

REPO_SIM_DIR = Path(__file__).resolve().parents[2] / "simulator"
if not (REPO_SIM_DIR / "m188_universal_ir_pcb_and_gdsii_compiler.py").exists():
    REPO_SIM_DIR = Path("/tmp/field-lean-work/repo/simulator")
if str(REPO_SIM_DIR) not in sys.path:
    sys.path.insert(0, str(REPO_SIM_DIR))

import m187_lean_to_fab_foundry_compiler as m187
import m188_universal_ir_pcb_and_gdsii_compiler as m188
import m189_sync_rtl_sta_cts_mixed_signal_gdsii_compiler as m189

CORE_GDSII_OPCODES: List[Tuple[str, int]] = [
    ("HEADER", 0x0002),
    ("BGNLIB", 0x0102),
    ("LIBNAME", 0x0206),
    ("UNITS", 0x0305),
    ("BGNSTR", 0x0502),
    ("STRNAME", 0x0606),
    ("BOUNDARY", 0x0800),
    ("LAYER", 0x0D02),
    ("DATATYPE", 0x0E02),
    ("XY", 0x1003),
    ("ENDEL", 0x1100),
    ("ENDSTR", 0x0700),
    ("ENDLIB", 0x0400),
]


def _scan_gdsii_records(raw: bytes) -> List[Tuple[int, bytes]]:
    """Parse raw Calma GDSII v6.0 big-endian record stream without skipping bytes."""
    records: List[Tuple[int, bytes]] = []
    pos = 0
    n = len(raw)
    while pos < n:
        assert pos + 4 <= n, f"Truncated GDSII header at byte {pos}"
        rec_len, rec_type, data_type = struct.unpack(">HBB", raw[pos : pos + 4])
        assert rec_len >= 4, f"Invalid GDSII record length {rec_len} at byte {pos}"
        assert rec_len % 2 == 0, f"Odd GDSII record length {rec_len} at byte {pos}"
        assert pos + rec_len <= n, f"GDSII record overflows stream at byte {pos}"
        opcode = (rec_type << 8) | data_type
        payload = raw[pos + 4 : pos + rec_len]
        records.append((opcode, payload))
        pos += rec_len
    assert pos == n
    return records


def _parse_rs274x_gerber(text: str) -> Dict[str, object]:
    """Independent minimal RS-274X Gerber parser matching Lean's aperture/cmd model."""
    apertures: Dict[int, str] = {}
    commands: List[Tuple[str, ...]] = []
    in_region = False
    saw_fs = False
    saw_mm = False
    saw_m02 = False

    ap_re = re.compile(r"^%ADD(\d+)([CR]),([0-9.]+(?:X[0-9.]+)?)\*%$")
    sel_re = re.compile(r"^D(\d+)\*$")
    xy_op_re = re.compile(r"^X(-?\d+)Y(-?\d+)(D0[123])\*$")

    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line == "%FSLAX46Y46*%":
            saw_fs = True
        elif line == "%MOMM*%":
            saw_mm = True
        elif line == "G36*":
            assert not in_region, "Nested G36* region start"
            in_region = True
            commands.append(("G36",))
        elif line == "G37*":
            assert in_region, "G37* without matching G36*"
            in_region = False
            commands.append(("G37",))
        elif line == "M02*":
            saw_m02 = True
            commands.append(("M02",))
        elif (m := ap_re.match(line)) is not None:
            dcode = int(m.group(1))
            assert dcode >= 10, f"Invalid aperture D-code {dcode}"
            apertures[dcode] = f"{m.group(2)},{m.group(3)}"
        elif (m := sel_re.match(line)) is not None:
            dcode = int(m.group(1))
            assert dcode in apertures, f"Selected undeclared aperture D{dcode}"
            commands.append(("SEL", str(dcode)))
        elif (m := xy_op_re.match(line)) is not None:
            commands.append((m.group(3), m.group(1), m.group(2)))
        elif line.startswith("%") or line in ("G01*",):
            continue
        else:
            raise AssertionError(f"Unrecognized RS-274X line: {line!r}")

    assert not in_region, "Unclosed G36* region at EOF"
    return {
        "saw_fs": saw_fs,
        "saw_mm": saw_mm,
        "saw_m02": saw_m02,
        "apertures": apertures,
        "commands": commands,
    }


def _emit_sample_m188(lib_name: str, str_name: str, box: Tuple[int, int, int, int, int, int]) -> bytes:
    w = m188.BinaryGdsiiWriter(lib_name, user_unit=1e-3, meters_per_dbu=1e-9)
    w.begin_library()
    w.begin_struct(str_name)
    w.add_boundary_box(*box)
    w.end_struct()
    return w.end_library()


def _emit_sample_m189(lib_name: str, str_name: str, box: Tuple[int, int, int, int, int, int]) -> bytes:
    w = m189.BinaryGdsWriter(lib_name)
    w.begin_lib()
    w.begin_str(str_name)
    w.box(*box)
    w.end_str()
    return w.end_lib()


def test_gdsii_m188_and_m189_emit_all_13_core_opcodes_identically() -> None:
    box = (1, 0, 0, 0, 100, 40)
    raw_188 = _emit_sample_m188("DEMO_LIB", "TOP_CELL", box)
    raw_189 = _emit_sample_m189("DEMO_LIB", "TOP_CELL", box)
    assert raw_188 == raw_189

    recs = _scan_gdsii_records(raw_188)
    assert [op for op, _ in recs] == [op for _, op in CORE_GDSII_OPCODES]

    rec_map = dict(recs)
    assert rec_map[0x0002] == struct.pack(">h", 600)
    assert rec_map[0x0D02] == struct.pack(">h", 1)
    assert rec_map[0x0E02] == struct.pack(">h", 0)
    xy_ints = struct.unpack(">10i", rec_map[0x1003])
    assert xy_ints == (0, 0, 100, 0, 100, 40, 0, 40, 0, 0)
    assert xy_ints[:2] == xy_ints[-2:]


def test_gdsii_odd_length_ascii_padding_and_signed_coords_roundtrip() -> None:
    box = (2, 7, -50, -25, 120, 80)
    raw = _emit_sample_m188("ABC", "CELL1", box)
    rec_map = dict(_scan_gdsii_records(raw))
    assert rec_map[0x0206] == b"ABC\x00"
    assert rec_map[0x0606] == b"CELL1\x00"

    raw_top = _emit_sample_m188("ABC", "chip_top", box)
    with tempfile.NamedTemporaryFile(suffix=".gds", delete=False) as tf:
        tf.write(raw_top)
        gds_path = Path(tf.name)
    try:
        decoded = m188.decode_binary_gdsii_stream(gds_path)
    finally:
        gds_path.unlink(missing_ok=True)

    assert decoded["header_version"] == 600
    assert decoded["lib_name"] == "ABC"
    boundaries = decoded["structures"]["chip_top"]["boundaries"]
    assert len(boundaries) == 1
    b = boundaries[0]
    assert b["layer"] == 2
    assert b["datatype"] == 7
    assert b["xy"] == [(-50, -25), (120, -25), (120, 80), (-50, 80), (-50, -25)]
    assert b["xy"][0] == b["xy"][-1]


def test_gdsii_multi_polygon_layout_and_via_roundtrip() -> None:
    w = m188.BinaryGdsiiWriter("DEMO_LVS", user_unit=1e-3, meters_per_dbu=1e-9)
    w.begin_library()
    w.begin_struct("chip_top")
    w.add_boundary_box(1, 0, 0, 0, 100, 40)
    w.add_boundary_box(2, 0, 60, 0, 160, 40)
    w.add_boundary_box(1, 0, 200, 0, 300, 40)
    w.end_struct()
    raw = w.end_library()

    with tempfile.NamedTemporaryFile(suffix=".gds", delete=False) as tf:
        tf.write(raw)
        gds_path = Path(tf.name)
    try:
        decoded = m188.decode_binary_gdsii_stream(gds_path)
    finally:
        gds_path.unlink(missing_ok=True)

    boundaries = decoded["structures"]["chip_top"]["boundaries"]
    assert len(boundaries) == 3
    assert [(b["layer"], b["xy"][0], b["xy"][2]) for b in boundaries] == [
        (1, (0, 0), (100, 40)),
        (2, (60, 0), (160, 40)),
        (1, (200, 0), (300, 40)),
    ]


def test_gerber_rs274x_roundtrip_parser() -> None:
    gw = m187.GerberWriter("Copper,L1,Top", "Positive")
    gw.fill_rect_region(0.0, 0.0, 10.0, 5.0)
    gw.draw_polyline([(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 0.0)], width_mm=0.25, closed=True)
    gw.flash_pad(2.5, 2.5, "C", 0.8, 0.8)
    gw.flash_pad(5.0, 2.5, "R", 1.2, 0.6)
    rendered = gw.render()

    parsed = _parse_rs274x_gerber(rendered)
    assert parsed["saw_fs"] is True
    assert parsed["saw_mm"] is True
    assert parsed["saw_m02"] is True

    apertures = parsed["apertures"]
    assert isinstance(apertures, dict)
    assert any(v == "C,0.2500" for v in apertures.values())
    assert any(v == "C,0.8000" for v in apertures.values())
    assert any(v == "R,1.2000X0.6000" for v in apertures.values())

    cmds = parsed["commands"]
    assert isinstance(cmds, list)
    assert ("G36",) in cmds and ("G37",) in cmds
    assert ("D02", "0", "0") in cmds
    assert ("D01", "1000000", "0") in cmds
    assert ("D01", "1000000", "1000000") in cmds
    assert ("D03", "2500000", "2500000") in cmds
    assert ("D03", "5000000", "2500000") in cmds
    assert cmds[-1] == ("M02",)


if __name__ == "__main__":
    test_gdsii_m188_and_m189_emit_all_13_core_opcodes_identically()
    test_gdsii_odd_length_ascii_padding_and_signed_coords_roundtrip()
    test_gdsii_multi_polygon_layout_and_via_roundtrip()
    test_gerber_rs274x_roundtrip_parser()
    print("PASS: 4/4 GDSII v6.0 & RS-274X Gerber byte-level round-trip checks")
