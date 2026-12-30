#!/usr/bin/env python3
"""
Independent Calma GDSII v6.0 Binary Spec Validator, SkyWater SKY130 DRC/LVS
Signoff & Multi-Scale (`4 / 16 / 32 / 64` Multi-Pin Nets) Tapeout Benchmark
for `FieldLean.Hardware.Sky130GdsiiCompiler`.

Executes Lean 4.15.0 directly against compiled `Sky130GdsiiCompiler.olean` to:
  1. Synthesize and write raw binary `.gds` files to disk for:
       - `demoSharedColOfficialSky130` (3-net shared-column braided VCG channel),
       - `demoFourNetUnroutedMultiPinSky130` (4-net unrouted multi-pin channel), and
       - Parametric multi-scale unrouted 3-pin two-sided SKY130 channels with
         `N in {4, 16, 32, 64}` nets (`12, 48, 96, 192` boundary pins).
  2. Independently parse every byte of each `.gds` file in Python against the
     Calma GDSII v6.0 record grammar (`HEADER`, `BGNLIB`, `LIBNAME`, IBM System/360
     Excess-64 float `UNITS` -> `(1e-3, 1e-9)`, `BGNSTR`, `STRNAME`, closed 5-pt
     `BOUNDARY` polygons, `PROPATTR 1` / `PROPVALUE`, `ENDEL`, `ENDSTR`, `ENDLIB`).
  3. Independently verify official SkyWater SKY130 PDK mask compliance
     (`met1.drawing = (68, 20)`, `via.drawing = (68, 44)`, `met2.drawing = (69, 20)`),
     per-mask positive-spacing DRC (`>= 140 nm` on M1/M2, `>= 170 nm` on Via),
     `150 nm x 150 nm` via size with `>= 55 nm` 4-sided M1/M2 enclosure, and
     tag-blind geometric connected-component LVS isomorphism against `PROPVALUE`.
  4. Verify `#print axioms` reports zero axioms across all Part 9 end-to-end
     SKY130 GDSII compiler theorems.
"""

from __future__ import annotations

import math
import os
import shutil
import struct
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Set, Tuple

try:
    import pytest
except ImportError:  # pragma: no cover - standalone CLI execution
    pytest = None  # type: ignore[assignment]

REPO_ROOT = Path(os.environ.get("FIELD_LEAN_REPO_ROOT", Path(__file__).resolve().parents[3]))

SKY130_MET1 = (68, 20)
SKY130_VIA1 = (68, 44)
SKY130_MET2 = (69, 20)
OFFICIAL_SKY130_MASKS = {SKY130_MET1, SKY130_VIA1, SKY130_MET2}

PART9_ZERO_AXIOM_THEOREMS = (
    "AxiomaticCircuits.VerifiedFoundry.sGdsUnitsRec_from_verified_real8",
    "AxiomaticCircuits.VerifiedFoundry.sky130OfficialPdkMasks_valid",
    "AxiomaticCircuits.VerifiedFoundry.encodeNetPropHex32_validAscii",
    "AxiomaticCircuits.VerifiedFoundry.encodeNetPropHex32_inj",
    "AxiomaticCircuits.VerifiedFoundry.geomOfficialMaskReachableBlind_eraseNetId",
    "AxiomaticCircuits.VerifiedFoundry.officialPerMaskDrcClear_of_validBoundary",
    "AxiomaticCircuits.VerifiedFoundry.compileVcgChannelToOfficialSky130Gdsii_end_to_end_verified",
    "AxiomaticCircuits.VerifiedFoundry.compileUnroutedMultiPinToOfficialSky130Gdsii_end_to_end_verified",
    "AxiomaticCircuits.VerifiedFoundry.demoFourNetSky130_numTracks_rfl",
    "AxiomaticCircuits.VerifiedFoundry.demoFourNetSky130_rectCount_rfl",
    "AxiomaticCircuits.VerifiedFoundry.demoFourNetSky130_gdsHeader_rfl",
    "AxiomaticCircuits.VerifiedFoundry.demoFourNetUnroutedMultiPinSky130_verified",
    "AxiomaticCircuits.VerifiedFoundry.demoSharedColOfficialSky130_verified",
)


def _find_lean_bin() -> Path | None:
    which_lean = shutil.which("lean")
    if which_lean:
        return Path(which_lean)
    elan_lean = Path(os.environ.get("HOME", "~")).expanduser() / ".elan" / "bin" / "lean"
    return elan_lean if elan_lean.is_file() else None


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    if "LEAN_PATH" not in env:
        candidates = [
            REPO_ROOT / ".lake" / "build" / "lib" / "lean",
            REPO_ROOT / ".lake" / "build" / "lib",
        ]
        existing = [str(p) for p in candidates if p.is_dir()]
        env["LEAN_PATH"] = os.pathsep.join(existing if existing else [str(p) for p in candidates])
    return env


def _require_compiled_sky130_or_skip() -> Path:
    lean_bin = _find_lean_bin()
    search_dirs = [Path(p) for p in _lean_env()["LEAN_PATH"].split(os.pathsep) if p]
    has_olean = any(
        (d / "FieldLean" / "Hardware" / "Sky130GdsiiCompiler.olean").is_file()
        for d in search_dirs
    )
    if lean_bin is None or not has_olean:
        reason = "Lean 4.15.0 or compiled Sky130GdsiiCompiler.olean not present"
        if pytest is not None and os.environ.get("PYTEST_CURRENT_TEST"):
            pytest.skip(reason)
        raise AssertionError(reason)
    return lean_bin


def _run_lean_probe(tmp_dir: Path, lean_src: str) -> subprocess.CompletedProcess[str]:
    lean_bin = _require_compiled_sky130_or_skip()
    probe = tmp_dir / "sky130_probe.lean"
    probe.write_text(lean_src, encoding="utf-8")
    return subprocess.run(
        [str(lean_bin), "-DwarningAsError=true", "--tstack=131072", str(probe)],
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=240,
    )


def decode_ibm_excess64_real8(raw8: bytes) -> float:
    """Decode an 8-byte Calma GDSII IBM System/360 Excess-64 hexadecimal float."""
    assert len(raw8) == 8
    b0 = raw8[0]
    sign = -1.0 if (b0 & 0x80) else 1.0
    exp16 = (b0 & 0x7F) - 64
    mant = 0
    for b in raw8[1:]:
        mant = (mant << 8) | b
    if mant == 0:
        return 0.0
    return sign * (mant / float(1 << 56)) * (16.0 ** exp16)


def decode_strict_gdsii_v6_binary(raw: bytes) -> Dict[str, object]:
    """Independent byte-exact Calma GDSII v6.0 binary parser."""
    assert len(raw) > 0 and len(raw) % 2 == 0, f"GDSII stream must have positive even byte length, got {len(raw)}"
    records: List[Tuple[int, bytes]] = []
    pos = 0
    n = len(raw)
    while pos < n:
        assert pos + 4 <= n, f"Truncated GDSII record header at offset {pos}"
        rec_len, rec_type, data_type = struct.unpack(">HBB", raw[pos : pos + 4])
        assert rec_len >= 4 and rec_len % 2 == 0, f"Illegal GDSII record length {rec_len} at offset {pos}"
        assert pos + rec_len <= n, f"GDSII record overflows EOF at offset {pos}"
        opcode = (rec_type << 8) | data_type
        records.append((opcode, raw[pos + 4 : pos + rec_len]))
        pos += rec_len
    assert pos == n

    def _decode_gds_ascii(payload: bytes) -> str:
        assert len(payload) >= 2 and len(payload) % 2 == 0
        if payload.endswith(b"\x00"):
            payload = payload[:-1]
        assert b"\x00" not in payload, f"Embedded NUL inside GDSII ASCII payload {payload!r}"
        return payload.decode("ascii")

    idx = 0
    assert records[idx] == (0x0002, struct.pack(">h", 600)), f"Bad HEADER: {records[idx]!r}"
    idx += 1
    assert records[idx][0] == 0x0102 and len(records[idx][1]) == 24, "Bad BGNLIB"
    idx += 1
    assert records[idx][0] == 0x0206, "Missing LIBNAME"
    lib_name = _decode_gds_ascii(records[idx][1])
    idx += 1
    assert records[idx][0] == 0x0305 and len(records[idx][1]) == 16, "Bad UNITS"
    user_unit = decode_ibm_excess64_real8(records[idx][1][:8])
    db_unit_m = decode_ibm_excess64_real8(records[idx][1][8:16])
    assert math.isclose(user_unit, 1e-3, rel_tol=1e-12, abs_tol=1e-18), f"Unexpected user_unit={user_unit}"
    assert math.isclose(db_unit_m, 1e-9, rel_tol=1e-12, abs_tol=1e-24), f"Unexpected db_unit_m={db_unit_m}"
    idx += 1

    structures: List[Dict[str, object]] = []
    while idx < len(records) and records[idx][0] == 0x0502:
        assert len(records[idx][1]) == 24, "Bad BGNSTR"
        idx += 1
        assert records[idx][0] == 0x0606, "Missing STRNAME"
        str_name = _decode_gds_ascii(records[idx][1])
        idx += 1
        polys: List[Dict[str, object]] = []
        while idx < len(records) and records[idx][0] == 0x0800:
            assert records[idx][1] == b""
            idx += 1
            assert records[idx][0] == 0x0D02 and len(records[idx][1]) == 2
            (layer,) = struct.unpack(">h", records[idx][1])
            idx += 1
            assert records[idx][0] == 0x0E02 and len(records[idx][1]) == 2
            (datatype,) = struct.unpack(">h", records[idx][1])
            idx += 1
            assert records[idx][0] == 0x1003 and len(records[idx][1]) == 40
            coords = struct.unpack(">10i", records[idx][1])
            pts = [(coords[2 * k], coords[2 * k + 1]) for k in range(5)]
            assert pts[0] == pts[4], f"Unclosed GDSII BOUNDARY contour: {pts}"
            x_lo, y_lo = pts[0]
            x_hi, y_hi = pts[2]
            assert pts == [(x_lo, y_lo), (x_hi, y_lo), (x_hi, y_hi), (x_lo, y_hi), (x_lo, y_lo)], (
                f"Non-orthogonal BOUNDARY contour: {pts}"
            )
            assert 0 <= x_lo < x_hi < (1 << 31) and 0 <= y_lo < y_hi < (1 << 31)
            idx += 1
            assert records[idx][0] == 0x2B02 and len(records[idx][1]) == 2
            (prop_attr,) = struct.unpack(">h", records[idx][1])
            assert prop_attr == 1
            idx += 1
            assert records[idx][0] == 0x2C06
            prop_val = _decode_gds_ascii(records[idx][1])
            assert len(prop_val) == 9 and prop_val.startswith("N")
            idx += 1
            assert records[idx] == (0x1100, b""), "Missing ENDEL"
            idx += 1
            polys.append(
                {
                    "layer": layer,
                    "datatype": datatype,
                    "xLo": x_lo,
                    "yLo": y_lo,
                    "xHi": x_hi,
                    "yHi": y_hi,
                    "propAttr": prop_attr,
                    "propVal": prop_val,
                }
            )
        assert records[idx] == (0x0700, b""), "Missing ENDSTR"
        idx += 1
        structures.append({"name": str_name, "polygons": polys})

    assert idx == len(records) - 1 and records[idx] == (0x0400, b""), "Missing trailing ENDLIB"
    return {
        "lib_name": lib_name,
        "user_unit": user_unit,
        "db_unit_m": db_unit_m,
        "byte_length": len(raw),
        "record_count": len(records),
        "structures": structures,
    }


def _interval_gap_1d(a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> int:
    if a_hi < b_lo:
        return b_lo - a_hi
    if b_hi < a_lo:
        return a_lo - b_hi
    return 0


def _boxes_touch_or_overlap(a: Dict[str, object], b: Dict[str, object]) -> bool:
    return (
        int(a["xLo"]) <= int(b["xHi"])
        and int(b["xLo"]) <= int(a["xHi"])
        and int(a["yLo"]) <= int(b["yHi"])
        and int(b["yLo"]) <= int(a["yHi"])
    )


def _enclosed_by(inner: Dict[str, object], outer: Dict[str, object], margin: int) -> bool:
    return (
        int(outer["xLo"]) + margin <= int(inner["xLo"])
        and int(inner["xHi"]) + margin <= int(outer["xHi"])
        and int(outer["yLo"]) + margin <= int(inner["yLo"])
        and int(inner["yHi"]) + margin <= int(outer["yHi"])
    )


def verify_sky130_drc_enclosure_and_blind_lvs(
    polys: List[Dict[str, object]], expected_net_count: int
) -> None:
    """Independent Python geometric DRC (140/170 nm), 55 nm via enclosure, and tag-blind BFS LVS check."""
    assert len(polys) > 0
    by_mask: Dict[Tuple[int, int], List[Dict[str, object]]] = defaultdict(list)
    for p in polys:
        mask = (int(p["layer"]), int(p["datatype"]))
        assert mask in OFFICIAL_SKY130_MASKS, f"Non-SKY130 mask emitted: {mask}"
        by_mask[mask].append(p)

    # 1. Per-mask positive-spacing SKY130 DRC: 140 nm on met1/met2, 170 nm on via
    mask_rules = [
        (SKY130_MET1, 140),
        (SKY130_MET2, 140),
        (SKY130_VIA1, 170),
    ]
    for mask, min_sp in mask_rules:
        mpolys = by_mask[mask]
        for i in range(len(mpolys)):
            for j in range(i + 1, len(mpolys)):
                a, b = mpolys[i], mpolys[j]
                gx = _interval_gap_1d(int(a["xLo"]), int(a["xHi"]), int(b["xLo"]), int(b["xHi"]))
                gy = _interval_gap_1d(int(a["yLo"]), int(a["yHi"]), int(b["yLo"]), int(b["yHi"]))
                assert max(gx, gy) >= min_sp, (
                    f"SKY130 DRC violation on mask {mask}: gap=({gx}, {gy}) < {min_sp} nm between {a} and {b}"
                )

    # 2. Exact 150x150 nm via cut & 4-sided 55 nm enclosure in both met1 (68,20) and met2 (69,20)
    assert len(by_mask[SKY130_VIA1]) >= expected_net_count
    for vc in by_mask[SKY130_VIA1]:
        assert int(vc["xHi"]) - int(vc["xLo"]) == 150
        assert int(vc["yHi"]) - int(vc["yLo"]) == 150
        assert any(_enclosed_by(vc, m1, 55) for m1 in by_mask[SKY130_MET1]), f"Via {vc} lacks 55 nm M1 enclosure"
        assert any(_enclosed_by(vc, m2, 55) for m2 in by_mask[SKY130_MET2]), f"Via {vc} lacks 55 nm M2 enclosure"

    # 3. Tag-blind geometric flood-fill LVS over (layer, datatype) masks
    n = len(polys)
    adj: List[List[int]] = [[] for _ in range(n)]
    for i in range(n):
        mi = (int(polys[i]["layer"]), int(polys[i]["datatype"]))
        for j in range(i + 1, n):
            if not _boxes_touch_or_overlap(polys[i], polys[j]):
                continue
            mj = (int(polys[j]["layer"]), int(polys[j]["datatype"]))
            if mi == mj or mi == SKY130_VIA1 or mj == SKY130_VIA1:
                adj[i].append(j)
                adj[j].append(i)

    comp_id = [-1] * n
    num_comps = 0
    for i in range(n):
        if comp_id[i] != -1:
            continue
        stack = [i]
        comp_id[i] = num_comps
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if comp_id[v] == -1:
                    comp_id[v] = num_comps
                    stack.append(v)
        num_comps += 1

    distinct_props: Set[str] = {str(p["propVal"]) for p in polys}
    assert num_comps == expected_net_count, f"Expected {expected_net_count} geometric nets, extracted {num_comps}"
    assert len(distinct_props) == expected_net_count

    for i in range(n):
        for j in range(i + 1, n):
            same_geom = comp_id[i] == comp_id[j]
            same_prop = polys[i]["propVal"] == polys[j]["propVal"]
            assert same_geom == same_prop, (
                f"Tag-blind LVS mismatch between poly {i} ({polys[i]['propVal']}) and poly {j} ({polys[j]['propVal']})"
            )


def _build_multiscale_sky130_probe(out_dir: Path) -> str:
    return f"""import FieldLean.Hardware.Sky130GdsiiCompiler

open AxiomaticCircuits.VerifiedFoundry

def mkScaleNetlist (numNets : Nat) : List BoundaryPinNet :=
  (List.range numNets).map (fun k =>
    let baseCol := (k / 4) * 14 + (k % 4)
    {{ netId := 100 + k
      pins  := [ {{ xCol := baseCol,      side := if k % 2 == 0 then .bot else .top }}
               , {{ xCol := baseCol + 4,  side := if k % 2 == 0 then .top else .bot }}
               , {{ xCol := baseCol + 8,  side := if k % 2 == 0 then .bot else .top }} ] }})

def runOneScale (tag : String) (outPath : String) (nets : List BoundaryPinNet) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let out := compileUnroutedMultiPinToOfficialSky130Gdsii
    sky130FullDrcChannelGrid sky130OfficialPdkMasks
    "SKY130_BENCH".toList tag.toList nets
  let rawArr := ByteArray.mk out.gdsBytes.toArray
  let t1 ← IO.monoNanosNow
  let parsed := parseStrictGdsiiUInt8Stream out.gdsBytes
  let rtOk := decide (parsed = some out.gdsLib)
  let t2 ← IO.monoNanosNow
  let validNet := checkUnroutedMultiPinNetlistB nets
  let fitsI32 := checkChannelFitsGdsI32B sky130FullDrcChannelGrid nets.length nets
  IO.FS.writeBinFile outPath rawArr
  let synthUs := (t1 - t0) / 1000
  let parseUs := (t2 - t1) / 1000
  IO.println s!"BENCH_ROW:{{tag}}|{{nets.length}}|{{out.numTracks}}|{{out.officialRects.length}}|{{rawArr.size}}|{{synthUs}}|{{parseUs}}|{{rtOk}}|{{validNet}}|{{fitsI32}}"

#eval show IO Unit from do
  IO.FS.writeBinFile "{out_dir / 'vcg3_sky130.gds'}"
    (ByteArray.mk demoSharedColOfficialSky130.gdsBytes.toArray)
  IO.FS.writeBinFile "{out_dir / 'chan4_demo_sky130.gds'}"
    (ByteArray.mk demoFourNetUnroutedMultiPinSky130.gdsBytes.toArray)
  runOneScale "SKY130_N4"  "{out_dir / 'scale_n4.gds'}"  (mkScaleNetlist 4)
  runOneScale "SKY130_N16" "{out_dir / 'scale_n16.gds'}" (mkScaleNetlist 16)
  runOneScale "SKY130_N32" "{out_dir / 'scale_n32.gds'}" (mkScaleNetlist 32)
  runOneScale "SKY130_N64" "{out_dir / 'scale_n64.gds'}" (mkScaleNetlist 64)
"""


def test_sky130_official_gdsii_binary_drc_lvs_and_multiscale(tmp_path: Path) -> None:
    """Emit real SKY130 .gds files across VCG + 4/16/32/64 multi-pin nets and verify binary GDSII + DRC + LVS."""
    proc = _run_lean_probe(tmp_path, _build_multiscale_sky130_probe(tmp_path))
    assert proc.returncode == 0, f"Lean SKY130 tapeout probe failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"

    # 1. Verify demoSharedColOfficialSky130 (3-net shared-column braided VCG)
    vcg_parsed = decode_strict_gdsii_v6_binary((tmp_path / "vcg3_sky130.gds").read_bytes())
    assert vcg_parsed["lib_name"] == "SKY130_VCG"
    vcg_structs = vcg_parsed["structures"]
    assert isinstance(vcg_structs, list) and len(vcg_structs) == 1
    assert vcg_structs[0]["name"] == "VCG3"
    verify_sky130_drc_enclosure_and_blind_lvs(vcg_structs[0]["polygons"], expected_net_count=3)

    # 2. Verify demoFourNetUnroutedMultiPinSky130 (4-net unrouted witness -> 2 tracks, 22 polygons)
    c4_parsed = decode_strict_gdsii_v6_binary((tmp_path / "chan4_demo_sky130.gds").read_bytes())
    assert c4_parsed["lib_name"] == "SKY130_CHAN"
    c4_structs = c4_parsed["structures"]
    assert isinstance(c4_structs, list) and len(c4_structs) == 1
    assert c4_structs[0]["name"] == "CHAN4"
    assert len(c4_structs[0]["polygons"]) == 22
    verify_sky130_drc_enclosure_and_blind_lvs(c4_structs[0]["polygons"], expected_net_count=4)

    # 3. Verify 4, 16, 32, and 64 3-pin multi-scale channels (each group of 4 nets has clique density 4!)
    bench_rows: Dict[int, Dict[str, object]] = {}
    for line in proc.stdout.splitlines():
        if line.startswith("BENCH_ROW:"):
            parts = line[len("BENCH_ROW:") :].split("|")
            assert len(parts) == 10, f"Malformed BENCH_ROW: {line}"
            row = {
                "tag": parts[0],
                "nets": int(parts[1]),
                "tracks": int(parts[2]),
                "rects": int(parts[3]),
                "bytes": int(parts[4]),
                "synth_us": int(parts[5]),
                "parse_us": int(parts[6]),
                "rt_ok": parts[7] == "true",
                "valid_net": parts[8] == "true",
                "fits_i32": parts[9] == "true",
            }
            bench_rows[int(row["nets"])] = row

    assert set(bench_rows.keys()) == {4, 16, 32, 64}
    for n_nets in (4, 16, 32, 64):
        row = bench_rows[n_nets]
        assert row["rt_ok"] is True
        assert row["valid_net"] is True
        assert row["fits_i32"] is True
        # Clique density of 4 staggered 3-pin spans [0,8],[1,9],[2,10],[3,11] repeated across groups is 4!
        assert row["tracks"] == 4, f"Expected clique-optimal 4 tracks for N={n_nets}, got {row['tracks']}"
        assert row["rects"] == 7 * n_nets
        gds_bytes = (tmp_path / f"scale_n{n_nets}.gds").read_bytes()
        assert len(gds_bytes) == int(row["bytes"])
        parsed = decode_strict_gdsii_v6_binary(gds_bytes)
        structs = parsed["structures"]
        assert isinstance(structs, list) and len(structs) == 1
        verify_sky130_drc_enclosure_and_blind_lvs(structs[0]["polygons"], expected_net_count=n_nets)


def test_sky130_part9_end_to_end_theorems_zero_axioms(tmp_path: Path) -> None:
    """Confirm every Part 9 end-to-end SKY130 GDSII theorem in Sky130GdsiiCompiler.lean uses 0 axioms."""
    lines = ["import FieldLean.Hardware.Sky130GdsiiCompiler", ""]
    for sym in PART9_ZERO_AXIOM_THEOREMS:
        lines.append(f"#print axioms {sym}")
    proc = _run_lean_probe(tmp_path, "\n".join(lines) + "\n")
    assert proc.returncode == 0, f"Part 9 axiom audit failed:\n{proc.stderr}"
    for sym in PART9_ZERO_AXIOM_THEOREMS:
        expected = f"'{sym}' does not depend on any axioms"
        assert expected in proc.stdout, f"Axiom leak or missing output for {sym}:\n{proc.stdout}"


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        tmp_path = Path(td)
        proc = _run_lean_probe(tmp_path, _build_multiscale_sky130_probe(tmp_path))
        if proc.returncode != 0:
            raise AssertionError(f"Probe failed:\n{proc.stdout}\n{proc.stderr}")
        print(proc.stdout.strip())
        test_sky130_official_gdsii_binary_drc_lvs_and_multiscale(tmp_path)
        test_sky130_part9_end_to_end_theorems_zero_axioms(tmp_path)
    print("OK: Independent Calma GDSII v6.0 spec + SKY130 140/170 nm DRC + 55 nm enclosure + blind LVS + 4..64 net scale check PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
