#!/usr/bin/env python3
"""
End-to-End External CAM (9-Layer Gerber X2 Polygon LVS, Board-Edge Copper Keepout,
3x SMEMA Non-Collinear Optical Fiducials, FR-4 Drill-Web & Annular-Ring DFM,
Manhattan Zero-Acid-Trap Guard, Explicit-Decimal Excellon, Ready-to-Upload
JLCPCB_GERBER_DRILL.zip, Input-Catalog Turnkey Cost/Component Optimization) &
Multi-Corner / Dynamic Load-Step Post-Layout `ngspice` Bench Verification Suite
for the FieldLean Zero-Axiom Requirement-to-Turnkey-PCBA Compiler (`field_lean_pcba_fab`).
"""

from __future__ import annotations

import csv
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path
from typing import Any

try:
    import pytest  # type: ignore
except ImportError:
    class _SkipTest(Exception):
        pass

    class _PytestShim:
        SkipException = _SkipTest

        @staticmethod
        def skip(msg: str = "") -> None:
            raise _SkipTest(msg)

    pytest = _PytestShim()  # type: ignore

REPO_ROOT = Path(__file__).resolve().parents[3]

EXPECTED_9_GERBERS = (
    "F_Cu.gtl",
    "B_Cu.gbl",
    "F_Mask.gts",
    "B_Mask.gbs",
    "F_Paste.gtp",
    "B_Paste.gbp",
    "F_SilkS.gto",
    "B_SilkS.gbo",
    "Edge_Cuts.gko",
)

EXPECTED_JLCPCB_ZIP_FILES = (
    *EXPECTED_9_GERBERS,
    "drill.drl",
)

EXPECTED_13_FILES = (
    *EXPECTED_JLCPCB_ZIP_FILES,
    "BOM_JLCPCB.csv",
    "CPL_JLCPCB.csv",
    "board_post_layout.cir",
)

BASE_7_PRESETS = (
    "ldo_3v3",
    "buck_5v",
    "buck_5v_tight",
    "twin_t_notch",
    "bridged_t_rf",
    "powered_sallen_key",
    "digital_timer_io",
)

COMPLEX_3_PRESETS = (
    "complex_dual_rail_daq",
    "complex_cascaded_notch_afe",
    "complex_dual_channel_pwm",
)

ALL_PRESETS = (
    *BASE_7_PRESETS,
    *COMPLEX_3_PRESETS,
)

MULTI_CORNER_STRESS_PRESETS = (
    "ldo_3v3",
    "buck_5v",
    "complex_dual_rail_daq",
    "complex_cascaded_notch_afe",
    "complex_dual_channel_pwm",
)

ADD_RE = re.compile(r"^%ADD(\d+)([CR]),([0-9.]+)(?:X([0-9.]+))?\*%$")
XY_CMD_RE = re.compile(r"^X(-?\d+)Y(-?\d+)D0([123])\*$")
DRILL_TOOL_DEF_RE = re.compile(r"^T(\d+)C([0-9]+\.[0-9]+)$")
DRILL_HIT_RE = re.compile(r"^X(-?[0-9]+\.[0-9]+)Y(-?[0-9]+\.[0-9]+)$")
MEAS_LINE_RE = re.compile(r"^(MEAS_[A-Z0-9_]+)=([-+0-9.eE]+)$")


def _find_elan_tool(tool_name: str) -> Path | None:
    found = shutil.which(tool_name)
    if found:
        return Path(found)
    elan_cand = Path.home() / ".elan" / "bin" / tool_name
    return elan_cand if elan_cand.is_file() else None


def _fab_subprocess_env() -> dict[str, str]:
    """Build subprocess environment ensuring `~/.elan/bin` (`lean`/`lake`) and `LEAN_PATH` are available."""
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur_path = env.get("PATH", "")
        path_parts = cur_path.split(os.pathsep) if cur_path else []
        if str(elan_bin) not in path_parts:
            env["PATH"] = os.pathsep.join([str(elan_bin), *path_parts])
    if "LEAN_PATH" not in env:
        lib_candidates = [
            REPO_ROOT / ".lake" / "build" / "lib" / "lean",
            REPO_ROOT / ".lake" / "build" / "lib",
        ]
        existing = [str(p) for p in lib_candidates if p.is_dir()]
        if existing:
            env["LEAN_PATH"] = os.pathsep.join(existing)
    return env


def _boxes_disjoint(
    a: tuple[float, float, float, float],
    b: tuple[float, float, float, float],
    eps: float = 1e-6,
) -> bool:
    return (a[2] < b[0] - eps) or (b[2] < a[0] - eps) or (a[3] < b[1] - eps) or (b[3] < a[1] - eps)


def _box_contained(
    inner: tuple[float, float, float, float],
    outer: tuple[float, float, float, float],
    eps: float = 1e-6,
) -> bool:
    return (
        outer[0] - eps <= inner[0]
        and inner[2] <= outer[2] + eps
        and outer[1] - eps <= inner[1]
        and inner[3] <= outer[3] + eps
    )


def load_verified_jlcpcb_catalog_from_lean() -> dict[str, dict[str, Any]]:
    """Parse `verifiedJlcpcbCatalog` SKUs and default micro-USD pricing from `TurnkeyPcbaCatalog.lean`."""
    cat_path = REPO_ROOT / "FieldLean" / "Hardware" / "TurnkeyPcbaCatalog.lean"
    assert cat_path.is_file(), f"Missing catalog source: {cat_path}"
    cat_txt = cat_path.read_text(encoding="utf-8")

    catalog: dict[str, dict[str, Any]] = {}
    for m in re.finditer(
        r'mkBasicR0603\s+(\d+)\s+"([^"]+)"\s+"(C\d+)"\s+"([^"]+)"\s+\d+(?:\s+(\d+))?',
        cat_txt,
    ):
        idx = int(m.group(1))
        mpn = m.group(2)
        lcsc = m.group(3)
        unit_uusd = int(m.group(5)) if m.group(5) is not None else 1800
        catalog[lcsc] = {
            "sku_index": idx,
            "mpn": mpn,
            "lcsc": lcsc,
            "unit_micro_usd": unit_uusd,
            "feeder_micro_usd": 0,
            "is_smd": True,
        }

    for m in re.finditer(
        r'mkExtPrecR0603\s+(\d+)\s+"([^"]+)"\s+"(C\d+)"\s+"([^"]+)"\s+\d+(?:\s+(\d+))?',
        cat_txt,
    ):
        idx = int(m.group(1))
        mpn = m.group(2)
        lcsc = m.group(3)
        unit_uusd = int(m.group(5)) if m.group(5) is not None else 14000
        catalog[lcsc] = {
            "sku_index": idx,
            "mpn": mpn,
            "lcsc": lcsc,
            "unit_micro_usd": unit_uusd,
            "feeder_micro_usd": 3000000,
            "is_smd": True,
        }

    rec_re = re.compile(
        r"\{\s*skuIndex\s*:=\s*(\d+)\s*,\s*mpn\s*:=\s*\"([^\"]+)\".*?"
        r"lcscPart\s*:=\s*\"(C\d+)\".*?"
        r"unitMicroUsd\s*:=\s*(\d+)\s*,\s*feederMicroUsd\s*:=\s*(\d+).*?"
        r"footprint\s*:=\s*([A-Za-z0-9_]+(?:\s+\"[^\"]+\")?)",
        flags=re.DOTALL,
    )
    for m in rec_re.finditer(cat_txt):
        idx = int(m.group(1))
        mpn = m.group(2)
        lcsc = m.group(3)
        unit_uusd = int(m.group(4))
        feeder_uusd = int(m.group(5))
        fp_expr = m.group(6)
        is_smd = not ("fpTerm" in fp_expr or "fpHdr" in fp_expr or "fpMount" in fp_expr)
        catalog[lcsc] = {
            "sku_index": idx,
            "mpn": mpn,
            "lcsc": lcsc,
            "unit_micro_usd": unit_uusd,
            "feeder_micro_usd": feeder_uusd,
            "is_smd": is_smd,
        }

    assert len(catalog) >= 39, f"Expected >= 39 catalog SKUs in TurnkeyPcbaCatalog.lean, parsed {len(catalog)}"
    return catalog


def parse_rs274x_layer(path: Path) -> dict[str, Any]:
    """Independently parse an RS-274X / Gerber X2 file into apertures, flashes, draws, and polar regions."""
    lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert any(ln == "%FSLAX46Y46*%" for ln in lines), f"{path.name}: missing %FSLAX46Y46*%"
    assert any(ln == "%MOMM*%" for ln in lines), f"{path.name}: missing %MOMM*%"
    assert any(ln.startswith("%TF.FileFunction,") for ln in lines), f"{path.name}: missing Gerber X2 %TF.FileFunction"
    assert lines[-1] == "M02*", f"{path.name}: missing M02* EOF marker"

    apertures: dict[int, tuple[str, float, float]] = {}
    flashes: list[tuple[float, float, float, float, str]] = []
    flash_details: list[tuple[float, float, float, float, str, str]] = []
    draws: list[tuple[float, float, float, float, float, str]] = []
    regions: list[tuple[str, tuple[float, float, float, float]]] = []

    polarity = "DARK"
    cur_d: int | None = None
    cur_x = 0.0
    cur_y = 0.0
    in_region = False
    reg_pts: list[tuple[float, float]] = []

    for ln in lines:
        if ln == "%LPD*%":
            polarity = "DARK"
            continue
        if ln == "%LPC*%":
            polarity = "CLEAR"
            continue
        if ln == "G36*":
            in_region = True
            reg_pts = []
            continue
        if ln == "G37*":
            assert in_region and len(reg_pts) >= 5, f"{path.name}: malformed G36/G37 polygon ({len(reg_pts)} pts)"
            assert reg_pts[0] == reg_pts[-1], f"{path.name}: unclosed G36/G37 polygon {reg_pts}"
            xs = [p[0] for p in reg_pts]
            ys = [p[1] for p in reg_pts]
            regions.append((polarity, (min(xs), min(ys), max(xs), max(ys))))
            in_region = False
            continue
        m_add = ADD_RE.match(ln)
        if m_add:
            code = int(m_add.group(1))
            kind = m_add.group(2)
            w_mm = float(m_add.group(3))
            h_mm = float(m_add.group(4)) if m_add.group(4) is not None else w_mm
            assert code >= 10, f"{path.name}: invalid D-code {code} < 10"
            assert 0.10 <= w_mm <= 6.50 and 0.10 <= h_mm <= 6.50, (
                f"{path.name}: out-of-scale aperture {ln} ({w_mm}x{h_mm} mm — unit bug!)"
            )
            apertures[code] = (kind, w_mm, h_mm)
            continue
        if re.match(r"^D(\d+)\*$", ln):
            code = int(ln[1:-1])
            if code >= 10:
                assert code in apertures, f"{path.name}: undefined aperture D{code}"
                cur_d = code
            continue
        m_xy = XY_CMD_RE.match(ln)
        if m_xy:
            # %FSLAX46Y46*% in %MOMM*% -> 1 unit = 1e-6 mm
            x_mm = int(m_xy.group(1)) * 1e-6
            y_mm = int(m_xy.group(2)) * 1e-6
            op = m_xy.group(3)
            if in_region:
                reg_pts.append((x_mm, y_mm))
            elif op == "2":
                cur_x, cur_y = x_mm, y_mm
            elif op == "1":
                assert cur_d is not None, f"{path.name}: D01 draw before aperture selection"
                _, w_mm, _ = apertures[cur_d]
                draws.append((cur_x, cur_y, x_mm, y_mm, w_mm, polarity))
                cur_x, cur_y = x_mm, y_mm
            elif op == "3":
                assert cur_d is not None, f"{path.name}: D03 flash before aperture selection"
                kind, w_mm, h_mm = apertures[cur_d]
                flashes.append((x_mm - w_mm / 2.0, y_mm - h_mm / 2.0, x_mm + w_mm / 2.0, y_mm + h_mm / 2.0, polarity))
                flash_details.append((x_mm, y_mm, w_mm, h_mm, kind, polarity))
                cur_x, cur_y = x_mm, y_mm

    return {
        "apertures": apertures,
        "flashes": flashes,
        "flash_details": flash_details,
        "draws": draws,
        "regions": regions,
    }


def parse_excellon_drill(path: Path) -> tuple[dict[str, float], list[tuple[str, float, float]]]:
    """Independently parse an explicit-decimal METRIC Excellon2 drill file."""
    lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert lines[0] == "M48", f"{path.name}: missing M48 header"
    assert any(ln.startswith("METRIC") for ln in lines), f"{path.name}: missing METRIC unit header"
    assert lines[-1] == "M30", f"{path.name}: missing M30 EOF"

    tools: dict[str, float] = {}
    hits: list[tuple[str, float, float]] = []
    cur_tool: str | None = None
    in_header = True

    for ln in lines[1:]:
        if ln.startswith(";"):
            continue
        if ln == "%":
            in_header = False
            continue
        if in_header:
            mt = DRILL_TOOL_DEF_RE.match(ln)
            if mt:
                tname = f"T{int(mt.group(1)):02d}"
                dia_mm = float(mt.group(2))
                assert 0.25 <= dia_mm <= 3.50, f"{path.name}: suspect drill diameter {dia_mm} mm"
                tools[tname] = dia_mm
        else:
            if re.match(r"^T\d+$", ln):
                tnum = int(ln[1:])
                cur_tool = None if tnum == 0 else f"T{tnum:02d}"
                if cur_tool is not None:
                    assert cur_tool in tools, f"{path.name}: drill uses undefined tool {cur_tool}"
                continue
            mh = DRILL_HIT_RE.match(ln)
            if mh:
                assert cur_tool is not None, f"{path.name}: coordinate hit before tool selection"
                hits.append((cur_tool, float(mh.group(1)), float(mh.group(2))))

    assert len(tools) >= 2 and len(hits) >= 6, f"{path.name}: too few tools/hits ({len(tools)}, {len(hits)})"
    return tools, hits


def verify_jlcpcb_gerber_drill_zip(board_dir: Path, preset: str) -> None:
    """Verify `JLCPCB_GERBER_DRILL.zip` contains strictly the 9 Gerber X2 layers + `drill.drl` with valid headers."""
    zip_path = board_dir / "JLCPCB_GERBER_DRILL.zip"
    assert zip_path.is_file() and zip_path.stat().st_size > 0, (
        f"{preset}: missing or empty JLCPCB_GERBER_DRILL.zip in {board_dir}"
    )
    assert zipfile.is_zipfile(zip_path), f"{preset}: {zip_path} is not a valid ZIP archive"

    with zipfile.ZipFile(zip_path, "r") as zf:
        bad_member = zf.testzip()
        assert bad_member is None, f"{preset}: corrupted ZIP CRC-32 on member {bad_member}"
        file_infos = [info for info in zf.infolist() if not info.is_dir()]
        assert len(file_infos) == len(EXPECTED_JLCPCB_ZIP_FILES), (
            f"{preset}: JLCPCB_GERBER_DRILL.zip expected {len(EXPECTED_JLCPCB_ZIP_FILES)} files, "
            f"got {len(file_infos)}: {[i.filename for i in file_infos]}"
        )
        basenames: list[str] = []
        for info in file_infos:
            assert not info.filename.startswith("/") and ".." not in Path(info.filename).parts, (
                f"{preset}: unsafe path '{info.filename}' inside JLCPCB_GERBER_DRILL.zip"
            )
            bname = Path(info.filename).name
            basenames.append(bname)
            payload = zf.read(info.filename).decode("utf-8")
            disk_text = (board_dir / bname).read_text(encoding="utf-8")
            assert payload == disk_text, f"{preset}: ZIP member {bname} diverges from on-disk {bname}"
            non_empty = [ln.strip() for ln in payload.splitlines() if ln.strip()]
            if bname == "drill.drl":
                assert non_empty[0] == "M48" and any(ln.startswith("METRIC") for ln in non_empty) and non_empty[-1] == "M30", (
                    f"{preset}: invalid Excellon headers inside ZIP drill.drl"
                )
            else:
                assert (
                    "%FSLAX46Y46*%" in non_empty
                    and "%MOMM*%" in non_empty
                    and any(ln.startswith("%TF.FileFunction,") for ln in non_empty)
                    and non_empty[-1] == "M02*"
                ), f"{preset}: invalid Gerber X2 headers inside ZIP {bname}"

        assert len(set(basenames)) == len(EXPECTED_JLCPCB_ZIP_FILES), (
            f"{preset}: duplicate member basenames in JLCPCB_GERBER_DRILL.zip: {basenames}"
        )
        assert set(basenames) == set(EXPECTED_JLCPCB_ZIP_FILES), (
            f"{preset}: JLCPCB_GERBER_DRILL.zip member mismatch: {sorted(basenames)} vs {sorted(EXPECTED_JLCPCB_ZIP_FILES)}"
        )


def verify_single_board_cam_and_spice(
    board_dir: Path,
    preset: str,
    ngspice_bin: str | None,
    input_catalog: dict[str, dict[str, Any]] | None = None,
    require_jlcpcb_zip: bool = False,
) -> dict[str, Any]:
    """Perform full independent CAM/DFM/DFA geometry, antipad LVS, BOM/CPL cost, and ngspice verification on one board."""
    for fname in (*EXPECTED_13_FILES, "signoff_certificate.json"):
        fpath = board_dir / fname
        assert fpath.is_file() and fpath.stat().st_size > 0, f"{preset}: missing or empty {fname}"

    if require_jlcpcb_zip or (board_dir / "JLCPCB_GERBER_DRILL.zip").is_file():
        verify_jlcpcb_gerber_drill_zip(board_dir, preset)

    cert = json.loads((board_dir / "signoff_certificate.json").read_text(encoding="utf-8"))
    assert cert["zero_axiom_verified"] is True
    assert cert["drc_and_tag_blind_3d_lvs_clean"] is True
    w_mm = float(cert["board_width_mm"])
    h_mm = float(cert["board_height_mm"])
    # Compact 2D JLCPCB standard <= 100 x 100 mm tier guard across ALL boards!
    assert 35.0 <= w_mm <= 100.0 and 25.0 <= h_mm <= 100.0, (
        f"{preset}: board dimensions {w_mm}x{h_mm} mm exceed JLCPCB <=100x100mm compact 2D tier!"
    )

    # 1. Parse all 9 RS-274X / Gerber X2 files
    g_fcu = parse_rs274x_layer(board_dir / "F_Cu.gtl")
    g_bcu = parse_rs274x_layer(board_dir / "B_Cu.gbl")
    g_fmask = parse_rs274x_layer(board_dir / "F_Mask.gts")
    _g_bmask = parse_rs274x_layer(board_dir / "B_Mask.gbs")
    g_fpaste = parse_rs274x_layer(board_dir / "F_Paste.gtp")
    g_bpaste = parse_rs274x_layer(board_dir / "B_Paste.gbp")
    g_fsilk = parse_rs274x_layer(board_dir / "F_SilkS.gto")
    _g_bsilk = parse_rs274x_layer(board_dir / "B_SilkS.gbo")
    g_edge = parse_rs274x_layer(board_dir / "Edge_Cuts.gko")

    # Edge_Cuts closed 4-segment outline check
    assert len(g_edge["draws"]) == 4, f"{preset}: Edge_Cuts must have 4 segments"
    assert math.isclose(g_edge["draws"][0][0], 0.0, abs_tol=1e-4)
    assert math.isclose(g_edge["draws"][0][1], 0.0, abs_tol=1e-4)
    assert math.isclose(g_edge["draws"][1][2], w_mm, abs_tol=1e-2)
    assert math.isclose(g_edge["draws"][1][3], h_mm, abs_tol=1e-2)
    assert math.isclose(g_edge["draws"][3][2], 0.0, abs_tol=1e-4)
    assert math.isclose(g_edge["draws"][3][3], 0.0, abs_tol=1e-4)

    # 1B. JLCPCB / IPC-2221B Board-Edge Copper Keepout (>= 1.00 mm; strict [0.95, W-0.95] x [0.95, H-0.95] guard)
    edge_keepout_box = (0.95, 0.95, w_mm - 0.95, h_mm - 0.95)
    for layer_name, g_cu in (("F_Cu.gtl", g_fcu), ("B_Cu.gbl", g_bcu)):
        for x1, y1, x2, y2, pol in g_cu["flashes"]:
            if pol == "DARK":
                assert _box_contained((x1, y1, x2, y2), edge_keepout_box, eps=1e-4), (
                    f"{preset}: {layer_name} flash {(x1, y1, x2, y2)} breaches >=1.0mm board-edge keepout {edge_keepout_box}!"
                )
        for x1, y1, x2, y2, w_tr, pol in g_cu["draws"]:
            if pol == "DARK":
                r_tr = w_tr / 2.0
                tr_box = (min(x1, x2) - r_tr, min(y1, y2) - r_tr, max(x1, x2) + r_tr, max(y1, y2) + r_tr)
                assert _box_contained(tr_box, edge_keepout_box, eps=1e-4), (
                    f"{preset}: {layer_name} trace {tr_box} breaches >=1.0mm board-edge keepout {edge_keepout_box}!"
                )
        for pol, reg_box in g_cu["regions"]:
            if pol == "DARK":
                assert _box_contained(reg_box, edge_keepout_box, eps=1e-4), (
                    f"{preset}: {layer_name} DARK copper pour {reg_box} breaches >=1.0mm board-edge keepout {edge_keepout_box}!"
                )

    # 1C. Zero Acute-Angle Acid Traps & JLCPCB Minimum Copper Feature Guard (>= 0.250 mm = ~2x 0.127 mm min)
    for layer_name, g_cu in (("F_Cu.gtl", g_fcu), ("B_Cu.gbl", g_bcu)):
        for x1, y1, x2, y2, w_tr, pol in g_cu["draws"]:
            assert pol == "DARK", f"{preset}: unexpected non-DARK copper draw on {layer_name}"
            is_vert = abs(x1 - x2) < 1e-5
            is_horiz = abs(y1 - y2) < 1e-5
            assert is_vert or is_horiz, (
                f"{preset}: non-Manhattan acute/diagonal draw ({x1},{y1})->({x2},{y2}) on {layer_name} risks acid traps!"
            )
            seg_len_mm = math.hypot(x2 - x1, y2 - y1)
            assert seg_len_mm > 0.10, (
                f"{preset}: degenerate sliver copper draw ({seg_len_mm:.4f} mm <= 0.10 mm) on {layer_name}!"
            )
            assert w_tr >= 0.249, (
                f"{preset}: {layer_name} trace width {w_tr:.4f} mm < 0.250 mm (< 2x JLCPCB 0.127 mm fab limit)!"
            )

    # 2. Independent 2D Polygon Antipad Isolation Check on B_Cu.gbl!
    assert len(g_bcu["regions"]) >= 2, f"{preset}: B_Cu.gbl missing GND pour + %LPC*% antipad regions"
    assert g_bcu["regions"][0][0] == "DARK", f"{preset}: first B_Cu region must be %LPD*% GND pour"
    clear_antipads = [bx for pol, bx in g_bcu["regions"][1:] if pol == "CLEAR"]
    assert len(clear_antipads) == cert["antipad_cutout_count"] and len(clear_antipads) > 0
    for x1, y1, x2, y2, w_tr, pol in g_bcu["draws"]:
        assert pol == "DARK"
        r = w_tr / 2.0
        tr_box = (min(x1, x2) - r, min(y1, y2) - r, max(x1, x2) + r, max(y1, y2) + r)
        assert any(_box_contained(tr_box, ap) for ap in clear_antipads), (
            f"{preset}: B_Cu signal/power trunk {tr_box} is NOT enclosed in any %LPC*% antipad — GND plane short!"
        )

    # 3. Stencil Paste (IPC-7525 Reduction) & Tented Via Checks
    assert len(g_fpaste["flashes"]) > 0 and len(g_bpaste["flashes"]) == 0
    assert len(g_fpaste["flashes"]) < len(g_fcu["flashes"]), f"{preset}: F_Paste must exclude vias, THT pads & fiducials!"
    assert len(g_fmask["flashes"]) < len(g_fcu["flashes"]), f"{preset}: vias must be tented (excluded from F_Mask)!"
    for pcx, pcy, ppw, pph, _pkind, _ppol in g_fpaste["flash_details"]:
        cu_matches = [
            (cw, ch)
            for (ccx, ccy, cw, ch, _ck, cpol) in g_fcu["flash_details"]
            if cpol == "DARK" and math.isclose(ccx, pcx, abs_tol=1e-3) and math.isclose(ccy, pcy, abs_tol=1e-3)
        ]
        assert cu_matches, f"{preset}: F_Paste flash at ({pcx:.3f},{pcy:.3f}) has no matching F_Cu pad!"
        cu_w, cu_h = max(cu_matches, key=lambda wh: wh[0] * wh[1])
        area_ratio = (ppw * pph) / (cu_w * cu_h)
        assert area_ratio <= 0.925, (
            f"{preset}: IPC-7525 stencil paste aperture ({ppw:.3f}x{pph:.3f}) not reduced vs F_Cu ({cu_w:.3f}x{cu_h:.3f}), ratio={area_ratio:.3f}!"
        )
        if min(cu_w, cu_h) <= 0.701 or max(cu_w, cu_h) >= 2.799:
            assert area_ratio <= 0.750, (
                f"{preset}: IPC-7525 fine-pitch/thermal pad ({cu_w:.3f}x{cu_h:.3f}) paste area ratio {area_ratio:.3f} > 0.75!"
            )

    # 4. 100% Top & Bottom Silkscreen DRC Check (inside board, +75 um pad clearance, X-mirrored B_SilkS!)
    board_box = (0.0, 0.0, w_mm, h_mm)
    top_pad_mask_boxes = [
        (mx1 - 0.024, my1 - 0.024, mx2 + 0.024, my2 + 0.024)
        for mx1, my1, mx2, my2, _ in g_fmask["flashes"]
        if (mx2 - mx1) < 3.30 or (my2 - my1) < 3.30
    ]
    smd_boxes = [(x1 - 0.05, y1 - 0.05, x2 + 0.05, y2 + 0.05) for x1, y1, x2, y2, _ in g_fpaste["flashes"]]
    assert len(g_fsilk["draws"]) >= 20, f"{preset}: F_SilkS.gto missing vector RefDes/outline strokes!"
    for x1, y1, x2, y2, w_s, _ in g_fsilk["draws"]:
        r = w_s / 2.0
        sbox = (min(x1, x2) - r, min(y1, y2) - r, max(x1, x2) + r, max(y1, y2) + r)
        assert _box_contained(sbox, board_box, eps=1e-3), (
            f"{preset}: F_SilkS.gto stroke {sbox} extends outside board outline {board_box}!"
        )
        for pbox in top_pad_mask_boxes:
            assert _boxes_disjoint(sbox, pbox, eps=1e-4), (
                f"{preset}: F_SilkS.gto stroke {sbox} breaches +75 um clearance of F_Mask pad opening {pbox}!"
            )

    assert len(_g_bsilk["draws"]) >= 12, f"{preset}: B_SilkS.gbo missing X-mirrored bottom silkscreen legend!"
    bsilk_safe_box = (2.0, 2.0, w_mm - 2.0, h_mm - 2.0)
    bsilk_xs: list[float] = []
    for x1, y1, x2, y2, w_s, _ in _g_bsilk["draws"]:
        r = w_s / 2.0
        sbox = (min(x1, x2) - r, min(y1, y2) - r, max(x1, x2) + r, max(y1, y2) + r)
        bsilk_xs.extend([x1, x2])
        assert _box_contained(sbox, bsilk_safe_box, eps=1e-3), (
            f"{preset}: B_SilkS.gbo stroke {sbox} breaches >=2.0mm safe edge margin {bsilk_safe_box}!"
        )
        for bmbox in _g_bmask["flashes"]:
            assert _boxes_disjoint(sbox, (bmbox[0], bmbox[1], bmbox[2], bmbox[3]), eps=1e-4), (
                f"{preset}: B_SilkS.gbo stroke {sbox} overlaps B_Mask opening {bmbox}!"
            )
    # Confirm X-mirroring of "FIELDLEAN" (first letter 'F' sits on the rightmost side, not leftmost!)
    max_bx = max(bsilk_xs)
    rightmost_vertical_spines = [
        (x1, y1, x2, y2)
        for (x1, y1, x2, y2, _w, _p) in _g_bsilk["draws"]
        if abs(x1 - x2) < 1e-4 and abs(x1 - max_bx) < 0.05 and abs(y2 - y1) > 0.45
    ]
    assert rightmost_vertical_spines, (
        f"{preset}: B_SilkS.gbo 'FIELDLEAN' legend is not X-mirrored (missing rightmost 'F' vertical spine at x={max_bx:.3f}mm)!"
    )

    # 5. Excellon Drill Check: 4x M3 mounting holes + ZERO SMD pad drills + FR-4 Web & Annular Ring DFM!
    tools, hits = parse_excellon_drill(board_dir / "drill.drl")
    assert len(hits) == cert["excellon_drill_count"]
    m3_hits = [(x, y) for t, x, y in hits if math.isclose(tools[t], 3.200, abs_tol=1e-3)]
    assert len(m3_hits) == 4, f"{preset}: expected 4x 3.2mm M3 mounting holes, got {len(m3_hits)}"
    for t, hx, hy in hits:
        r = tools[t] / 2.0
        dbox = (hx - r, hy - r, hx + r, hy + r)
        for smd_bx in smd_boxes:
            assert _boxes_disjoint(dbox, smd_bx), (
                f"{preset}: Excellon drill {t} at ({hx},{hy}) pierces SMD pad {smd_bx}!"
            )

    # 5B. FR-4 Drill-to-Drill Web Integrity (>= 0.50 mm edge-to-edge across all hole pairs)
    for i in range(len(hits)):
        ti, xi, yi = hits[i]
        ri = tools[ti] / 2.0
        for j in range(i + 1, len(hits)):
            tj, xj, yj = hits[j]
            rj = tools[tj] / 2.0
            web_mm = math.hypot(xi - xj, yi - yj) - (ri + rj)
            assert web_mm >= 0.499, (
                f"{preset}: FR-4 drill web breach ({web_mm:.4f} mm < 0.50 mm) between "
                f"{hits[i]} (dia={tools[ti]}mm) and {hits[j]} (dia={tools[tj]}mm)!"
            )

    # 5C. Plated Drill Annular Ring Check on BOTH F_Cu.gtl and B_Cu.gbl (>= 0.15 mm vias, >= 0.35 mm THT)
    for t, hx, hy in hits:
        dia_mm = tools[t]
        if dia_mm >= 3.0:
            # 3.200 mm NPTH mechanical M3 mounting hole
            continue
        min_ring_req = 0.349 if dia_mm >= 0.55 else 0.149
        for layer_name, g_cu in (("F_Cu.gtl", g_fcu), ("B_Cu.gbl", g_bcu)):
            matching_pads = [
                (pw, ph)
                for (cx, cy, pw, ph, _kind, pol) in g_cu["flash_details"]
                if pol == "DARK" and math.isclose(cx, hx, abs_tol=1e-3) and math.isclose(cy, hy, abs_tol=1e-3)
            ]
            assert matching_pads, (
                f"{preset}: plated drill {t} (dia={dia_mm:.3f}mm) at ({hx:.3f},{hy:.3f}) "
                f"missing enclosing copper pad flash on {layer_name}!"
            )
            best_ring = max((min(pw, ph) - dia_mm) / 2.0 for pw, ph in matching_pads)
            assert best_ring >= min_ring_req, (
                f"{preset}: insufficient annular ring {best_ring:.4f} mm < {min_ring_req:.3f} mm "
                f"for plated drill {t} (dia={dia_mm:.3f}mm) at ({hx:.3f},{hy:.3f}) on {layer_name}!"
            )

    # 5C-ii. IPC-2221B THT GND 4-Spoke Thermal-Relief `%LPC*%` Cutout Verification on `B_Cu.gbl`!
    tht_gnd_checked = 0
    for t, hx, hy in hits:
        dia_mm = tools[t]
        if not (0.55 <= dia_mm < 3.0):
            continue
        # Non-GND THT pads sit strictly inside a single enclosing `%LPC*%` antipad; GND THT pads do NOT!
        enclosed_in_antipad = any(
            ap[0] + 0.05 < hx < ap[2] - 0.05 and ap[1] + 0.05 < hy < ap[3] - 0.05
            for ap in clear_antipads
        )
        if not enclosed_in_antipad:
            quad_hits = set()
            for ap in clear_antipads:
                acx = 0.5 * (ap[0] + ap[2])
                acy = 0.5 * (ap[1] + ap[3])
                if abs(acx - hx) <= 1.5 and abs(acy - hy) <= 1.5 and (ap[2] - ap[0]) <= 2.0 and (ap[3] - ap[1]) <= 2.0:
                    if ap[0] >= hx + 0.15 and ap[1] >= hy + 0.15:
                        quad_hits.add((1, 1))
                    elif ap[2] <= hx - 0.15 and ap[1] >= hy + 0.15:
                        quad_hits.add((-1, 1))
                    elif ap[0] >= hx + 0.15 and ap[3] <= hy - 0.15:
                        quad_hits.add((1, -1))
                    elif ap[2] <= hx - 0.15 and ap[3] <= hy - 0.15:
                        quad_hits.add((-1, -1))
            assert len(quad_hits) == 4, (
                f"{preset}: THT GND pad at ({hx:.3f},{hy:.3f}) missing 4-spoke IPC-2221B thermal relief cutouts (found {quad_hits})!"
            )
            tht_gnd_checked += 1
    assert tht_gnd_checked >= 1, f"{preset}: expected >= 1 THT GND pad with 4-spoke thermal relief on B_Cu.gbl!"

    # 5D. SMEMA / IPC-7351B 3x Non-Collinear Asymmetric Optical Fiducials Check!
    expected_fiducials = (
        (3.5, 9.5),
        (w_mm - 3.5, 9.5),
        (3.5, h_mm - 9.5),
    )
    (fx1, fy1), (fx2, fy2), (fx3, fy3) = expected_fiducials
    fid_cross_area_mm2 = abs((fx2 - fx1) * (fy3 - fy1) - (fy2 - fy1) * (fx3 - fx1))
    assert fid_cross_area_mm2 > 100.0, (
        f"{preset}: SMEMA fiducials nearly collinear (cross={fid_cross_area_mm2:.2f} mm^2 <= 100.0 mm^2)!"
    )
    fourth_sym_corner = (w_mm - 3.5, h_mm - 9.5)
    assert not any(
        pol == "DARK"
        and kind == "C"
        and math.isclose(pw, 1.000, abs_tol=1e-3)
        and math.isclose(cx, fourth_sym_corner[0], abs_tol=1e-2)
        and math.isclose(cy, fourth_sym_corner[1], abs_tol=1e-2)
        for (cx, cy, pw, _ph, kind, pol) in g_fcu["flash_details"]
    ), f"{preset}: 4th corner {fourth_sym_corner} has a 1.0mm fiducial — violates SMEMA 180-deg Poka-Yoke asymmetry!"

    for fx, fy in expected_fiducials:
        has_cu_fid = any(
            pol == "DARK"
            and kind == "C"
            and math.isclose(pw, 1.000, abs_tol=1e-3)
            and math.isclose(ph, 1.000, abs_tol=1e-3)
            and math.isclose(cx, fx, abs_tol=1e-2)
            and math.isclose(cy, fy, abs_tol=1e-2)
            for (cx, cy, pw, ph, kind, pol) in g_fcu["flash_details"]
        )
        assert has_cu_fid, f"{preset}: missing 1.000mm bare-copper SMEMA fiducial flash at ({fx:.3f}, {fy:.3f}) on F_Cu.gtl!"

        has_mask_fid = any(
            pol == "DARK"
            and kind == "C"
            and math.isclose(pw, 2.000, abs_tol=1e-3)
            and math.isclose(ph, 2.000, abs_tol=1e-3)
            and math.isclose(cx, fx, abs_tol=1e-2)
            and math.isclose(cy, fy, abs_tol=1e-2)
            for (cx, cy, pw, ph, kind, pol) in g_fmask["flash_details"]
        )
        assert has_mask_fid, (
            f"{preset}: missing 2.000mm solder-mask optical relief opening at ({fx:.3f}, {fy:.3f}) on F_Mask.gts!"
        )

        fid_zone = (fx - 1.0, fy - 1.0, fx + 1.0, fy + 1.0)
        for px1, py1, px2, py2, _ in g_fpaste["flashes"]:
            assert _boxes_disjoint((px1, py1, px2, py2), fid_zone), (
                f"{preset}: F_Paste aperture {(px1, py1, px2, py2)} overlaps fiducial zone {fid_zone} (paste doming!)!"
            )
        for t, hx, hy in hits:
            r_d = tools[t] / 2.0
            assert _boxes_disjoint((hx - r_d, hy - r_d, hx + r_d, hy + r_d), fid_zone), (
                f"{preset}: Excellon drill {t} at ({hx},{hy}) overlaps fiducial zone {fid_zone}!"
            )

    # 6. JLCPCB BOM, CPL & Input-Catalog Turnkey Cost Exactness Cross-Check
    active_catalog = input_catalog if input_catalog is not None else load_verified_jlcpcb_catalog_from_lean()
    with (board_dir / "BOM_JLCPCB.csv").open(encoding="utf-8") as f:
        bom_rows = list(csv.DictReader(f))
    with (board_dir / "CPL_JLCPCB.csv").open(encoding="utf-8") as f:
        cpl_rows = list(csv.DictReader(f))

    lcsc_seen: set[str] = set()
    bom_designators: list[str] = []
    tht_designators: set[str] = set()
    expected_unit_uusd = 0
    expected_feeder_uusd = 0

    for row in bom_rows:
        lcsc = row["JLCPCB Part # (LCSC)"].strip()
        assert re.match(r"^C\d{4,8}$", lcsc), f"{preset}: invalid LCSC part number '{lcsc}'"
        assert lcsc not in lcsc_seen, f"{preset}: duplicate unconsolidated LCSC SKU {lcsc} in BOM"
        assert lcsc in active_catalog, (
            f"{preset}: BOM LCSC SKU '{lcsc}' does NOT belong to the supplied input component catalog!"
        )
        lcsc_seen.add(lcsc)
        cat_item = active_catalog[lcsc]
        fp_name = row["Footprint"].strip()
        refs = [r.strip() for r in row["Designator"].split(",") if r.strip()]
        assert len(refs) > 0, f"{preset}: empty Designator list for SKU {lcsc}"
        bom_designators.extend(refs)
        expected_unit_uusd += int(cat_item["unit_micro_usd"]) * len(refs)
        expected_feeder_uusd += int(cat_item["feeder_micro_usd"])
        if "TerminalBlock" in fp_name or "PinHeader" in fp_name or not bool(cat_item.get("is_smd", True)):
            tht_designators.update(refs)

    assert len(bom_designators) == len(set(bom_designators)) == cert["component_count"]
    assert cert["unit_bom_micro_usd"] == expected_unit_uusd, (
        f"{preset}: unit_bom_micro_usd={cert['unit_bom_micro_usd']} != input-catalog sum {expected_unit_uusd}!"
    )
    assert cert["extended_feeder_micro_usd"] == expected_feeder_uusd, (
        f"{preset}: extended_feeder_micro_usd={cert['extended_feeder_micro_usd']} != deduplicated feeder sum {expected_feeder_uusd}!"
    )
    assert cert["total_turnkey_micro_usd"] == expected_unit_uusd + expected_feeder_uusd, (
        f"{preset}: total_turnkey_micro_usd={cert['total_turnkey_micro_usd']} != {expected_unit_uusd + expected_feeder_uusd}!"
    )

    cpl_designators = [r["Designator"].strip() for r in cpl_rows]
    assert len(cpl_designators) == cert["smd_cpl_count"]
    assert set(cpl_designators).isdisjoint(tht_designators), (
        f"{preset}: THT connectors leaked into SMT CPL_JLCPCB.csv: {set(cpl_designators) & tht_designators}"
    )
    assert set(cpl_designators) | tht_designators == set(bom_designators)
    for r in cpl_rows:
        mx = float(r["Mid X"].removesuffix("mm"))
        my = float(r["Mid Y"].removesuffix("mm"))
        assert 0.0 < mx < w_mm and 0.0 < my < h_mm, f"{preset}: CPL centroid ({mx},{my}) outside board!"

    # 7. Post-Layout SPICE Netlist Element Bijection + Electrical DFM Guards + Batch `ngspice -b` Simulation!
    cir_txt = (board_dir / "board_post_layout.cir").read_text(encoding="utf-8")
    for ref in bom_designators:
        assert f"_{ref}" in cir_txt and re.search(rf"_{re.escape(ref)}(?:\s|_P\d+)", cir_txt) is not None, (
            f"{preset}: BOM component {ref} missing from board_post_layout.cir!"
        )

    # 7A. AMS1117 0.47 Ohm ESR damping resistor (`C23149`) mandatory whenever AMS1117 (`C6186`/`C6187`) is on board!
    if "C6186" in lcsc_seen or "C6187" in lcsc_seen:
        assert "C23149" in lcsc_seen, (
            f"{preset}: AMS1117 LDO present without mandatory 0.47 Ohm ESR damping resistor C23149!"
        )
        assert re.search(r"^R_(?:S\d+_)?R_DAMP\b.*\b470m\b", cir_txt, flags=re.MULTILINE), (
            f"{preset}: AMS1117 board missing 470 mOhm R_DAMP card in board_post_layout.cir!"
        )

    # 7B. Local Switching-Loop SW_NODE guard on Buck boards (zero full-board left-gutter detour!)
    if "C116592" in lcsc_seen:
        m_sw_r = re.search(r"^R_TR_U1_P2\s+\S+\s+\S+\s+(\d+)m\b", cir_txt, flags=re.MULTILINE)
        m_sw_l = re.search(r"^L_TR_U1_P2\s+\S+\s+\S+\s+(\d+)n\b", cir_txt, flags=re.MULTILINE)
        assert m_sw_r is not None and m_sw_l is not None, (
            f"{preset}: Buck SW_NODE parasitic R_TR_U1_P2 / L_TR_U1_P2 missing from board_post_layout.cir!"
        )
        assert int(m_sw_r.group(1)) <= 120 and int(m_sw_l.group(1)) <= 15, (
            f"{preset}: Buck SW_NODE trace detour detected (R={m_sw_r.group(1)}mOhm, L={m_sw_l.group(1)}nH)!"
        )

    # 7C. Multi-stage architecture & Buck C_OUT2 retention guards on complex systems!
    if preset in COMPLEX_3_PRESETS:
        assert cert["synthesized_architecture"] == "MultiStageTurnkeyPcbaSystem", (
            f"{preset}: expected MultiStageTurnkeyPcbaSystem architecture, got {cert['synthesized_architecture']}"
        )
    if preset == "complex_dual_rail_daq":
        assert cert["component_count"] >= 40, (
            f"{preset}: expected >=40 components (Buck C_OUT2 retained + S1_R_DAMP), got {cert['component_count']}"
        )
        assert "R_ESR_C_OUT2" in cir_txt and "R_S1_R_DAMP" in cir_txt, (
            f"{preset}: missing retained Buck C_OUT2 or LDO S1_R_DAMP in board_post_layout.cir!"
        )

    meas: dict[str, float] = {}
    if ngspice_bin is not None:
        proc = subprocess.run(
            [ngspice_bin, "-b", str(board_dir / "board_post_layout.cir")],
            capture_output=True,
            text=True,
            timeout=180,
        )
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 0, f"{preset}: ngspice failed (rc={proc.returncode}):\n{combined}"
        for ln in combined.splitlines():
            mm = MEAS_LINE_RE.match(ln.strip())
            if mm:
                meas[mm.group(1)] = float(mm.group(2))

        if preset == "ldo_3v3":
            assert 3.20 <= meas["MEAS_VOUT_AVG"] <= 3.38, f"LDO 3.3V out of spec: {meas}"
            assert meas["MEAS_VOUT_PP"] <= 0.020, f"LDO ripple too high: {meas}"
        elif preset in ("buck_5v", "buck_5v_tight", "buck_5v_cost_override"):
            assert 4.82 <= meas["MEAS_VOUT_AVG"] <= 5.16, f"Buck 5.0V out of spec: {meas}"
            assert meas["MEAS_VOUT_PP"] <= 0.065, f"Buck 5.0V ripple too high: {meas}"
        elif preset == "twin_t_notch":
            assert meas["MEAS_GAIN_LOW"] >= 0.90, f"Twin-T passband droop: {meas}"
            assert meas["MEAS_GAIN_NOTCH"] <= 0.05, f"Twin-T notch too shallow: {meas}"
            assert 13800.0 <= meas["MEAS_F_NOTCH"] <= 18200.0, f"Twin-T notch freq off: {meas}"
        elif preset == "bridged_t_rf":
            assert 0.485 <= meas["MEAS_GAIN_RF"] <= 0.515, f"Bridged-T -6dB gain off: {meas}"
            assert 96.5 <= meas["MEAS_ZIN_RF"] <= 103.5, f"Bridged-T 100-Ohm Zin mismatch: {meas}"
        elif preset == "powered_sallen_key":
            assert 3.18 <= meas["MEAS_VDD_REG"] <= 3.45, f"Composite 3.3V rail out of spec: {meas}"
            assert 1.50 <= meas["MEAS_VAFE_DC"] <= 1.82, f"Sallen-Key VDD/2 virtual ground off: {meas}"
            assert 0.40 <= meas["MEAS_VAFE_PP"] <= 0.58, f"Sallen-Key 250Hz unity passband off: {meas}"
        elif preset == "digital_timer_io":
            assert 4.82 <= meas["MEAS_VDD_LOGIC"] <= 5.16, f"Timer 5.0V rail out of spec: {meas}"
            assert meas["MEAS_CLK_HI"] >= 4.50 and meas["MEAS_CLK_LO"] <= 0.35, f"Timer CMOS levels off: {meas}"
            assert 880.0 <= meas["MEAS_F_OSC"] <= 1140.0, f"Timer 1kHz clock frequency off: {meas}"
        elif preset == "custom_power":
            assert 3.18 <= meas["MEAS_VOUT_AVG"] <= 3.45, f"Custom 3.3V@600mA Buck out of spec: {meas}"
        elif preset == "complex_dual_rail_daq":
            assert cert["component_count"] >= 28, f"Expected multi-stage ~35-component DAQ, got {cert['component_count']}"
            vdd_5v = meas.get("MEAS_VDD_5V", meas.get("MEAS_RAIL_VOUT_REG"))
            vdd_3v3 = meas.get("MEAS_VDD_3V3", meas.get("MEAS_RAIL_S1_VOUT_REG"))
            vafe_dc = meas.get("MEAS_VAFE_DC", meas.get("MEAS_OUT_AVG_S2_J_OUT"))
            vafe_pp = meas.get("MEAS_VAFE_PP", meas.get("MEAS_OUT_PP_S2_J_OUT"))
            assert vdd_5v is not None and 4.80 <= vdd_5v <= 5.20, f"Dual-Rail DAQ 5.0V Buck rail out of spec: {meas}"
            assert vdd_3v3 is not None and 3.18 <= vdd_3v3 <= 3.45, f"Dual-Rail DAQ 3.3V LDO rail out of spec: {meas}"
            assert vafe_dc is not None and 1.48 <= vafe_dc <= 1.84, f"Dual-Rail DAQ VDD/2 virtual ground off: {meas}"
            assert vafe_pp is not None and 0.38 <= vafe_pp <= 1.10, f"Dual-Rail DAQ Sallen-Key passband off: {meas}"
            if "MEAS_F_OSC" in meas:
                assert 850.0 <= meas["MEAS_F_OSC"] <= 1180.0, f"Dual-Rail DAQ 1kHz PWM clock off: {meas}"
            else:
                assert (
                    meas.get("MEAS_PWM_HI_S3_J_GPIO", 0.0) >= 4.50
                    and meas.get("MEAS_PWM_LO_S3_J_GPIO", 5.0) <= 0.35
                ), f"Dual-Rail DAQ 5V CMOS PWM levels off: {meas}"
        elif preset == "complex_cascaded_notch_afe":
            assert cert["component_count"] >= 26, (
                f"Expected multi-stage ~36-component Cascaded Notch+LPF AFE, got {cert['component_count']}"
            )
            vdd_reg = meas.get("MEAS_VDD_REG", meas.get("MEAS_RAIL_VOUT_REG"))
            vafe_dc = meas.get("MEAS_VAFE_DC", meas.get("MEAS_OUT_AVG_S2_J_OUT"))
            vpass_pp = meas.get("MEAS_PASS_PP", meas.get("MEAS_OUT_PP_S2_J_OUT"))
            assert vdd_reg is not None and 3.18 <= vdd_reg <= 3.45, f"Cascaded AFE 3.3V rail out of spec: {meas}"
            assert vafe_dc is not None and 1.48 <= vafe_dc <= 1.84, f"Cascaded AFE VDD/2 bias off: {meas}"
            assert vpass_pp is not None and 0.32 <= vpass_pp <= 1.10, f"Cascaded AFE 250Hz passband off: {meas}"
            if "MEAS_STOP_PP" in meas:
                assert 0.0 <= meas["MEAS_STOP_PP"] <= 0.15 * vpass_pp, (
                    f"Cascaded AFE stopband attenuation insufficient: {meas}"
                )
            if "MEAS_NOTCH_ATTEN" in meas:
                atten_v = meas["MEAS_NOTCH_ATTEN"]
                assert (0.0 <= atten_v <= 0.15) or (atten_v >= 6.5) or (atten_v <= -16.0), (
                    f"Cascaded AFE notch attenuation insufficient: {meas}"
                )
        elif preset == "complex_dual_channel_pwm":
            assert cert["component_count"] >= 24, (
                f"Expected multi-stage ~32-component Dual-Channel PWM board, got {cert['component_count']}"
            )
            vdd_logic = meas.get("MEAS_VDD_LOGIC", meas.get("MEAS_RAIL_VOUT_REG"))
            assert vdd_logic is not None and 4.80 <= vdd_logic <= 5.20, (
                f"Dual-Channel PWM 5.0V rail out of spec: {meas}"
            )
            if "MEAS_F_CH1" in meas or "MEAS_F_CH2" in meas:
                assert 880.0 <= meas["MEAS_F_CH1"] <= 1150.0, f"Dual-Channel PWM CH1 (~1.0kHz) off: {meas}"
                assert 3800.0 <= meas["MEAS_F_CH2"] <= 5200.0, f"Dual-Channel PWM CH2 (~4.48kHz) off: {meas}"
            else:
                assert (
                    meas.get("MEAS_PWM_HI_S1_J_GPIO", 0.0) >= 4.50
                    and meas.get("MEAS_PWM_LO_S1_J_GPIO", 5.0) <= 0.35
                    and meas.get("MEAS_PWM_HI_S2_J_GPIO", 0.0) >= 4.50
                    and meas.get("MEAS_PWM_LO_S2_J_GPIO", 5.0) <= 0.35
                ), f"Dual-Channel PWM CH1/CH2 CMOS swings off: {meas}"
        elif preset == "user_custom_lean":
            assert len(meas) >= 2, f"User custom .lean board emitted too few ngspice measurements: {meas}"
            v5_u = meas.get("MEAS_VDD_5V", meas.get("MEAS_RAIL_VOUT_REG"))
            v3_u = meas.get("MEAS_VDD_3V3", meas.get("MEAS_RAIL_S1_VOUT_REG"))
            vafe_dc_u = meas.get("MEAS_VAFE_DC", meas.get("MEAS_OUT_AVG_S2_J_OUT"))
            vafe_pp_u = meas.get("MEAS_VAFE_PP", meas.get("MEAS_OUT_PP_S2_J_OUT"))
            if v5_u is not None:
                assert 4.80 <= v5_u <= 5.20, f"User board 5.0V rail out of spec: {meas}"
            if v3_u is not None:
                assert 3.18 <= v3_u <= 3.45, f"User board 3.3V rail out of spec: {meas}"
            if "MEAS_VDD_REG" in meas:
                assert 3.18 <= meas["MEAS_VDD_REG"] <= 5.20, f"User board regulated rail out of spec: {meas}"
            if "MEAS_VOUT_AVG" in meas:
                assert 3.18 <= meas["MEAS_VOUT_AVG"] <= 5.20, f"User board VOUT out of spec: {meas}"
            if vafe_dc_u is not None:
                assert 1.48 <= vafe_dc_u <= 1.84, f"User board Sallen-Key DC bias off: {meas}"
            if vafe_pp_u is not None:
                assert 0.28 <= vafe_pp_u <= 1.10, f"User board High-Pass Sallen-Key passband off: {meas}"
            if "MEAS_F_OSC" in meas:
                assert 850.0 <= meas["MEAS_F_OSC"] <= 5500.0, f"User board PWM timer freq off: {meas}"

    return {"cert": cert, "meas": meas, "bom_rows": bom_rows}


def _extract_avg_meas_nodes(cir_txt: str) -> dict[str, str]:
    """Map `MEAS_*` echo identifiers in `.control` back to their probed SPICE voltage node `v(<node>)`."""
    var_to_node: dict[str, str] = {}
    for m in re.finditer(r"meas\s+tran\s+([A-Za-z0-9_]+)\s+AVG\s+v\(([^)]+)\)", cir_txt, flags=re.IGNORECASE):
        var_to_node[m.group(1).lower()] = m.group(2).strip()
    for m in re.finditer(r"let\s+([A-Za-z0-9_]+)\s*=\s*([A-Za-z0-9_]+)\b", cir_txt, flags=re.IGNORECASE):
        lhs, rhs = m.group(1).lower(), m.group(2).lower()
        if rhs in var_to_node:
            var_to_node[lhs] = var_to_node[rhs]
    meas_to_node: dict[str, str] = {}
    for m in re.finditer(r'echo\s+"(MEAS_[A-Z0-9_]+)=\$&([A-Za-z0-9_]+)"', cir_txt):
        meas_key = m.group(1)
        var_key = m.group(2).lower()
        if var_key in var_to_node:
            meas_to_node[meas_key] = var_to_node[var_key]
    return meas_to_node


def _run_ngspice_deck_and_collect_meas(deck_path: Path, label: str, ngspice_bin: str) -> dict[str, float]:
    proc = subprocess.run(
        [ngspice_bin, "-b", str(deck_path)],
        capture_output=True,
        text=True,
        timeout=90,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, f"{label}: ngspice failed (rc={proc.returncode}):\n{combined}"
    meas: dict[str, float] = {}
    for ln in combined.splitlines():
        mm = MEAS_LINE_RE.match(ln.strip())
        if mm:
            meas[mm.group(1)] = float(mm.group(2))
    return meas


def verify_multi_corner_and_load_transient_spice(board_dir: Path, preset: str, ngspice_bin: str) -> dict[str, Any]:
    """
    Stress-test power & complex mixed-signal boards (`ldo_3v3`, `buck_5v`, `complex_dual_rail_daq`) across:
      1. Low-Line Minimum Input Voltage Corner (`4.95 V` for LDO, `9.00 V` for 12V Buck/DAQ),
      2. High-Line Maximum Input Voltage Corner (`5.50 V` for LDO, `13.20 V` for 12V Buck/DAQ), and
      3. Dynamic `10% -> 100% -> 10%` Pulsed Load-Step Transient (`I_STEP_LOAD` on `ext_J_OUT_1` / `5V` rail),
    asserting output voltage stays regulated within `+-4.5%` across line extremes and load-step recovery!
    """
    cir_orig = (board_dir / "board_post_layout.cir").read_text(encoding="utf-8")
    assert re.search(r"^V_BENCH_IN\s+\S+\s+\S+\s+(?:DC\s+)?\S+", cir_orig, flags=re.MULTILINE), (
        f"{preset}: V_BENCH_IN source card not found in board_post_layout.cir"
    )
    meas_nodes = _extract_avg_meas_nodes(cir_orig)

    if preset == "ldo_3v3":
        v_in_low, v_in_high = 4.950, 5.500
        rail_specs = [("MEAS_VOUT_AVG", 3.300)]
        i_step_lo, i_step_hi = 0.025, 0.250
    elif preset in ("buck_5v", "buck_5v_tight"):
        v_in_low, v_in_high = 9.000, 13.200
        rail_specs = [("MEAS_VOUT_AVG", 5.000)]
        i_step_lo, i_step_hi = 0.100, 1.000
    elif preset == "complex_dual_rail_daq":
        v_in_low, v_in_high = 9.000, 13.200
        key_5v = "MEAS_VDD_5V" if "MEAS_VDD_5V" in meas_nodes else "MEAS_RAIL_VOUT_REG"
        key_3v3 = "MEAS_VDD_3V3" if "MEAS_VDD_3V3" in meas_nodes else "MEAS_RAIL_S1_VOUT_REG"
        rail_specs = [(key_5v, 5.000), (key_3v3, 3.300)]
        i_step_lo, i_step_hi = 0.060, 0.600
    elif preset == "complex_cascaded_notch_afe":
        v_in_low, v_in_high = 9.000, 13.200
        key_3v3 = "MEAS_RAIL_VOUT_REG" if "MEAS_RAIL_VOUT_REG" in meas_nodes else "MEAS_VDD_3V3"
        rail_specs = [(key_3v3, 3.300)]
        i_step_lo, i_step_hi = 0.035, 0.350
    elif preset == "complex_dual_channel_pwm":
        v_in_low, v_in_high = 9.000, 13.200
        key_5v = "MEAS_RAIL_VOUT_REG" if "MEAS_RAIL_VOUT_REG" in meas_nodes else "MEAS_VDD_5V"
        rail_specs = [(key_5v, 5.000)]
        i_step_lo, i_step_hi = 0.050, 0.500
    else:
        raise ValueError(f"Unsupported multi-corner stress preset: {preset}")

    for meas_key, _ in rail_specs:
        assert meas_key in meas_nodes, (
            f"{preset}: could not resolve SPICE node for {meas_key} from board_post_layout.cir ({meas_nodes})"
        )

    corner_results: dict[str, dict[str, float]] = {}
    with tempfile.TemporaryDirectory(prefix=f"field_lean_spice_corners_{preset}_") as tmp_sp:
        sp_dir = Path(tmp_sp)

        # 1 & 2: Low-Line and High-Line Input Voltage Extremes
        for corner_tag, v_in_corner in (("low_line", v_in_low), ("high_line", v_in_high)):
            cir_corner, n_sub = re.subn(
                r"^(V_BENCH_IN\s+\S+\s+\S+\s+(?:DC\s+)?)\S+",
                rf"\g<1>{v_in_corner:.3f}",
                cir_orig,
                count=1,
                flags=re.MULTILINE,
            )
            assert n_sub == 1, f"{preset}: failed to rewrite V_BENCH_IN for {corner_tag}"
            c_path = sp_dir / f"{preset}_{corner_tag}.cir"
            c_path.write_text(cir_corner, encoding="utf-8")
            c_meas = _run_ngspice_deck_and_collect_meas(c_path, f"{preset}:{corner_tag}", ngspice_bin)
            for meas_key, v_nom in rail_specs:
                v_obs = c_meas[meas_key]
                v_lo_lim = v_nom * 0.955
                v_hi_lim = v_nom * 1.045
                assert v_lo_lim <= v_obs <= v_hi_lim, (
                    f"{preset} [{corner_tag} Vin={v_in_corner:.2f}V]: {meas_key}={v_obs:.4f}V "
                    f"violates +-4.5% regulation [{v_lo_lim:.4f}V, {v_hi_lim:.4f}V]!"
                )
            corner_results[corner_tag] = c_meas

        # 3: Dynamic 10% -> 100% -> 10% Pulsed Load-Step Transient (`I_STEP_LOAD`)
        primary_5v_or_out_node = meas_nodes[rail_specs[0][0]]
        cir_step = cir_orig
        if preset in ("ldo_3v3", "buck_5v", "buck_5v_tight"):
            assert "ext_J_OUT_1" in cir_step, f"{preset}: missing ext_J_OUT_1 terminal in board_post_layout.cir"
            sink_node = "ext_J_OUT_1"
            cir_step, n_load = re.subn(
                r"^R_BENCH_LOAD\s+ext_J_OUT_1\s+0\s+\S+",
                "R_BENCH_LOAD_BLEED ext_J_OUT_1 0 100k",
                cir_step,
                count=1,
                flags=re.MULTILINE,
            )
            assert n_load == 1, f"{preset}: expected R_BENCH_LOAD on ext_J_OUT_1"
        else:
            # On complex_dual_rail_daq, check if an external terminal `ext_<ref>_1` ties directly to the 5V rail node;
            # otherwise sink `I_STEP_LOAD` directly on the 5V Buck output rail node `primary_5v_or_out_node`.
            sink_node = primary_5v_or_out_node
            for m_tr in re.finditer(
                rf"^R_TR_([A-Za-z0-9_]+)_P1\s+{re.escape(primary_5v_or_out_node)}\s+(p_[A-Za-z0-9_]+_1)\s+\S+",
                cir_step,
                flags=re.MULTILINE,
            ):
                cand_ref, cand_p1 = m_tr.group(1), m_tr.group(2)
                m_conn = re.search(
                    rf"^R_CONN1_{re.escape(cand_ref)}\s+(ext_[A-Za-z0-9_]+_1)\s+{re.escape(cand_p1)}\s+\S+",
                    cir_step,
                    flags=re.MULTILINE,
                )
                if m_conn:
                    sink_node = m_conn.group(1)
                    break
            # Neutralize any low-ohm milli-Ohm static bench power resistor directly on sink_node so step is 10%->100%->10%
            cir_step = re.sub(
                rf"^(R_BENCH_LOAD[A-Za-z0-9_]*)\s+{re.escape(sink_node)}\s+0\s+\d+m\b",
                rf"\1_BLEED {sink_node} 0 100k",
                cir_step,
                flags=re.MULTILINE,
            )

        pulse_card = (
            f"I_STEP_LOAD {sink_node} 0 "
            f"PULSE({i_step_lo:.4f} {i_step_hi:.4f} 0.90m 10u 10u 0.70m 2.50m)"
        )
        cir_step, n_tran = re.subn(
            r"^\.tran\s+.*$",
            f"{pulse_card}\n.tran 1u 2.4m uic",
            cir_step,
            count=1,
            flags=re.MULTILINE,
        )
        assert n_tran == 1, f"{preset}: missing .tran directive in board_post_layout.cir"

        ctrl_lines = [".control", "run"]
        for idx, (meas_key, _v_nom) in enumerate(rail_specs):
            rnode = meas_nodes[meas_key]
            ctrl_lines.extend(
                [
                    f"meas tran v_pre_{idx} AVG v({rnode}) from=0.65m to=0.88m",
                    f"meas tran v_full_{idx} AVG v({rnode}) from=1.15m to=1.55m",
                    f"meas tran v_rec_{idx} AVG v({rnode}) from=1.85m to=2.35m",
                    f"meas tran v_min_{idx} MIN v({rnode}) from=0.85m to=2.35m",
                    f"meas tran v_max_{idx} MAX v({rnode}) from=0.85m to=2.35m",
                    f'echo "MEAS_STEP_PRE_{idx}=$&v_pre_{idx}"',
                    f'echo "MEAS_STEP_FULL_{idx}=$&v_full_{idx}"',
                    f'echo "MEAS_STEP_REC_{idx}=$&v_rec_{idx}"',
                    f'echo "MEAS_STEP_MIN_{idx}=$&v_min_{idx}"',
                    f'echo "MEAS_STEP_MAX_{idx}=$&v_max_{idx}"',
                ]
            )
        ctrl_lines.extend(["quit", ".endc"])
        cir_step, n_ctrl = re.subn(
            r"\.control[\s\S]*?\.endc",
            "\n".join(ctrl_lines),
            cir_step,
            count=1,
        )
        assert n_ctrl == 1, f"{preset}: missing .control ... .endc block in board_post_layout.cir"

        step_path = sp_dir / f"{preset}_load_step.cir"
        step_path.write_text(cir_step, encoding="utf-8")
        step_meas = _run_ngspice_deck_and_collect_meas(step_path, f"{preset}:load_step", ngspice_bin)

        for idx, (meas_key, v_nom) in enumerate(rail_specs):
            v_lo_4p5 = v_nom * 0.955
            v_hi_4p5 = v_nom * 1.045
            for phase_name in ("PRE", "FULL", "REC"):
                v_phase = step_meas[f"MEAS_STEP_{phase_name}_{idx}"]
                assert v_lo_4p5 <= v_phase <= v_hi_4p5, (
                    f"{preset} [load_step {phase_name} on {meas_key}]: {v_phase:.4f}V "
                    f"outside +-4.5% regulation [{v_lo_4p5:.4f}V, {v_hi_4p5:.4f}V]!"
                )
            # Also bound instantaneous L*di/dt switching-edge undershoot/overshoot within +-8.5%
            assert step_meas[f"MEAS_STEP_MIN_{idx}"] >= v_nom * 0.915, (
                f"{preset} [load_step undershoot on {meas_key}]: {step_meas[f'MEAS_STEP_MIN_{idx}']:.4f}V collapsed!"
            )
            assert step_meas[f"MEAS_STEP_MAX_{idx}"] <= v_nom * 1.085, (
                f"{preset} [load_step overshoot on {meas_key}]: {step_meas[f'MEAS_STEP_MAX_{idx}']:.4f}V overshot!"
            )
        corner_results["load_step"] = step_meas

    return corner_results


def verify_negative_spice_and_cli_security(
    out_root: Path, fab_bin: Path, sub_env: dict[str, str], ngspice_bin: str | None
) -> None:
    """
    Negative (mutation-kill) electrical & security verification:
      1. LDO ESR Instability Fault (`ldo_3v3`): shorting `R_R_DAMP` from `470m` to `1m` MUST cause
         output oscillation/ringing (`MEAS_VOUT_PP >= 0.050 V`), proving the AMS1117 model genuinely
         requires ESR zero damping!
      2. Buck `EN` UVLO Shutdown Fault (`buck_5v`): shorting `U_BUCK` pin 5 (`EN`) to `GND` MUST
         shut down the switcher (`MEAS_VOUT_AVG < 0.50 V`).
      3. Buck Open Bootstrap Fault (`buck_5v`): opening `C_BST` (`1p`) MUST collapse high-side gate
         drive (`MEAS_VOUT_AVG < 4.00 V`).
      4. Pure-Lean CLI `--lean-spec` Security Guard: malicious `.lean` specs containing `IO.Process.output`
         or `unsafe def` MUST be rejected with non-zero exit before compilation!
    """
    if ngspice_bin is not None:
        with tempfile.TemporaryDirectory(prefix="field_lean_neg_spice_") as tmp_neg:
            neg_dir = Path(tmp_neg)

            # 1. AMS1117 ESR damping removal -> severe oscillation/ringing!
            ldo_cir = (out_root / "ldo_3v3" / "board_post_layout.cir").read_text(encoding="utf-8")
            ldo_short_damp, n_rd = re.subn(
                r"^(R_R_DAMP\s+\S+\s+\S+\s+)470m\b",
                r"\g<1>1m",
                ldo_cir,
                count=1,
                flags=re.MULTILINE,
            )
            assert n_rd == 1, "Negative test setup failed: R_R_DAMP 470m not found in ldo_3v3 SPICE deck"
            p_ldo_neg = neg_dir / "ldo_no_esr_damp.cir"
            p_ldo_neg.write_text(ldo_short_damp, encoding="utf-8")
            m_ldo_neg = _run_ngspice_deck_and_collect_meas(p_ldo_neg, "ldo_3v3:neg_no_esr_damp", ngspice_bin)
            assert m_ldo_neg["MEAS_VOUT_PP"] >= 0.050, (
                f"AMS1117 SPICE model failed negative ESR instability test: shorting R_DAMP only produced "
                f"Vout_pp={m_ldo_neg['MEAS_VOUT_PP']:.4f}V (< 0.050V)!"
            )

            # 2. TPS563201 EN UVLO shutdown fault!
            buck_cir = (out_root / "buck_5v" / "board_post_layout.cir").read_text(encoding="utf-8")
            m_buck_x = re.search(
                r"^X_BUCK_U1\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+SUB_TPS563201\b",
                buck_cir,
                flags=re.MULTILINE,
            )
            assert m_buck_x is not None, "Negative test setup failed: X_BUCK_U1 card not found in buck_5v"
            en_node = m_buck_x.group(5)
            buck_en_low = buck_cir.replace("\n.tran ", f"\nR_FAULT_EN_GND {en_node} 0 1m\n.tran ", 1)
            p_en_neg = neg_dir / "buck_en_low.cir"
            p_en_neg.write_text(buck_en_low, encoding="utf-8")
            m_en_neg = _run_ngspice_deck_and_collect_meas(p_en_neg, "buck_5v:neg_en_low", ngspice_bin)
            assert m_en_neg["MEAS_VOUT_AVG"] < 0.50, (
                f"TPS563201 SPICE model failed negative EN-low test: Vout={m_en_neg['MEAS_VOUT_AVG']:.4f}V (>= 0.50V)!"
            )

            # 3. TPS563201 open C_BST bootstrap fault!
            buck_open_bst, n_bst = re.subn(
                r"^(C_C_BST\s+\S+\s+\S+\s+)\S+",
                r"\g<1>1p",
                buck_cir,
                count=1,
                flags=re.MULTILINE,
            )
            assert n_bst == 1, "Negative test setup failed: C_C_BST not found in buck_5v"
            p_bst_neg = neg_dir / "buck_open_bst.cir"
            p_bst_neg.write_text(buck_open_bst, encoding="utf-8")
            m_bst_neg = _run_ngspice_deck_and_collect_meas(p_bst_neg, "buck_5v:neg_open_bst", ngspice_bin)
            assert m_bst_neg["MEAS_VOUT_AVG"] < 4.00, (
                f"TPS563201 SPICE model failed negative open-C_BST test: Vout={m_bst_neg['MEAS_VOUT_AVG']:.4f}V (>= 4.00V)!"
            )

    # 4. Pure-Lean CLI `--lean-spec` defense-in-depth lexical/import rejection & strict arg parsing tests!
    for idx, payload in enumerate(
        (
            'def evil : IO Unit := do let _ ← IO.Process.output { cmd := "id" }; pure ()\n',
            "unsafe\ndef evil : Nat := 42\n",
            'import Lean\nelab "pwn" : command => pure ()\n',
            'macro "pwn" : term => `(0)\n',
            "initialize pure ()\n",
            '@[extern"system"] opaque pwn : String -> Nat\n',
            'def evil := «IO».println "pwn"\n',
            "namespace ShadowHack\n",
            'def c1 : Char := \'"\'\ndef evil : IO Unit := IO.println "char_bypass"\ndef c2 : Char := \'"\'\n',
            'def interp := s!"{IO.println}"\n',
            'def rawEsc : String := r#"\\"#\n#eval IO.println 1337\n-- "\n',
            'def rawEsc2 : String := r##"\\"##\n#eval IO.println 1337\n-- "\n',
            'def unclosed := "never closed\n',
            'def baseIoLeak : BaseIO Unit := pure ()\n',
        )
    ):
        bad_spec = out_root / f"malicious_spec_{idx}.lean"
        bad_out = out_root / f"malicious_out_{idx}"
        bad_spec.write_text(payload, encoding="utf-8")
        proc_bad = subprocess.run(
            [str(fab_bin), "--lean-spec", str(bad_spec), "--out-dir", str(bad_out)],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert proc_bad.returncode != 0, f"CLI failed to reject malicious --lean-spec #{idx}: {payload!r}"
        assert "Rejected unsafe token" in proc_bad.stderr, (
            f"CLI rejected malicious --lean-spec #{idx} without security error message: {proc_bad.stderr}"
        )
        assert not any(bad_out.glob("_turnkey_user_spec_runner*.lean")) if bad_out.exists() else True, (
            f"CLI wrote runner file for rejected malicious --lean-spec #{idx}!"
        )

    # 5. Strict CLI flag, SKU-existence, mode-conflict & integer error handling (zero silent swallowing!)
    for bad_args in (
        ["--unknown-flag-typo"],
        ["--catalog-override-sku-cost", "C12891", "not_a_number", "0"],
        ["--catalog-override-sku-cost", "C9999999", "5000", "0", "--preset", "buck_5v"],
        ["--power-req", "9000", "13200", "abc", "35", "600", "45"],
        ["--preset"],
        ["--preset", "buck_5v", "--all"],
        ["--preset", "buck_5v", "--power-req", "9000", "13200", "3300", "35", "600", "45"],
        ["--lean-spec", "/tmp/nonexistent_conflict.lean", "--catalog-override-sku-cost", "C12891", "5000", "0"],
    ):
        proc_arg = subprocess.run(
            [str(fab_bin), *bad_args],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert proc_arg.returncode == 2, (
            f"CLI failed to reject malformed args {bad_args} with rc=2 (got rc={proc_arg.returncode}): {proc_arg.stderr}"
        )

    # 6. Strict RFC 8259 `--spec-json` parser, schema, SKU-existence & thermal-gate rejection tests!
    for j_idx, bad_json in enumerate(
        (
            '{"preset": "buck_5v", "catalog_overrides": [{"lcsc": "C1525"}]}',
            '{"preset": "buck_5v", "catalog_overrides": [{"lcsc": "C9999999", "unit_micro_usd": 5000, "feeder_micro_usd": 0}]}',
            '{"preset": "buck_5v"} trailing_garbage',
            '{"vInMinMv": -5, "vInMaxMv": 12000, "vOutTargetMv": 3300, "vOutTolPermille": 35, "iLoadMaxMa": 500, "vRippleMaxMv": 45}',
            '{"vInMinMv": 09000, "vInMaxMv": 13200, "vOutTargetMv": 3300, "vOutTolPermille": 35, "iLoadMaxMa": 600, "vRippleMaxMv": 45}',
            '{"name": "typo_temp", "vInMinMv": 9000, "vInMaxMv": 13200, "vOutTargetMv": 5000, "vOutTolPermille": 35, "iLoadMaxMa": 1000, "vRippleMaxMv": 45, "tAmbMaxc": 110}',
            '{"preset": "ldo_3v3", "preset": "buck_5v"}',
            '{"name": "\\uD800", "preset": "buck_5v"}',
            '{"preset": "buck_5v", "power_req": {"vInMinMv": 9000, "vInMaxMv": 13200, "vOutTargetMv": 3300, "vOutTolPermille": 35, "iLoadMaxMa": 600, "vRippleMaxMv": 45}}',
            '{"name": "over_temp", "vInMinMv": 9000, "vInMaxMv": 13200, "vOutTargetMv": 5000, "vOutTolPermille": 35, "iLoadMaxMa": 1000, "vRippleMaxMv": 45, "tAmbMaxC": 140}',
        )
    ):
        j_path = out_root / f"bad_spec_{j_idx}.json"
        j_out = out_root / f"bad_spec_out_{j_idx}"
        j_path.write_text(bad_json, encoding="utf-8")
        proc_j = subprocess.run(
            [str(fab_bin), "--spec-json", str(j_path), "--out-dir", str(j_out)],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert proc_j.returncode != 0, f"CLI failed to reject malformed/unsafe --spec-json #{j_idx}: {bad_json!r}"

    # Escaped quote containing `"preset"` inside `"name"` MUST NOT hijack dispatch and MUST preserve full name!
    esc_json_path = out_root / "escaped_name_spec.json"
    esc_json_out = out_root / "escaped_name_out"
    esc_json_path.write_text(
        '{"name": "board \\"preset\\": \\"ldo_3v3\\"", "power_req": '
        '{"vInMinMv": 9000, "vInMaxMv": 13200, "vOutTargetMv": 3300, '
        '"vOutTolPermille": 35, "iLoadMaxMa": 600, "vRippleMaxMv": 45, "tAmbMaxC": 45}}',
        encoding="utf-8",
    )
    proc_esc = subprocess.run(
        [str(fab_bin), "--spec-json", str(esc_json_path), "--out-dir", str(esc_json_out)],
        cwd=str(REPO_ROOT),
        env=sub_env,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc_esc.returncode == 0, f"Valid escaped-quote --spec-json failed:\n{proc_esc.stdout}\n{proc_esc.stderr}"
    esc_cert = json.loads((esc_json_out / "signoff_certificate.json").read_text(encoding="utf-8"))
    assert esc_cert["preset"] == 'board "preset": "ldo_3v3"', f"JSON string unescape corrupted preset name: {esc_cert}"
    assert esc_cert["synthesized_architecture"] == "SynchronousBuckRegulator", (
        f"Escaped preset substring inside name hijacked synthesis dispatch: {esc_cert}"
    )


def _build_user_custom_lean_spec_file(dest_lean_path: Path) -> None:
    """
    Generate a brand-new literal user `.lean` file defining BOTH:
      1. `def userInputCatalog : List OrderableCotsPart` (pulling from `verifiedJlcpcbCatalog` with
         customized component & feeder pricing on `C12891` and `C116592`), AND
      2. `def userTurnkeySpec : SystemGraphSpec` (a brand-new custom `12V -> 5.0V` Buck + `5.0V -> 3.3V`
         LDO + `159 Hz` Active 2nd-Order High-Pass `MCP6002` Sallen-Key Sensor Telemetry DAQ!).
    """
    cli_path = REPO_ROOT / "FieldLean" / "Audit" / "TurnkeyPcbaCli.lean"
    cli_imports = [ln.strip() for ln in cli_path.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
    imports: list[str] = ["import FieldLean.Hardware.TurnkeyPcbaComplexSystems"]
    for imp in cli_imports:
        if imp not in imports:
            imports.append(imp)

    lean_lines = [
        *imports,
        "",
        "open AxiomaticCircuits",
        "open AxiomaticCircuits.TurnkeyPcba",
        "",
        "/-- Custom user-supplied orderable component & cost catalog pulled from `verifiedJlcpcbCatalog`",
        "    with discounted `22 uF 25V 1206` X5R MLCC (`C12891` -> `$0.0050`, `$0` feeder) and custom",
        "    contract pricing on `TPS563201DDCR` (`C116592` -> `$0.1750` unit, `$2.50` feeder). -/",
        "def userInputCatalog : List OrderableCotsPart :=",
        "  verifiedJlcpcbCatalog.map fun p =>",
        '    if p.lcscPart == "C12891" then',
        "      { p with unitMicroUsd := 5000, feederMicroUsd := 0 }",
        '    else if p.lcscPart == "C116592" then',
        "      { p with unitMicroUsd := 175000, feederMicroUsd := 2500000 }",
        "    else",
        "      p",
        "",
        "/-- Custom user-supplied Dual-Rail `12V -> 5.0V Buck -> 3.3V LDO` + `159 Hz` Active High-Pass",
        "    `MCP6002` Sallen-Key Piezo/Vibration Telemetry DAQ specification (`SystemGraphSpec`). -/",
        "def userTurnkeySpec : SystemGraphSpec :=",
        "  .poweredAfeChannel",
        "    (.subLdoPostRail",
        "      (.baseBoard (.dcPowerBoard",
        "        { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000",
        "          vOutTolPermille := 35, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }))",
        "      1",
        "      { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300",
        "        vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 })",
        "    2",
        "    { afeKind := .sallenKeyHighPass2ndOrder, fCharHz := 159, z0Ohm := 100000",
        "      attenPermille := 1000, tolPermille := 120, vSupplyMv := 3300 }",
        "",
    ]
    dest_lean_path.write_text("\n".join(lean_lines), encoding="utf-8")


def test_turnkey_pcba_end_to_end_all_families_cam_and_ngspice() -> None:
    """Compile & verify all 10 presets + custom power spec + cost-override A/B + literal `.lean` spec end-to-end."""
    fab_bin = REPO_ROOT / ".lake" / "build" / "bin" / "field_lean_pcba_fab"
    lake_bin = _find_elan_tool("lake")
    turnkey_sources = [
        *REPO_ROOT.glob("FieldLean/Hardware/TurnkeyPcba*.lean"),
        REPO_ROOT / "FieldLean" / "Audit" / "TurnkeyPcbaCli.lean",
    ]
    needs_build = (not fab_bin.is_file()) or any(
        src.is_file() and src.stat().st_mtime > fab_bin.stat().st_mtime for src in turnkey_sources
    )
    sub_env = _fab_subprocess_env()
    if needs_build:
        if lake_bin is None:
            pytest.skip("lake / field_lean_pcba_fab binary not available on PATH")
        subprocess.run(
            [str(lake_bin), "build", "field_lean_pcba_fab"],
            cwd=str(REPO_ROOT),
            env=sub_env,
            check=True,
            timeout=300,
        )

    ngspice_bin = shutil.which("ngspice")
    if ngspice_bin is None and os.environ.get("FIELD_LEAN_ALLOW_NO_NGSPICE") != "1":
        raise AssertionError(
            "ngspice binary not found on PATH! Post-layout SPICE verification is mandatory "
            "(install ngspice or explicitly set FIELD_LEAN_ALLOW_NO_NGSPICE=1 for CAM-only dry runs)."
        )
    base_catalog = load_verified_jlcpcb_catalog_from_lean()
    cli_txt = (REPO_ROOT / "FieldLean" / "Audit" / "TurnkeyPcbaCli.lean").read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="field_lean_turnkey_pcba_") as tmp:
        out_root = Path(tmp)

        # 1. Compile and verify all 10 canonical + complex multi-stage presets (`--all --zip-jlcpcb`)
        proc_all = subprocess.run(
            [str(fab_bin), "--all", "--zip-jlcpcb", "--out-dir", str(out_root)],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        assert proc_all.returncode == 0, f"field_lean_pcba_fab --all failed:\n{proc_all.stdout}\n{proc_all.stderr}"

        results: dict[str, dict[str, Any]] = {}
        for preset in ALL_PRESETS:
            results[preset] = verify_single_board_cam_and_spice(
                out_root / preset,
                preset,
                ngspice_bin,
                input_catalog=base_catalog,
                require_jlcpcb_zip=True,
            )

        # 2. Multi-Corner Line Extremes & Dynamic 10%->100%->10% Load-Step `ngspice` Stress Verification
        if ngspice_bin is not None:
            for stress_preset in MULTI_CORNER_STRESS_PRESETS:
                verify_multi_corner_and_load_transient_spice(out_root / stress_preset, stress_preset, ngspice_bin)

        # 2B. Negative (Mutation-Kill) SPICE Fault-Injection & Pure-Lean CLI Security Guards
        verify_negative_spice_and_cli_security(out_root, fab_bin, sub_env, ngspice_bin)

        # 3. Verify automatic topology, precision tier & submodular feeder-consolidation invariants across presets!
        assert results["ldo_3v3"]["cert"]["synthesized_architecture"] == "LowDropoutLinearRegulator"
        assert results["ldo_3v3"]["cert"]["extended_feeder_micro_usd"] == 0
        assert results["buck_5v"]["cert"]["synthesized_architecture"] == "SynchronousBuckRegulator"
        assert results["buck_5v_tight"]["cert"]["synthesized_architecture"] == "SynchronousBuckRegulator"
        assert (
            results["buck_5v"]["cert"]["total_turnkey_micro_usd"]
            < results["buck_5v_tight"]["cert"]["total_turnkey_micro_usd"]
        ), "Basic 1% Buck must beat Extended 0.1% Buck on turnkey feeder cost when +-3.5% tol is allowed!"

        # On complex_dual_channel_pwm, two TLC555CDR (C395572) timers share a SINGLE $3.00 Extended feeder fee!
        pwm_tlc_rows = [
            r for r in results["complex_dual_channel_pwm"]["bom_rows"] if r["JLCPCB Part # (LCSC)"].strip() == "C395572"
        ]
        assert len(pwm_tlc_rows) == 1, "Dual-Channel PWM must consolidate both TLC555CDR ICs into 1 BOM SKU line!"
        pwm_tlc_refs = [x.strip() for x in pwm_tlc_rows[0]["Designator"].split(",") if x.strip()]
        assert len(pwm_tlc_refs) >= 2, f"Expected >= 2 consolidated TLC555CDR designators, got {pwm_tlc_refs}"

        # 4. Ad-hoc numeric specification (`--power-req 9000 13200 3300 35 600 45`):
        #    12V -> 3.3V @ 600mA exceeds LDO thermal dissipation, forcing Synchronous Buck synthesis!
        custom_dir = out_root / "custom_3v3_600ma"
        proc_cust = subprocess.run(
            [
                str(fab_bin),
                "--power-req", "9000", "13200", "3300", "35", "600", "45",
                "--zip-jlcpcb",
                "--out-dir", str(custom_dir),
            ],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=90,
        )
        assert proc_cust.returncode == 0, f"Custom --power-req failed:\n{proc_cust.stdout}\n{proc_cust.stderr}"
        cust_res = verify_single_board_cam_and_spice(
            custom_dir,
            "custom_power",
            ngspice_bin,
            input_catalog=base_catalog,
            require_jlcpcb_zip=True,
        )
        assert cust_res["cert"]["synthesized_architecture"] == "SynchronousBuckRegulator"

        # 5. Input-Catalog Cost Override & Automatic Lower-Cost Component-Switching A/B Test:
        #    Pull existing `verifiedJlcpcbCatalog` costs/components, discount `C12891` (`22 uF 25V 1206` X5R)
        #    from `26,000 uUSD` down to `5,000 uUSD` (`< 11,500 uUSD` of `C15850` `10 uF 0805`), and prove
        #    the Lean optimizer switches `C_OUT1, C_OUT2` to `C12891`, updates Gerbers & SPICE, and cuts cost by 13,000 uUSD!
        base_buck_skus = {r["JLCPCB Part # (LCSC)"].strip() for r in results["buck_5v"]["bom_rows"]}
        assert "C12891" not in base_buck_skus, "Baseline buck_5v should prefer cheaper C15850 (0805) over C12891 (1206)"

        override_catalog = {
            lcsc: dict(entry) for lcsc, entry in base_catalog.items()
        }
        override_catalog["C12891"] = {
            **override_catalog["C12891"],
            "unit_micro_usd": 5000,
            "feeder_micro_usd": 0,
        }
        override_dir = out_root / "buck_5v_cost_override"
        if "--catalog-override-sku-cost" in cli_txt:
            override_cmd = [
                str(fab_bin),
                "--preset", "buck_5v",
                "--catalog-override-sku-cost", "C12891", "5000", "0",
                "--zip-jlcpcb",
                "--out-dir", str(override_dir),
            ]
        elif "--catalog-json" in cli_txt:
            cat_json_path = out_root / "input_catalog_override.json"
            cat_json_payload = [
                {
                    "skuIndex": entry["sku_index"],
                    "mpn": entry["mpn"],
                    "lcscPart": lcsc,
                    "unitMicroUsd": entry["unit_micro_usd"],
                    "feederMicroUsd": entry["feeder_micro_usd"],
                }
                for lcsc, entry in sorted(override_catalog.items(), key=lambda kv: int(kv[1]["sku_index"]))
            ]
            cat_json_path.write_text(json.dumps(cat_json_payload, indent=2), encoding="utf-8")
            override_cmd = [
                str(fab_bin),
                "--preset", "buck_5v",
                "--catalog-json", str(cat_json_path),
                "--zip-jlcpcb",
                "--out-dir", str(override_dir),
            ]
        else:
            raise AssertionError(
                "Expected `--catalog-override-sku-cost` or `--catalog-json` in TurnkeyPcbaCli.lean"
            )

        proc_ov = subprocess.run(
            override_cmd,
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=90,
        )
        assert proc_ov.returncode == 0, f"Catalog cost-override CLI failed:\n{proc_ov.stdout}\n{proc_ov.stderr}"
        ov_res = verify_single_board_cam_and_spice(
            override_dir,
            "buck_5v_cost_override",
            ngspice_bin,
            input_catalog=override_catalog,
            require_jlcpcb_zip=True,
        )
        ov_skus = {r["JLCPCB Part # (LCSC)"].strip() for r in ov_res["bom_rows"]}
        assert "C12891" in ov_skus, (
            f"Optimizer failed to switch to lower-cost C12891 (5000 uUSD) when overridden! SKUs: {sorted(ov_skus)}"
        )
        assert (
            ov_res["cert"]["total_turnkey_micro_usd"]
            <= results["buck_5v"]["cert"]["total_turnkey_micro_usd"] - 13000
        ), (
            f"Expected >= 13,000 uUSD turnkey savings when C12891 is discounted from 26,000 to 5,000 uUSD, got "
            f"{ov_res['cert']['total_turnkey_micro_usd']} vs {results['buck_5v']['cert']['total_turnkey_micro_usd']}"
        )
        ov_cir = (override_dir / "board_post_layout.cir").read_text(encoding="utf-8")
        assert "R_ESR_C_OUT1" in ov_cir and " 5m" in ov_cir, (
            "Overridden buck_5v SPICE deck did not update C_OUT1/C_OUT2 to 5 mOhm ESR of C12891 (22uF 1206)!"
        )

        # 6. Literal User `.lean` Specification (`userInputCatalog` + `userTurnkeySpec`) & `JLCPCB_GERBER_DRILL.zip` Test!
        user_lean_file = out_root / "UserCustomTelemetryBoard.lean"
        _build_user_custom_lean_spec_file(user_lean_file)
        user_out_dir = out_root / "user_custom_telemetry_board"
        proc_user = subprocess.run(
            [
                str(fab_bin),
                "--lean-spec", str(user_lean_file),
                "--zip-jlcpcb",
                "--out-dir", str(user_out_dir),
            ],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        assert proc_user.returncode == 0, (
            f"field_lean_pcba_fab --lean-spec failed:\n{proc_user.stdout}\n{proc_user.stderr}\n"
            f"--- UserCustomTelemetryBoard.lean ---\n{user_lean_file.read_text(encoding='utf-8')}"
        )

        user_input_catalog = {
            lcsc: dict(entry) for lcsc, entry in base_catalog.items()
        }
        user_input_catalog["C12891"] = {
            **user_input_catalog["C12891"],
            "unit_micro_usd": 5000,
            "feeder_micro_usd": 0,
        }
        user_input_catalog["C116592"] = {
            **user_input_catalog["C116592"],
            "unit_micro_usd": 175000,
            "feeder_micro_usd": 2500000,
        }
        user_res = verify_single_board_cam_and_spice(
            user_out_dir,
            "user_custom_lean",
            ngspice_bin,
            input_catalog=user_input_catalog,
            require_jlcpcb_zip=True,
        )
        user_skus = {r["JLCPCB Part # (LCSC)"].strip() for r in user_res["bom_rows"]}
        assert "C12891" in user_skus, (
            f"User .lean board did not select discounted C12891 from userInputCatalog! SKUs: {sorted(user_skus)}"
        )
        # 159 Hz Active High-Pass Sallen-Key uses 4x 100kOhm resistors (C25803: R_VB1, R_VB2, R_SK1, R_SK2)
        c25803_rows = [r for r in user_res["bom_rows"] if r["JLCPCB Part # (LCSC)"].strip() == "C25803"]
        assert len(c25803_rows) == 1, f"Expected 100kOhm SKU C25803 in custom 159Hz High-Pass AFE BOM: {user_skus}"
        c25803_refs = [x.strip() for x in c25803_rows[0]["Designator"].split(",") if x.strip()]
        assert len(c25803_refs) >= 4, (
            f"Expected >= 4 consolidated 100kOhm resistors in 159Hz High-Pass Sallen-Key board, got {c25803_refs}"
        )


        # 7. Pure-Data Zero-Code-Execution `--spec-json` Mode Test (safe for untrusted inputs!)
        spec_json_path = out_root / "untrusted_power_spec.json"
        spec_json_out = out_root / "spec_json_buck_out"
        spec_json_path.write_text(
            json.dumps(
                {
                    "name": "json_safe_3v3_600ma",
                    "vInMinMv": 9000,
                    "vInMaxMv": 13200,
                    "vOutTargetMv": 3300,
                    "vOutTolPermille": 35,
                    "iLoadMaxMa": 600,
                    "vRippleMaxMv": 45,
                    "tAmbMaxC": 45,
                    "catalog_overrides": [
                        {"lcsc": "C12891", "unit_micro_usd": 5000, "feeder_micro_usd": 0}
                    ],
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        proc_json = subprocess.run(
            [str(fab_bin), "--spec-json", str(spec_json_path), "--zip-jlcpcb", "--out-dir", str(spec_json_out)],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=90,
        )
        assert proc_json.returncode == 0, f"CLI --spec-json failed:\n{proc_json.stdout}\n{proc_json.stderr}"
        json_res = verify_single_board_cam_and_spice(
            spec_json_out,
            "custom_power",
            ngspice_bin,
            input_catalog=override_catalog,
            require_jlcpcb_zip=True,
        )
        assert json_res["cert"]["preset"] == "json_safe_3v3_600ma"
        assert "C12891" in {r["JLCPCB Part # (LCSC)"].strip() for r in json_res["bom_rows"]}


if __name__ == "__main__":
    test_turnkey_pcba_end_to_end_all_families_cam_and_ngspice()
    print(
        "ALL 14 TURNKEY PCBA BOARDS (10 PRESETS + CUSTOM POWER + INPUT-CATALOG COST OVERRIDE + LITERAL .LEAN SPEC + PURE --SPEC-JSON) "
        "PASSED 9-LAYER GERBER X2 LVS, 1MM EDGE KEEPOUT, 3X SMEMA FIDUCIALS, DRILL-WEB/ANNULAR DFM, "
        "JLCPCB_GERBER_DRILL.ZIP, STRICT CLI SECURITY, AND 5-BOARD MULTI-CORNER / LOAD-STEP NGSPICE VERIFICATION!"
    )
