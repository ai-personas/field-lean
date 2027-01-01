#!/usr/bin/env python3
"""
Comprehensive Empirical Benchmark, Multi-Corner `ngspice-36` Measurement, Submodular
Feeder Savings, Independent Third-Party `pygerber` CAM Verification, and Lean 4.15.0
In-Kernel DRC/LVS/Catalog-Scaling Ablation Harness for the FieldLean Turnkey PCBA Compiler.

All measurements are collected directly from live execution of:
  1. `.lake/build/bin/field_lean_pcba_fab` (14 boards: 10 presets + 4 custom/CLI flows),
  2. `ngspice-36` (14 nominal + 5 multi-corner/load-step + 3 fault-injection + waveforms),
  3. Independent third-party `pygerber` RS-274X / Gerber X2 parser across all 14 x 9 = 126 layers,
  4. Stock Lean 4.15.0 kernel (`Meta.isDefEq` heartbeats + `Environment.addDeclCore` C++ kernel ms)
     for O(M^2) vs O(M log M) DRC, raw BFS vs BST coloring/spanning LVS, continuous physics gates,
     actual per-module signoff check times, and dynamic catalog scaling from N = 40 to 2,000 SKUs.

Outputs structured JSON to `--out-json` (default: `/tmp/tkp_bench_results.json`) without leaving
any binary artifacts inside the Git repository.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "verification" / "simulator" / "checks"))
sys.path.insert(0, str(REPO_ROOT / "verification" / "benchmarks"))

import check_lean_turnkey_pcba_end_to_end as e2e  # type: ignore  # noqa: E402
import tcad_baselines  # type: ignore  # noqa: E402

TURNKEY_HW_DIR = REPO_ROOT / "FieldLean" / "Hardware"
TURNKEY_CLI_PATH = REPO_ROOT / "FieldLean" / "Audit" / "TurnkeyPcbaCli.lean"
SIGNOFF_MODULES = (
    "FieldLean/Hardware/TurnkeyPcbaBaseSystemSignoff.lean",
    "FieldLean/Hardware/TurnkeyPcbaPwmAndCostSignoff.lean",
    "FieldLean/Hardware/TurnkeyPcbaCascadedAfeSignoff.lean",
    "FieldLean/Hardware/TurnkeyPcbaDaqSystemSignoff.lean",
    "FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean",
    "FieldLean/Hardware/TurnkeyPcbaObstructionsAndFrontier.lean",
    "FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean",
    "FieldLean/Hardware/TurnkeyPcbaNonThinCategoricalTheory.lean",
    "FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean",
    "FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean",
)

PYGERBER_PYTHON_CANDIDATES = (
    Path("/tmp/pygerber_venv/bin/python"),
    Path(sys.executable),
)


def find_pygerber_python() -> str | None:
    for cand in PYGERBER_PYTHON_CANDIDATES:
        if cand.is_file():
            r = subprocess.run(
                [str(cand), "-c", "import pygerber; print(pygerber.__version__)"],
                capture_output=True,
                text=True,
            )
            if r.returncode == 0:
                return str(cand)
    return None


# =============================================================================
# 1. Exact 22-File Module Inventory (matching repo source + DiscoveryCli)
# =============================================================================


def collect_module_inventory(discovery_json_path: Path | None = None) -> dict[str, Any]:
    """Count exact lines, public/private theorems, and definitions across all 22 Turnkey PCBA files."""
    files = sorted(TURNKEY_HW_DIR.glob("TurnkeyPcba*.lean")) + [TURNKEY_CLI_PATH]

    # Source-level declaration scanner (fallback & cross-check)
    pub_thm_re = re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)")
    priv_thm_re = re.compile(r"^(?:@\[[^\]]+\]\s*)*private\s+(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)")
    def_re = re.compile(
        r"^(?:@\[[^\]]+\]\s*)*(?:private\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive|class|instance)\s+([A-Za-z0-9_'.]+)"
    )

    # Optional DiscoveryCli summary metadata (if provided)
    disc_summary: dict[str, Any] = {}
    if discovery_json_path is not None and discovery_json_path.is_file():
        ddata = json.loads(discovery_json_path.read_text(encoding="utf-8"))
        for k, v in ddata.items():
            if isinstance(v, (int, float, str, bool)):
                disc_summary[k] = v

    rows = []
    tot_lines = tot_pub = tot_priv = tot_defs = 0
    for fpath in files:
        txt = fpath.read_text(encoding="utf-8")
        lines = txt.splitlines()
        n_lines = len(lines)
        n_pub = n_priv = n_defs = 0
        for ln in lines:
            s = ln.strip()
            if priv_thm_re.match(s):
                n_priv += 1
            elif pub_thm_re.match(s):
                n_pub += 1
            elif def_re.match(s):
                n_defs += 1
        rel = str(fpath.relative_to(REPO_ROOT))
        mod_name = rel.removesuffix(".lean").replace("/", ".")
        row = {
            "file": rel,
            "module": mod_name,
            "lines": n_lines,
            "pub_theorems_src": n_pub,
            "priv_theorems_src": n_priv,
            "total_theorems_src": n_pub + n_priv,
            "defs_src": n_defs,
        }
        rows.append(row)
        tot_lines += n_lines
        tot_pub += n_pub
        tot_priv += n_priv
        tot_defs += n_defs

    return {
        "file_count": len(rows),
        "total_lines": tot_lines,
        "total_pub_theorems_src": tot_pub,
        "total_priv_theorems_src": tot_priv,
        "total_theorems_src": tot_pub + tot_priv,
        "total_defs_src": tot_defs,
        "discovery_summary": disc_summary,
        "files": rows,
    }


# =============================================================================
# 2. 14-Board Compilation, CLI Timings, Geometry, BOM/Feeder & ngspice-36
# =============================================================================


def _run_timed_cli(cmd: list[str], env: dict[str, str], repeats: int = 3) -> tuple[float, list[float]]:
    times_ms: list[float] = []
    for _ in range(repeats):
        t0 = time.perf_counter()
        proc = subprocess.run(cmd, cwd=str(REPO_ROOT), env=env, capture_output=True, text=True, timeout=180)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        if proc.returncode != 0:
            raise RuntimeError(f"CLI failed: {cmd}\n{proc.stdout}\n{proc.stderr}")
        times_ms.append(round(dt_ms, 2))
    return round(statistics.median(times_ms), 2), times_ms


def _extract_board_geometry_summary(board_dir: Path, cert: dict[str, Any]) -> dict[str, Any]:
    g_fcu = e2e.parse_rs274x_layer(board_dir / "F_Cu.gtl")
    g_bcu = e2e.parse_rs274x_layer(board_dir / "B_Cu.gbl")
    g_fpaste = e2e.parse_rs274x_layer(board_dir / "F_Paste.gtp")
    g_fsilk = e2e.parse_rs274x_layer(board_dir / "F_SilkS.gto")
    g_bsilk = e2e.parse_rs274x_layer(board_dir / "B_SilkS.gbo")
    tools, hits = e2e.parse_excellon_drill(board_dir / "drill.drl")
    with (board_dir / "BOM_JLCPCB.csv").open(encoding="utf-8") as f:
        bom_rows = list(csv.DictReader(f))
    with (board_dir / "CPL_JLCPCB.csv").open(encoding="utf-8") as f:
        cpl_rows = list(csv.DictReader(f))

    # Extract SW_NODE parasitic R/L if Buck present
    cir_txt = (board_dir / "board_post_layout.cir").read_text(encoding="utf-8")
    m_sw_r = re.search(r"^R_TR_U1_P2\s+\S+\s+\S+\s+(\d+)m\b", cir_txt, flags=re.MULTILINE)
    m_sw_l = re.search(r"^L_TR_U1_P2\s+\S+\s+\S+\s+(\d+)n\b", cir_txt, flags=re.MULTILINE)

    n_pads = int(cert.get("world_pad_count", 0))
    n_traces = int(cert.get("trace_segment_count", 0))
    n_vias = int(cert.get("plated_via_count", 0))
    fcu_len_mm = sum(math.hypot(x2 - x1, y2 - y1) for (x1, y1, x2, y2, _w, pol) in g_fcu["draws"] if pol == "DARK")
    bcu_len_mm = sum(math.hypot(x2 - x1, y2 - y1) for (x1, y1, x2, y2, _w, pol) in g_bcu["draws"] if pol == "DARK")
    tot_len_mm = fcu_len_mm + bcu_len_mm
    return {
        "board_width_mm": float(cert["board_width_mm"]),
        "board_height_mm": float(cert["board_height_mm"]),
        "area_cm2": round(float(cert["board_width_mm"]) * float(cert["board_height_mm"]) / 100.0, 2),
        "component_count": int(cert["component_count"]),
        "smd_cpl_count": int(cert["smd_cpl_count"]),
        "tht_count": int(cert["component_count"]) - int(cert["smd_cpl_count"]),
        "unique_sku_count": len(bom_rows),
        "net_count": int(cert.get("net_count", 0)),
        "world_pad_count": n_pads,
        "routed_trace_count": n_traces,
        "plated_via_count": n_vias,
        "antipad_cutout_count": int(cert["antipad_cutout_count"]),
        "excellon_drill_count": int(cert["excellon_drill_count"]),
        "drill_tool_count": len(tools),
        "f_cu_flashes": len(g_fcu["flashes"]),
        "f_cu_draws": len(g_fcu["draws"]),
        "b_cu_flashes": len(g_bcu["flashes"]),
        "b_cu_draws": len(g_bcu["draws"]),
        "b_cu_regions": len(g_bcu["regions"]),
        "f_cu_trace_len_mm": round(fcu_len_mm, 2),
        "b_cu_trace_len_mm": round(bcu_len_mm, 2),
        "total_trace_len_mm": round(tot_len_mm, 2),
        "f_cu_trace_share_pct": round(100.0 * len(g_fcu["draws"]) / max(1, len(g_fcu["draws"]) + len(g_bcu["draws"])), 1),
        "f_paste_flashes": len(g_fpaste["flashes"]),
        "f_silk_draws": len(g_fsilk["draws"]),
        "b_silk_draws": len(g_bsilk["draws"]),
        "total_3d_cu_prims_est": n_pads + n_traces + n_vias + 1,
        "unit_bom_micro_usd": int(cert["unit_bom_micro_usd"]),
        "extended_feeder_micro_usd": int(cert["extended_feeder_micro_usd"]),
        "total_turnkey_micro_usd": int(cert["total_turnkey_micro_usd"]),
        "sw_node_r_mohm": int(m_sw_r.group(1)) if m_sw_r else None,
        "sw_node_l_nh": int(m_sw_l.group(1)) if m_sw_l else None,
        "bom_rows": bom_rows,
        "cpl_count_check": len(cpl_rows),
    }


def _collect_fault_injection_measurements(out_root: Path, ngspice_bin: str) -> dict[str, Any]:
    """Run all 3 fault-injection SPICE mutations and record exact measured before/after numbers."""
    faults: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="tkp_bench_faults_") as tmp_f:
        fdir = Path(tmp_f)

        # 1. ldo_3v3 short R_DAMP (470m -> 1m)
        ldo_cir = (out_root / "ldo_3v3" / "board_post_layout.cir").read_text(encoding="utf-8")
        ldo_nom = e2e._run_ngspice_deck_and_collect_meas(out_root / "ldo_3v3" / "board_post_layout.cir", "ldo_nom", ngspice_bin)
        ldo_fault_cir, n1 = re.subn(r"^(R_R_DAMP\s+\S+\s+\S+\s+)470m\b", r"\g<1>1m", ldo_cir, count=1, flags=re.MULTILINE)
        assert n1 == 1
        p1 = fdir / "ldo_short_rdamp.cir"
        p1.write_text(ldo_fault_cir, encoding="utf-8")
        ldo_flt = e2e._run_ngspice_deck_and_collect_meas(p1, "ldo_short_rdamp", ngspice_bin)
        faults["ldo_short_r_damp"] = {
            "nominal_vout_avg_v": round(ldo_nom["MEAS_VOUT_AVG"], 5),
            "nominal_vout_pp_mv": round(ldo_nom["MEAS_VOUT_PP"] * 1000.0, 3),
            "fault_vout_avg_v": round(ldo_flt["MEAS_VOUT_AVG"], 5),
            "fault_vout_pp_mv": round(ldo_flt["MEAS_VOUT_PP"] * 1000.0, 3),
            "killed": ldo_flt["MEAS_VOUT_PP"] >= 0.050,
        }

        # 2. buck_5v EN shorted to GND
        buck_cir = (out_root / "buck_5v" / "board_post_layout.cir").read_text(encoding="utf-8")
        buck_nom = e2e._run_ngspice_deck_and_collect_meas(out_root / "buck_5v" / "board_post_layout.cir", "buck_nom", ngspice_bin)
        m_bx = re.search(r"^X_BUCK_U1\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+SUB_TPS563201\b", buck_cir, flags=re.MULTILINE)
        assert m_bx is not None
        en_node = m_bx.group(5)
        p2 = fdir / "buck_en_gnd.cir"
        p2.write_text(buck_cir.replace("\n.tran ", f"\nR_FAULT_EN_GND {en_node} 0 1m\n.tran ", 1), encoding="utf-8")
        en_flt = e2e._run_ngspice_deck_and_collect_meas(p2, "buck_en_gnd", ngspice_bin)
        faults["buck_en_uvlo_gnd"] = {
            "nominal_vout_avg_v": round(buck_nom["MEAS_VOUT_AVG"], 5),
            "fault_vout_avg_v": round(en_flt["MEAS_VOUT_AVG"], 5),
            "killed": en_flt["MEAS_VOUT_AVG"] < 0.50,
        }

        # 3. buck_5v open C_BST (100n -> 1p)
        buck_bst_cir, n3 = re.subn(r"^(C_C_BST\s+\S+\s+\S+\s+)\S+", r"\g<1>1p", buck_cir, count=1, flags=re.MULTILINE)
        assert n3 == 1
        p3 = fdir / "buck_open_cbst.cir"
        p3.write_text(buck_bst_cir, encoding="utf-8")
        bst_flt = e2e._run_ngspice_deck_and_collect_meas(p3, "buck_open_cbst", ngspice_bin)
        faults["buck_open_c_bst"] = {
            "nominal_vout_avg_v": round(buck_nom["MEAS_VOUT_AVG"], 5),
            "fault_vout_avg_v": round(bst_flt["MEAS_VOUT_AVG"], 5),
            "killed": bst_flt["MEAS_VOUT_AVG"] < 4.00,
        }

    return faults


def _decimate_preserve_extrema(pts: list[tuple[float, ...]], target_n: int = 160) -> list[tuple[float, ...]]:
    """Decimate time-series tuples `(t, y1, ...)` into bins keeping min & max of primary signal."""
    if len(pts) <= target_n:
        return pts
    n_bins = max(1, target_n // 2)
    step = len(pts) / n_bins
    out: list[tuple[float, ...]] = [pts[0]]
    for b in range(n_bins):
        lo = int(b * step)
        hi = min(len(pts), int((b + 1) * step))
        if hi <= lo:
            continue
        seg = pts[lo:hi]
        p_min = min(seg, key=lambda r: r[1])
        p_max = max(seg, key=lambda r: r[1])
        for p in sorted((p_min, p_max), key=lambda r: r[0]):
            if p[0] > out[-1][0]:
                out.append(p)
    if pts[-1][0] > out[-1][0]:
        out.append(pts[-1])
    return out


def _extract_spice_waveforms(out_root: Path, ngspice_bin: str) -> dict[str, Any]:
    """Extract real decimated `ngspice-36` transient waveforms for vector PGFPlots figures."""
    waves: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="tkp_waves_") as tmp_w:
        wdir = Path(tmp_w)

        # Waveform A: complex_dual_rail_daq 10% -> 100% -> 10% load-step transient (5.0V + 3.3V rails)
        daq_cir = (out_root / "complex_dual_rail_daq" / "board_post_layout.cir").read_text(encoding="utf-8")
        meas_nodes = e2e._extract_avg_meas_nodes(daq_cir)
        key_5v = "MEAS_VDD_5V" if "MEAS_VDD_5V" in meas_nodes else "MEAS_RAIL_VOUT_REG"
        key_3v3 = "MEAS_VDD_3V3" if "MEAS_VDD_3V3" in meas_nodes else "MEAS_RAIL_S1_VOUT_REG"
        node_5v = meas_nodes[key_5v]
        node_3v3 = meas_nodes[key_3v3]

        sink_node = node_5v
        for m_tr in re.finditer(
            rf"^R_TR_([A-Za-z0-9_]+)_P1\s+{re.escape(node_5v)}\s+(p_[A-Za-z0-9_]+_1)\s+\S+",
            daq_cir,
            flags=re.MULTILINE,
        ):
            cand_ref, cand_p1 = m_tr.group(1), m_tr.group(2)
            m_conn = re.search(
                rf"^R_CONN1_{re.escape(cand_ref)}\s+(ext_[A-Za-z0-9_]+_1)\s+{re.escape(cand_p1)}\s+\S+",
                daq_cir,
                flags=re.MULTILINE,
            )
            if m_conn:
                sink_node = m_conn.group(1)
                break
        daq_step = re.sub(
            rf"^(R_BENCH_LOAD[A-Za-z0-9_]*)\s+{re.escape(sink_node)}\s+0\s+\d+m\b",
            rf"\1_BLEED {sink_node} 0 100k",
            daq_cir,
            flags=re.MULTILINE,
        )
        pulse_card = f"I_STEP_LOAD {sink_node} 0 PULSE(0.0600 0.6000 0.90m 10u 10u 0.70m 2.50m)"
        daq_step, _ = re.subn(r"^\.tran\s+.*$", f"{pulse_card}\n.tran 1u 2.4m uic", daq_step, count=1, flags=re.MULTILINE)
        daq_dat = wdir / "daq_step.dat"
        ctrl = f".control\nset wr_singlescale\nrun\nwrdata {daq_dat} v({node_5v}) v({node_3v3})\nquit\n.endc"
        daq_step, _ = re.subn(r"\.control[\s\S]*?\.endc", ctrl, daq_step, count=1)
        p_daq = wdir / "daq_step_wave.cir"
        p_daq.write_text(daq_step, encoding="utf-8")
        proc = subprocess.run([ngspice_bin, "-b", str(p_daq)], capture_output=True, text=True, timeout=120)
        assert proc.returncode == 0, f"DAQ waveform ngspice failed: {proc.stderr}"
        daq_pts = []
        for ln in daq_dat.read_text(encoding="utf-8").splitlines():
            parts = ln.split()
            if len(parts) >= 3:
                t_ms = float(parts[0]) * 1000.0
                if 0.60 <= t_ms <= 2.35:
                    daq_pts.append((round(t_ms, 5), round(float(parts[1]), 5), round(float(parts[2]), 5)))
        # Compute de-aliased cycle-envelope bins (each bin ~20 us covers ~11 full 580 kHz switching cycles)
        n_env_bins = 88
        t_start, t_end = 0.60, 2.35
        bin_w = (t_end - t_start) / n_env_bins
        env_bins = []
        for bi in range(n_env_bins):
            lo_t = t_start + bi * bin_w
            hi_t = lo_t + bin_w
            seg = [p for p in daq_pts if (lo_t <= p[0] < hi_t) or (bi == n_env_bins - 1 and lo_t <= p[0] <= hi_t)]
            if not seg:
                continue
            v5s = [p[1] for p in seg]
            v33s = [p[2] for p in seg]
            env_bins.append([
                round(0.5 * (lo_t + hi_t), 4),
                round(min(v5s), 4),
                round(sum(v5s) / len(v5s), 4),
                round(max(v5s), 4),
                round(min(v33s), 4),
                round(sum(v33s) / len(v33s), 4),
                round(max(v33s), 4),
            ])
        waves["daq_load_step"] = {
            "node_5v": node_5v,
            "node_3v3": node_3v3,
            "raw_count": len(daq_pts),
            "envelope_bins": env_bins,
            "points": _decimate_preserve_extrema(daq_pts, target_n=150),
        }

        # Waveform B: ldo_3v3 nominal (R_DAMP=470m) vs faulted (R_DAMP=1m) ESR oscillation!
        ldo_cir = (out_root / "ldo_3v3" / "board_post_layout.cir").read_text(encoding="utf-8")
        ldo_nodes = e2e._extract_avg_meas_nodes(ldo_cir)
        ldo_out = ldo_nodes["MEAS_VOUT_AVG"]
        for tag, rdamp_val in (("nominal", "470m"), ("fault_1m", "1m")):
            c_txt = re.sub(r"^(R_R_DAMP\s+\S+\s+\S+\s+)470m\b", rf"\g<1>{rdamp_val}", ldo_cir, count=1, flags=re.MULTILINE)
            dat_p = wdir / f"ldo_{tag}.dat"
            ctrl_l = f".control\nset wr_singlescale\nrun\nwrdata {dat_p} v({ldo_out})\nquit\n.endc"
            c_txt, _ = re.subn(r"\.control[\s\S]*?\.endc", ctrl_l, c_txt, count=1)
            cp = wdir / f"ldo_{tag}.cir"
            cp.write_text(c_txt, encoding="utf-8")
            pr = subprocess.run([ngspice_bin, "-b", str(cp)], capture_output=True, text=True, timeout=120)
            assert pr.returncode == 0, f"LDO {tag} waveform ngspice failed: {pr.stderr}"
            lpts = []
            for ln in dat_p.read_text(encoding="utf-8").splitlines():
                parts = ln.split()
                if len(parts) >= 2:
                    t_ms = float(parts[0]) * 1000.0
                    # Inspect tail steady-state window where ringing / steady state is measured
                    lpts.append((round(t_ms, 5), round(float(parts[1]), 5)))
            t_max = lpts[-1][0] if lpts else 0.0
            # Keep last 40% of simulation window (steady state / sustained ESR oscillation)
            t_lo = t_max * 0.55
            tail = [p for p in lpts if p[0] >= t_lo]
            waves[f"ldo_esr_{tag}"] = {
                "node": ldo_out,
                "t_max_ms": round(t_max, 4),
                "raw_tail_count": len(tail),
                "points": _decimate_preserve_extrema(tail, target_n=140),
            }

    return waves


def _extract_vector_pcb_geometry(board_dir: Path) -> dict[str, Any]:
    """Extract emitted Gerber X2 & Excellon geometry for direct vector TikZ rendering."""
    cert = json.loads((board_dir / "signoff_certificate.json").read_text(encoding="utf-8"))
    g_fcu = e2e.parse_rs274x_layer(board_dir / "F_Cu.gtl")
    g_bcu = e2e.parse_rs274x_layer(board_dir / "B_Cu.gbl")
    g_fmask = e2e.parse_rs274x_layer(board_dir / "F_Mask.gts")
    tools, hits = e2e.parse_excellon_drill(board_dir / "drill.drl")
    with (board_dir / "CPL_JLCPCB.csv").open(encoding="utf-8") as f:
        cpl_rows = list(csv.DictReader(f))
    return {
        "width_mm": float(cert["board_width_mm"]),
        "height_mm": float(cert["board_height_mm"]),
        "f_cu_flashes": [
            [round(cx, 3), round(cy, 3), round(w, 3), round(h, 3), k]
            for (cx, cy, w, h, k, pol) in g_fcu["flash_details"]
            if pol == "DARK"
        ],
        "f_cu_draws": [
            [round(x1, 3), round(y1, 3), round(x2, 3), round(y2, 3), round(w, 3)]
            for (x1, y1, x2, y2, w, pol) in g_fcu["draws"]
            if pol == "DARK"
        ],
        "b_cu_pour": [round(v, 3) for v in g_bcu["regions"][0][1]] if g_bcu["regions"] else [],
        "b_cu_antipads": [[round(v, 3) for v in bx] for (pol, bx) in g_bcu["regions"][1:] if pol == "CLEAR"],
        "b_cu_draws": [
            [round(x1, 3), round(y1, 3), round(x2, 3), round(y2, 3), round(w, 3)]
            for (x1, y1, x2, y2, w, pol) in g_bcu["draws"]
            if pol == "DARK"
        ],
        "drills": [[round(x, 3), round(y, 3), round(tools[t], 3)] for (t, x, y) in hits],
        "cpl": [
            [r["Designator"].strip(), round(float(r["Mid X"].removesuffix("mm")), 2), round(float(r["Mid Y"].removesuffix("mm")), 2)]
            for r in cpl_rows
        ],
    }


# =============================================================================
# 3. Submodular Extended-Feeder Savings Across All Multi-Stage Boards
# =============================================================================


def compute_multistage_feeder_ablation(
    boards_data: dict[str, dict[str, Any]],
    base_catalog: dict[str, dict[str, Any]],
    user_catalog: dict[str, dict[str, Any]],
) -> list[dict[str, Any]]:
    """
    Partition every multi-stage board's BOM designators by stage prefix (base vs S1_/S2_/S3_,
    and for 2-stage base composite boards `powered_sallen_key`/`digital_timer_io`, power stage
    vs AFE/timer stage) and measure exact naive additive vs submodular consolidated feeder cost!
    """
    multi_boards = (
        ("powered_sallen_key", base_catalog, "2-stage (Buck + Sallen-Key AFE)"),
        ("digital_timer_io", base_catalog, "2-stage (Buck + TLC555 Timer)"),
        ("complex_dual_channel_pwm", base_catalog, "3-stage (Buck + Ch1 1kHz + Ch2 4.48kHz PWM)"),
        ("complex_cascaded_notch_afe", base_catalog, "3-stage (Buck + Twin-T Notch + Sallen-Key)"),
        ("complex_dual_rail_daq", base_catalog, "4-stage (Buck + LDO + Sallen-Key + PWM)"),
        ("user_custom_lean", user_catalog, "3-stage (Buck + LDO + 159Hz HP Sallen-Key)"),
    )
    rows: list[dict[str, Any]] = []
    for bid, cat, desc in multi_boards:
        bom_rows = boards_data[bid]["geom"]["bom_rows"]
        stage_skus: dict[str, set[str]] = {}
        for row in bom_rows:
            lcsc = row["JLCPCB Part # (LCSC)"].strip()
            refs = [r.strip() for r in row["Designator"].split(",") if r.strip()]
            for ref in refs:
                m_pref = re.match(r"^(S\d+)_", ref)
                if m_pref:
                    st = m_pref.group(1)
                elif bid == "powered_sallen_key" and (
                    ref.startswith("A_") or ref in ("U_OP", "U2", "R_VB1", "R_VB2", "R_SK1", "R_SK2", "C_SK1", "C_SK2", "C_AC1", "C_AC2", "C_DEC2", "D_ESD1", "D_ESD2", "J_SIG", "J_OUT_AFE")
                    or "SK" in ref or "OP" in ref or "AFE" in ref or "VB" in ref
                ):
                    st = "Stage2_AFE"
                elif bid == "digital_timer_io" and (
                    ref.startswith("T_") or "555" in ref or "TMR" in ref or "GPIO" in ref or ref in ("U_TMR", "U2", "R_TA", "R_TB", "C_T1", "C_CTRL", "R_GPIO", "D_ESD", "J_GPIO")
                ):
                    st = "Stage2_Timer"
                else:
                    st = "S0_Base"
                stage_skus.setdefault(st, set()).add(lcsc)

        # Ensure every SKU in extended parts (feeder > 0) is tracked per stage
        ext_by_stage = {
            st: sorted([s for s in skus if int(cat[s]["feeder_micro_usd"]) > 0])
            for st, skus in sorted(stage_skus.items())
        }
        naive_feeder = sum(int(cat[s]["feeder_micro_usd"]) for skus in ext_by_stage.values() for s in skus)
        union_ext = sorted({s for skus in ext_by_stage.values() for s in skus})
        consol_feeder = sum(int(cat[s]["feeder_micro_usd"]) for s in union_ext)
        savings = naive_feeder - consol_feeder
        # Identify which SKUs appeared in >= 2 stages
        sku_stage_counts: dict[str, int] = {}
        for skus in ext_by_stage.values():
            for s in skus:
                sku_stage_counts[s] = sku_stage_counts.get(s, 0) + 1
        shared_ext = sorted([s for s, c in sku_stage_counts.items() if c >= 2])

        rows.append({
            "board": bid,
            "description": desc,
            "stage_count": len(ext_by_stage),
            "ext_skus_by_stage": ext_by_stage,
            "unique_ext_skus": union_ext,
            "shared_ext_skus": shared_ext,
            "naive_additive_feeder_micro_usd": naive_feeder,
            "consolidated_feeder_micro_usd": consol_feeder,
            "savings_micro_usd": savings,
            "savings_pct": round((100.0 * savings / naive_feeder), 1) if naive_feeder > 0 else 0.0,
            "cert_feeder_micro_usd": boards_data[bid]["geom"]["extended_feeder_micro_usd"],
        })
    return rows


# =============================================================================
# 4. Independent Third-Party `pygerber` RS-274X / Gerber X2 Validation (126 Layers)
# =============================================================================


def run_pygerber_third_party_audit(board_dirs: dict[str, Path]) -> dict[str, Any]:
    pyg_py = find_pygerber_python()
    if pyg_py is None:
        return {"available": False, "error": "pygerber not installed"}

    payload = {bid: str(p) for bid, p in board_dirs.items()}
    helper = r"""
import json, sys
from pathlib import Path
import pygerber
from pygerber.gerberx3.api.v2 import GerberFile, FileTypeEnum

board_dirs = json.loads(sys.argv[1])
EXPECTED_9 = (
    ("F_Cu.gtl", "COPPER"),
    ("B_Cu.gbl", "COPPER"),
    ("F_Mask.gts", "SOLDERMASK"),
    ("B_Mask.gbs", "SOLDERMASK"),
    ("F_Paste.gtp", "PASTE"),
    ("B_Paste.gbp", "PASTE"),
    ("F_SilkS.gto", "LEGEND"),
    ("B_SilkS.gbo", "LEGEND"),
    ("Edge_Cuts.gko", "PROFILE"),
)
total_files = 0
parsed_ok = 0
file_type_matched = 0
render_ok = 0
render_checked = 0
boards_out = {}

for bid, bpath_str in board_dirs.items():
    bdir = Path(bpath_str)
    layer_info = {}
    edge_info = None
    for fname, exp_type in EXPECTED_9:
        total_files += 1
        fpath = bdir / fname
        pf = GerberFile.from_file(fpath, file_type=FileTypeEnum.INFER_FROM_ATTRIBUTES).parse()
        info = pf.get_info()
        ftype = str(pf.get_file_type())
        parsed_ok += 1
        if exp_type in ftype:
            file_type_matched += 1
        rec = {
            "file_type": ftype,
            "min_x_mm": float(info.min_x_mm),
            "min_y_mm": float(info.min_y_mm),
            "max_x_mm": float(info.max_x_mm),
            "max_y_mm": float(info.max_y_mm),
            "width_mm": float(info.width_mm),
            "height_mm": float(info.height_mm),
        }
        if fname == "Edge_Cuts.gko":
            edge_info = rec
        # Independent Pillow raster rendering sanity check on copper, silk & edge layers of representative boards
        if bid in ("buck_5v", "complex_dual_rail_daq") and fname in ("F_Cu.gtl", "B_Cu.gbl", "F_SilkS.gto", "Edge_Cuts.gko"):
            render_checked += 1
            out_png = Path("/tmp/tkp_pygerber_raster_check") / f"{bid}_{fname}.png"
            out_png.parent.mkdir(parents=True, exist_ok=True)
            pf.render_raster(str(out_png), dpmm=10)
            if out_png.is_file() and out_png.stat().st_size > 200:
                render_ok += 1
        layer_info[fname] = rec

    # Edge_Cuts uses 0.150 mm aperture (radius 0.075 mm), so inner centerline is [0, W] x [0, H].
    e_x0 = edge_info["min_x_mm"] + 0.075 if edge_info["min_x_mm"] < -0.01 else edge_info["min_x_mm"]
    e_y0 = edge_info["min_y_mm"] + 0.075 if edge_info["min_y_mm"] < -0.01 else edge_info["min_y_mm"]
    e_x1 = edge_info["max_x_mm"] - 0.075 if edge_info["min_x_mm"] < -0.01 else edge_info["max_x_mm"]
    e_y1 = edge_info["max_y_mm"] - 0.075 if edge_info["min_y_mm"] < -0.01 else edge_info["max_y_mm"]

    fcu = layer_info["F_Cu.gtl"]
    bcu = layer_info["B_Cu.gbl"]
    fcu_margin = min(fcu["min_x_mm"] - e_x0, fcu["min_y_mm"] - e_y0, e_x1 - fcu["max_x_mm"], e_y1 - fcu["max_y_mm"])
    bcu_margin = min(bcu["min_x_mm"] - e_x0, bcu["min_y_mm"] - e_y0, e_x1 - bcu["max_x_mm"], e_y1 - bcu["max_y_mm"])
    boards_out[bid] = {
        "layers_parsed": 9,
        "edge_w_mm": round(e_x1 - e_x0, 3),
        "edge_h_mm": round(e_y1 - e_y0, 3),
        "f_cu_min_edge_margin_mm": round(fcu_margin, 3),
        "b_cu_min_edge_margin_mm": round(bcu_margin, 3),
        "edge_keepout_ge_1mm": (fcu_margin >= 0.999 and bcu_margin >= 0.999),
        "b_cu_file_type": bcu["file_type"],
        "f_cu_file_type": fcu["file_type"],
    }

print(json.dumps({
    "available": True,
    "pygerber_version": pygerber.__version__,
    "total_layers": total_files,
    "parsed_ok": parsed_ok,
    "file_type_matched": file_type_matched,
    "all_edge_keepout_ge_1mm": all(v["edge_keepout_ge_1mm"] for v in boards_out.values()),
    "min_f_cu_edge_margin_mm": round(min(v["f_cu_min_edge_margin_mm"] for v in boards_out.values()), 3),
    "min_b_cu_edge_margin_mm": round(min(v["b_cu_min_edge_margin_mm"] for v in boards_out.values()), 3),
    "raster_renders_checked": render_checked,
    "raster_renders_ok": render_ok,
    "boards": boards_out,
}))
"""
    proc = subprocess.run([pyg_py, "-c", helper, json.dumps(payload)], capture_output=True, text=True, timeout=180)
    if proc.returncode != 0:
        raise RuntimeError(f"pygerber audit failed:\n{proc.stdout}\n{proc.stderr}")
    return json.loads(proc.stdout)


# =============================================================================
# 5. Real Lean 4.15.0 Kernel DRC/LVS Ablation, Per-Module Signoff & Catalog Scaling
# =============================================================================


def measure_lean_signoff_module_times(sub_env: dict[str, str]) -> list[dict[str, Any]]:
    """Measure real wall-clock `lake env lean` checking time for each signoff & frontier module."""
    out = []
    for rel_path in SIGNOFF_MODULES:
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["lake", "env", "lean", str(REPO_ROOT / rel_path)],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            timeout=300,
        )
        dt_s = round(time.perf_counter() - t0, 2)
        if proc.returncode != 0:
            raise RuntimeError(f"lean check failed on {rel_path}:\n{proc.stdout}\n{proc.stderr}")
        out.append({"module": rel_path, "wall_time_s": dt_s})
    return out


def run_lean_kernel_drc_lvs_ablation(sub_env: dict[str, str]) -> list[dict[str, Any]]:
    """
    Measure PURE in-kernel Lean 4.15.0 heartbeats (`IO.getNumHeartbeats`) and C++ kernel wall-clock
    time (`Environment.addDeclCore`) across all 10 canonical boards comparing:
      - O(M^2) `checkPairwiseDiffNetDisjoint` vs O(M log M) `checkTaggedLayerDisjoint` (F_Cu + B_Cu),
      - Raw BFS `checkBlindPinPartitionLvsBool` (capped at 1,500,000 hb) vs O(M log M)
        `checkCertifiedBoardBlindLvsBool`, and
      - `checkBoardProofBasedPhysicsBool`.
    Each board's `RoutedPcbaBoard` and layer item lists are evaluated once into literal expressions
    so measurements isolate pure DRC/LVS/physics kernel cost with zero routing contamination!
    """
    lean_script = r"""
import Lean
import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc
import FieldLean.Hardware.TurnkeyPcbaBaseSystemSignoff

open Lean AxiomaticCircuits.TurnkeyPcba

set_option maxRecDepth 65536
set_option maxHeartbeats 0

-- Helper definitions that extract the exact top/bot DRC item lists from a board
def benchTopItems (b : RoutedPcbaBoard) : List (Nat × Box2DUm) :=
  ((b.worldPads.filter (fun p => (p.layerKind == .topSmd) || (p.layerKind == .thtPlated))).map
    fun p => (p.netId, worldPadBox p 75)) ++
  ((b.traces.filter (fun t => t.layer == .topCu)).map fun t => (t.netId, traceSegBox t 75)) ++
  (b.vias.map fun v => (v.netId, viaPadBox v 75))

def benchBotItems (b : RoutedPcbaBoard) : List (Nat × Box2DUm) :=
  ((b.worldPads.filter (fun p => (p.layerKind == .botSmd) || (p.layerKind == .thtPlated))).map
    fun p => (p.netId, worldPadBox p 75)) ++
  ((b.traces.filter (fun t => t.layer == .botCu)).map fun t => (t.netId, traceSegBox t 75)) ++
  (b.vias.map fun v => (v.netId, viaPadBox v 75))

def benchDrcQuad (top bot : List (Nat × Box2DUm)) : Bool :=
  checkPairwiseDiffNetDisjoint top && checkPairwiseDiffNetDisjoint bot

def benchDrcSweep (top bot : List (Nat × Box2DUm)) : Bool :=
  checkTaggedLayerDisjoint top && checkTaggedLayerDisjoint bot

def benchRawBfsLvs (b : RoutedPcbaBoard) : Bool :=
  checkBlindPinPartitionLvsBool (boardBlindCuPrims b) (b.schem.nets.map (·.netId)) (boardPinNetPairs b)

def benchCertLvs (b : RoutedPcbaBoard) : Bool :=
  checkCertifiedBoardBlindLvsBool b

-- Concrete 10 canonical schematics (matching the 5 signoff modules without re-running multi-stage search inside LVS/Physics!)
private def benchSchemOf (name : String) : SynthesizedSchematic :=
  match name with
  | "powered_sallen_key" => optBasePskSchem
  | "digital_timer_io"   => optBaseTmrSchem
  | "complex_dual_channel_pwm" =>
    let s0 := tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
      { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
        vOutTolPermille := 35, iLoadMaxMa := 500, vRippleMaxMv := 45, tAmbMaxC := 45 }
      (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 25)
      (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
    let s1 := glueStageMultiNetOntoSchematic "S1"
      "Turnkey Multi-Channel Mixed-Signal & LinCMOS PWM Industrial Controller"
      s0 ["J_OUT"] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]
    let ch2 := tkpUnwrapSchemOpt (buildDynTimerChannelCoreCandidate 5121
      { vInMinMv := 4800, vInMaxMv := 5200, vLogicMv := 5000
        fClockHz := 4480, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 }
      (tkpSku 35) (tkpSku 4) (tkpSku 3) (tkpSku 6) (tkpSku 19) (tkpSku 19)
      (tkpSku 21) (tkpSku 30) (tkpSku 37) (tkpSku 38))
    glueStageMultiNetOntoSchematic "S2"
      "Turnkey Dual-Channel Multi-Frequency LinCMOS PWM Industrial Controller"
      s1 [] ch2 ["J_PWR", "C_UDEC"] [(1, 7)]
  | "complex_cascaded_notch_afe" =>
    let tt1 := tkpUnwrapSchemOpt (buildDynAnalogAfeCandidate
      { afeKind := .passiveTwinTNotch, fCharHz := 15915, z0Ohm := 1000
        attenPermille := 500, tolPermille := 120, vSupplyMv := 3300 }
      (tkpSku 5) (tkpSku 18) (tkpSku 30) (tkpSku 21) (tkpSku 22) (tkpSku 9) (some (tkpSku 34)) (tkpSku 37))
    let s1 := glueStageMultiNetOntoSchematic "S1"
      "Turnkey Multi-Rail Regulated Precision Analog Sensor AFE System" tkpBuck3v3_350 ["J_OUT"] tt1 [] [(5, 7)]
    glueStageMultiNetOntoSchematic "S2"
      "Turnkey Cascaded Multi-Stage Precision Analog Telemetry Front-End"
      s1 ["S1_J_OUT"] tkpSkAfe1k6 ["J_PWR", "J_SIG", "C_DEC2"] [(1, 7), (2, 22)]
  | "complex_dual_rail_daq" =>
    let s0 := tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
      { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
        vOutTolPermille := 35, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }
      (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 24)
      (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
    let sub1 := tkpUnwrapSchemOpt (buildDynSubLdoPostCandidate
      { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
        vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 }
      (tkpSku 31) (tkpSku 21) (tkpSku 39) (tkpSku 22) (tkpSku 37))
    let s1 := glueStageMultiNetOntoSchematic "S1"
      "Turnkey Dual-Rail Cascaded Buck + Low-Noise LDO Power System" s0 ["J_OUT"] sub1 [] [(1, 7)]
    let s2 := glueStageMultiNetOntoSchematic "S2"
      "Turnkey Dual-Rail Regulated Power + Precision Analog Sensor AFE System" s1 ["S1_J_OUT"] tkpSkAfe1k6 ["J_PWR", "C_DEC2"] [(1, 20)]
    glueStageMultiNetOntoSchematic "S3"
      "Turnkey Dual-Rail Mixed-Signal Sensor DAQ & LinCMOS PWM Controller"
      s2 [] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]
  | "ldo_3v3" =>
    match specLdo5vTo3v3_250ma with
    | .dcPowerBoard r =>
      tkpUnwrapSchemOpt (buildDynLdoCandidate r
        (tkpSku 31) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 39) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
    | _ => tkpUnwrapSchemOpt none
  | "buck_5v" =>
    match specBuck12vTo5v1a0 with
    | .dcPowerBoard r =>
      tkpUnwrapSchemOpt (buildDynSyncBuckCandidate r
        (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 25)
        (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
    | _ => tkpUnwrapSchemOpt none
  | "buck_5v_tight" =>
    match specBuck12vTo5v1a0Tight with
    | .dcPowerBoard r =>
      tkpUnwrapSchemOpt (buildDynSyncBuckCandidate r
        (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 25)
        (tkpSku 16) (tkpSku 15) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
    | _ => tkpUnwrapSchemOpt none
  | "twin_t_notch" =>
    match specTwinTNotch15k9Hz with
    | .analogAfeBoard r =>
      tkpUnwrapSchemOpt (buildDynAnalogAfeCandidate r
        (tkpSku 5) (tkpSku 18) (tkpSku 30) (tkpSku 21) (tkpSku 22) (tkpSku 9) (some (tkpSku 34)) (tkpSku 37))
    | _ => tkpUnwrapSchemOpt none
  | _ =>
    match specBridgedT100Ohm6dB with
    | .analogAfeBoard r => tkpUnwrapSchemOpt (buildCandidateAnalogAfeBoard r 1 18)
    | _ => tkpUnwrapSchemOpt none

private def mkBoardOfName (name : String) : RoutedPcbaBoard :=
  placeAndRoutePcbaBoard (benchSchemOf name)

def benchRawBfsLvsOf (name : String) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b => benchRawBfsLvs b

def benchCertLvsOf (name : String) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b => benchCertLvs b

def benchColLvsOf (name : String) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b => checkBoardBlindLvsColoringBool b

def benchSpanLvsOf (name : String) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b => checkBoardBlindLvsSpanningBool b

def benchPhysOf (sys : SystemGraphSpec) (name : String) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b => checkBoardProofBasedPhysicsBool sys b

def benchFullDrcOf (name : String) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b =>
    checkTaggedLayerDisjoint (benchTopItems b) && checkTaggedLayerDisjoint (benchBotItems b)

def benchPlaceRouteOnlyOf (name : String) (expectedTraces : Nat) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b => b.traces.length == expectedTraces

def benchExcisedGndOf (name : String) : Bool :=
  shallowBoardK (mkBoardOfName name) fun b => checkExcisedGndPourConnectivityBool b

-- Literal-expression serializer for Box2DUm, RoutedPcbaBoard sublists so DRC/LVS is completely isolated from placeAndRoute!
private def mkIntExpr (i : Int) : Expr :=
  match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

private def mkBoxExpr (bx : Box2DUm) : Expr :=
  mkApp4 (mkConst ``Box2DUm.mk) (mkIntExpr bx.x1) (mkIntExpr bx.y1) (mkIntExpr bx.x2) (mkIntExpr bx.y2)

private def mkTaggedBoxListExpr (xs : List (Nat × Box2DUm)) : Expr :=
  let elemTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Box2DUm)
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) elemTy
  let consC := mkApp (mkConst ``List.cons [Level.zero]) elemTy
  xs.foldr (fun (nid, bx) acc =>
    let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Box2DUm) (mkNatLit nid) (mkBoxExpr bx)
    mkApp2 consC pairE acc) nilE

-- Measure cold-cache Meta isDefEq with explicit heartbeat & recDepth caps, plus C++ kernel addDeclCore ms!
private def measureEqTrue (tag : Name) (e : Expr) (maxHb : Nat) (runKernel : Bool := true) (recLim : Nat := 32768) :
    MetaM (Bool × Nat × Nat × Nat) := do
  modify fun s => { s with cache := {} }
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let metaRes ←
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := maxHb * 1000, initHeartbeats := hb0, maxRecDepth := recLim }) do
        let ok ← Meta.withTransparency .all <| Meta.isDefEq e (mkConst ``Bool.true)
        pure (some ok))
      (fun _ => pure none)
  let hb1 ← IO.getNumHeartbeats
  let t1 ← IO.monoNanosNow
  let usedHb := (hb1 - hb0) / 1000
  let metaMs := (t1 - t0) / 1000000
  match metaRes with
  | some true =>
    if runKernel then
      let env ← getEnv
      let eqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) e (mkConst ``Bool.true)
      let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      let k0 ← IO.monoNanosNow
      let kres := env.addDeclCore 0 (.thmDecl { name := tag, levelParams := [], type := eqTy, value := pf }) none
      let k1 ← IO.monoNanosNow
      let kOk := match kres with | .ok _ => true | .error _ => false
      pure (kOk, usedHb, metaMs, (k1 - k0) / 1000000)
    else
      pure (true, usedHb, metaMs, 0)
  | _ =>
    pure (false, usedHb, metaMs, 0)

private def mkSysList : List (String × SystemGraphSpec × Name) :=
  [ ("ldo_3v3",                    .baseBoard specLdo5vTo3v3_250ma,        ``specLdo5vTo3v3_250ma)
  , ("buck_5v",                    .baseBoard specBuck12vTo5v1a0,          ``specBuck12vTo5v1a0)
  , ("buck_5v_tight",              .baseBoard specBuck12vTo5v1a0Tight,     ``specBuck12vTo5v1a0Tight)
  , ("twin_t_notch",               .baseBoard specTwinTNotch15k9Hz,        ``specTwinTNotch15k9Hz)
  , ("bridged_t_rf",               .baseBoard specBridgedT100Ohm6dB,       ``specBridgedT100Ohm6dB)
  , ("digital_timer_io",           .baseBoard specDigitalTimer1kHzIo,      ``specDigitalTimer1kHzIo)
  , ("powered_sallen_key",         .baseBoard specPoweredSallenKey1k6Hz,   ``specPoweredSallenKey1k6Hz)
  , ("complex_dual_channel_pwm",   sysDualChannelMultiFreqPwm,             ``sysDualChannelMultiFreqPwm)
  , ("complex_cascaded_notch_afe", sysCascadedNotchAndSallenKeyAfe,        ``sysCascadedNotchAndSallenKeyAfe)
  , ("complex_dual_rail_daq",      sysDualRailMixedSignalDaq,              ``sysDualRailMixedSignalDaq)
  ]

#eval show MetaM Unit from do
  IO.println "BENCH_JSON_BEGIN"
  IO.println "["
  let items := mkSysList
  let mut idx := 0
  for (name, _sys, _sym) in items do
    idx := idx + 1
    let b := mkBoardOfName name
    let top := benchTopItems b
    let bot := benchBotItems b
    let nTop := top.length
    let nBot := bot.length
    let kxTop := xOverlapPairCount (fastMergeSortByX1 (·.2.x1) top)
    let kxBot := xOverlapPairCount (fastMergeSortByX1 (·.2.x1) bot)
    let nPrims := (boardBlindCuPrims b).length
    let nAntipads := b.gndPour.antipadBoxes.length
    let gndConnVal := checkExcisedGndPourConnectivityBool b
    let gndContacts := (gndBotContactPoints b).length
    let gndObsCount := (excisedPourObstacles b).length
    let gndMaxContactUohm := excisedGndMaxContactToSpineResUohm b
    let gndSpineUohm := corridorRectResUohm (gndExpandedRightSpineBox b)
    let gndMaxPairUohm := excisedGndMaxPairwiseResUohm b
    let gndMaxParContactUohm := excisedGndMaxParallelContactResUohm b
    let gndMaxParPairUohm := excisedGndMaxParallelPairwiseResUohm b
    let totalWlUm := boardTotalWirelengthUm b
    let totalHpwlUm := boardTotalHpwlUm b
    let topE := mkTaggedBoxListExpr top
    let botE := mkTaggedBoxListExpr bot

    -- 1. Pure DRC O(M^2) vs O(M log M) on literal layer box lists!
    let eDrcQuad := mkApp2 (mkConst ``benchDrcQuad) topE botE
    let eDrcSweep := mkApp2 (mkConst ``benchDrcSweep) topE botE
    let (qOk, qHb, qMs, qKMs) ← measureEqTrue ((`_drcQ).appendIndexAfter idx) eDrcQuad 4000000 true
    let (sOk, sHb, sMs, sKMs) ← measureEqTrue ((`_drcS).appendIndexAfter idx) eDrcSweep 4000000 true

    let sysE := match name with
      | "complex_dual_channel_pwm"   => mkConst ``sysDualChannelMultiFreqPwm
      | "complex_cascaded_notch_afe" => mkConst ``sysCascadedNotchAndSallenKeyAfe
      | "complex_dual_rail_daq"      => mkConst ``sysDualRailMixedSignalDaq
      | "ldo_3v3"                    => mkApp (mkConst ``SystemGraphSpec.baseBoard) (mkConst ``specLdo5vTo3v3_250ma)
      | "buck_5v"                    => mkApp (mkConst ``SystemGraphSpec.baseBoard) (mkConst ``specBuck12vTo5v1a0)
      | "buck_5v_tight"              => mkApp (mkConst ``SystemGraphSpec.baseBoard) (mkConst ``specBuck12vTo5v1a0Tight)
      | "twin_t_notch"               => mkApp (mkConst ``SystemGraphSpec.baseBoard) (mkConst ``specTwinTNotch15k9Hz)
      | "bridged_t_rf"               => mkApp (mkConst ``SystemGraphSpec.baseBoard) (mkConst ``specBridgedT100Ohm6dB)
      | "digital_timer_io"           => mkApp (mkConst ``SystemGraphSpec.baseBoard) (mkConst ``specDigitalTimer1kHzIo)
      | _                            => mkApp (mkConst ``SystemGraphSpec.baseBoard) (mkConst ``specPoweredSallenKey1k6Hz)

    let nameE := mkStrLit name
    -- Measure raw BFS LVS (cap at 1,500,000 hb) vs O(M log M) Certified LVS (and split coloring + spanning) + Physics!
    let eRawLvs := mkApp (mkConst ``benchRawBfsLvsOf) nameE
    let eCertLvs := mkApp (mkConst ``benchCertLvsOf) nameE
    let eColLvs := mkApp (mkConst ``benchColLvsOf) nameE
    let eSpanLvs := mkApp (mkConst ``benchSpanLvsOf) nameE
    let ePhys := mkApp2 (mkConst ``benchPhysOf) sysE nameE
    let eFullDrc := mkApp (mkConst ``benchFullDrcOf) nameE
    let ePlaceOnly := mkApp2 (mkConst ``benchPlaceRouteOnlyOf) nameE (mkNatLit b.traces.length)
    let eGndConn := mkApp (mkConst ``benchExcisedGndOf) nameE

    let (rOk, rHb, rMs, _rKMs) ← measureEqTrue ((`_lvsR).appendIndexAfter idx) eRawLvs 1500000 false 16384
    let (cOk, cHb, cMs, cKMs) ← measureEqTrue ((`_lvsC).appendIndexAfter idx) eCertLvs 1500000 true 32768
    let (colOk, colHb, _colMs, _) ← measureEqTrue ((`_lvsCol).appendIndexAfter idx) eColLvs 1500000 false 32768
    let (spOk, spHb, _spMs, _) ← measureEqTrue ((`_lvsSp).appendIndexAfter idx) eSpanLvs 1500000 false 32768
    let (pOk, pHb, pMs, pKMs) ← measureEqTrue ((`_phys).appendIndexAfter idx) ePhys 1500000 true 32768
    let (fdOk, fdHb, fdMs, fdKMs) ← measureEqTrue ((`_fdrc).appendIndexAfter idx) eFullDrc 1500000 true 32768
    let (prOk, prHb, prMs, prKMs) ← measureEqTrue ((`_pr).appendIndexAfter idx) ePlaceOnly 1500000 true 32768
    let (gcOk, gcHb, gcMs, gcKMs) ← measureEqTrue ((`_gc).appendIndexAfter idx) eGndConn 1500000 true 32768

    let comma := if idx < items.length then "," else ""
    let fields : List String := [
      s!"\"board\": \"{name}\"",
      s!"\"comps\": {b.placedComps.length}",
      s!"\"m_top\": {nTop}",
      s!"\"m_bot\": {nBot}",
      s!"\"kx_top\": {kxTop}",
      s!"\"kx_bot\": {kxBot}",
      s!"\"kx_total\": {kxTop + kxBot}",
      s!"\"m_3d\": {nPrims}",
      s!"\"antipads\": {nAntipads}",
      s!"\"drc_quad_ok\": {qOk}",
      s!"\"drc_quad_hb\": {qHb}",
      s!"\"drc_quad_meta_ms\": {qMs}",
      s!"\"drc_quad_kernel_ms\": {qKMs}",
      s!"\"drc_sweep_ok\": {sOk}",
      s!"\"drc_sweep_hb\": {sHb}",
      s!"\"drc_sweep_meta_ms\": {sMs}",
      s!"\"drc_sweep_kernel_ms\": {sKMs}",
      s!"\"full_drc_sweep_ok\": {fdOk}",
      s!"\"full_drc_sweep_hb\": {fdHb}",
      s!"\"full_drc_sweep_meta_ms\": {fdMs}",
      s!"\"full_drc_sweep_kernel_ms\": {fdKMs}",
      s!"\"place_route_only_ok\": {prOk}",
      s!"\"place_route_only_hb\": {prHb}",
      s!"\"place_route_only_meta_ms\": {prMs}",
      s!"\"place_route_only_kernel_ms\": {prKMs}",
      s!"\"excised_gnd_ok\": {gcOk}",
      s!"\"excised_gnd_hb\": {gcHb}",
      s!"\"excised_gnd_meta_ms\": {gcMs}",
      s!"\"excised_gnd_kernel_ms\": {gcKMs}",
      s!"\"excised_gnd_connected\": {gndConnVal}",
      s!"\"gnd_contacts\": {gndContacts}",
      s!"\"gnd_obstacles\": {gndObsCount}",
      s!"\"gnd_max_contact_to_spine_uohm\": {gndMaxContactUohm}",
      s!"\"gnd_right_spine_uohm\": {gndSpineUohm}",
      s!"\"gnd_max_pairwise_uohm\": {gndMaxPairUohm}",
      s!"\"gnd_max_parallel_contact_uohm\": {gndMaxParContactUohm}",
      s!"\"gnd_max_parallel_pairwise_uohm\": {gndMaxParPairUohm}",
      s!"\"total_wl_um\": {totalWlUm}",
      s!"\"total_hpwl_um\": {totalHpwlUm}",
      s!"\"lvs_bfs_ok\": {rOk}",
      s!"\"lvs_bfs_hb\": {rHb}",
      s!"\"lvs_bfs_meta_ms\": {rMs}",
      s!"\"lvs_cert_ok\": {cOk}",
      s!"\"lvs_cert_hb\": {cHb}",
      s!"\"lvs_cert_meta_ms\": {cMs}",
      s!"\"lvs_cert_kernel_ms\": {cKMs}",
      s!"\"lvs_col_ok\": {colOk}",
      s!"\"lvs_col_hb\": {colHb}",
      s!"\"lvs_span_ok\": {spOk}",
      s!"\"lvs_span_hb\": {spHb}",
      s!"\"phys_ok\": {pOk}",
      s!"\"phys_hb\": {pHb}",
      s!"\"phys_meta_ms\": {pMs}",
      s!"\"phys_kernel_ms\": {pKMs}"
    ]
    IO.println ("  {" ++ String.intercalate ", " fields ++ "}" ++ comma)
  IO.println "]"
  IO.println "BENCH_JSON_END"
"""
    tmp_lean = Path("/tmp/tkp_kernel_ablation.lean")
    tmp_lean.write_text(lean_script, encoding="utf-8")
    proc = subprocess.run(
        ["bash", "-c", f"ulimit -s unlimited && lake env lean -s 131072 {tmp_lean}"],
        cwd=str(REPO_ROOT),
        env=sub_env,
        capture_output=True,
        text=True,
        timeout=2400,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Kernel DRC/LVS ablation failed:\n{proc.stdout}\n{proc.stderr}")
    m = re.search(r"BENCH_JSON_BEGIN\s*([\s\S]*?)\s*BENCH_JSON_END", proc.stdout)
    assert m is not None, f"Could not find JSON markers in Lean output:\n{proc.stdout}"
    return json.loads(m.group(1))


def build_ground_corridor_impedance_summary(kernel_ablation: list[dict[str, Any]]) -> dict[str, Any]:
    """
    Stage-2D: Summarize certified `>= 400 um` low-impedance ground-return corridor resistance
    (`checkExcisedGndPourConnectivityBool`, `excisedGndMaxContactToSpineResUohm`, and
    `excisedGndMaxPairwiseResUohm`) across all 10 canonical boards in both exact `uOhm` and `mOhm`.
    """
    rows: list[dict[str, Any]] = []
    for row in kernel_ablation:
        c2s_uohm = int(row.get("gnd_max_contact_to_spine_uohm", 0))
        spine_uohm = int(row.get("gnd_right_spine_uohm", 0))
        pair_uohm = int(row.get("gnd_max_pairwise_uohm", 0))
        par_c2s_uohm = int(row.get("gnd_max_parallel_contact_uohm", c2s_uohm))
        par_pair_uohm = int(row.get("gnd_max_parallel_pairwise_uohm", pair_uohm))
        connected = bool(row.get("excised_gnd_connected", row.get("excised_gnd_ok", False)))
        rows.append({
            "board": row["board"],
            "comps": int(row["comps"]),
            "gnd_contacts": int(row.get("gnd_contacts", 0)),
            "gnd_obstacles": int(row.get("gnd_obstacles", 0)),
            "min_neck_width_um": 400,
            "excised_gnd_connected": connected,
            "max_contact_to_spine_uohm": c2s_uohm,
            "max_contact_to_spine_mohm": round(c2s_uohm / 1000.0, 3),
            "right_spine_uohm": spine_uohm,
            "right_spine_mohm": round(spine_uohm / 1000.0, 3),
            "max_pairwise_uohm": pair_uohm,
            "max_pairwise_mohm": round(pair_uohm / 1000.0, 3),
            "max_parallel_contact_uohm": par_c2s_uohm,
            "max_parallel_contact_mohm": round(par_c2s_uohm / 1000.0, 3),
            "max_parallel_pairwise_uohm": par_pair_uohm,
            "max_parallel_pairwise_mohm": round(par_pair_uohm / 1000.0, 3),
            "total_wl_mm": round(int(row.get("total_wl_um", 0)) / 1000.0, 2),
            "total_hpwl_mm": round(int(row.get("total_hpwl_um", 0)) / 1000.0, 2),
        })
    worst_c2s = max((r["max_contact_to_spine_uohm"] for r in rows), default=0)
    worst_pair = max((r["max_pairwise_uohm"] for r in rows), default=0)
    worst_par_c2s = max((r["max_parallel_contact_uohm"] for r in rows), default=0)
    worst_par_pair = max((r["max_parallel_pairwise_uohm"] for r in rows), default=0)
    return {
        "board_count": len(rows),
        "min_neck_width_um": 400,
        "all_connected": all(r["excised_gnd_connected"] for r in rows) if rows else False,
        "worst_contact_to_spine_uohm": worst_c2s,
        "worst_contact_to_spine_mohm": round(worst_c2s / 1000.0, 3),
        "worst_pairwise_uohm": worst_pair,
        "worst_pairwise_mohm": round(worst_pair / 1000.0, 3),
        "worst_parallel_contact_uohm": worst_par_c2s,
        "worst_parallel_contact_mohm": round(worst_par_c2s / 1000.0, 3),
        "worst_parallel_pairwise_uohm": worst_par_pair,
        "worst_parallel_pairwise_mohm": round(worst_par_pair / 1000.0, 3),
        "boards": rows,
    }


def run_lean_checkonly_large_board_scaling(sub_env: dict[str, str]) -> dict[str, Any]:
    """
    Stage-2C: Cold-cache Lean 4.15.0 kernel benchmark (`Meta.State.cache := {}` +
    `IO.getNumHeartbeats` + `Environment.addDeclCore` C++ kernel ms) on materialized pre-routed
    boards of size 41, 61, and 82 components built by cascading additional AFE/PWM channels onto
    `sysDualRailMixedSignalDaq` via `glueStageMultiNetOntoSchematic`.

    Evaluates `placeAndRoutePcbaBoard` OUTSIDE the checked `rfl` proposition and serializes the
    resulting `RoutedPcbaBoard` into literal `defnDecl` constants (with all catalog SKUs
    pre-materialized once), isolating pure check-only Sweep-Line DRC, Full Multi-Layer DRC,
    Split `NatBst` LVS (Zero-Shorts Coloring & Zero-Opens Spanning), Live Extracted Physics +
    `>= 400 um` Split-Ground Gate, and Isolated Split-Ground Connectivity!
    """
    lean_script = r"""
import Lean
import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc
import FieldLean.Hardware.TurnkeyPcbaBaseSystemSignoff

open Lean AxiomaticCircuits.TurnkeyPcba

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def coTopItems (b : RoutedPcbaBoard) : List (Nat × Box2DUm) :=
  ((b.worldPads.filter (fun p => (p.layerKind == .topSmd) || (p.layerKind == .thtPlated))).map
    fun p => (p.netId, worldPadBox p 75)) ++
  ((b.traces.filter (fun t => t.layer == .topCu)).map fun t => (t.netId, traceSegBox t 75)) ++
  (b.vias.map fun v => (v.netId, viaPadBox v 75))

def coBotItems (b : RoutedPcbaBoard) : List (Nat × Box2DUm) :=
  ((b.worldPads.filter (fun p => (p.layerKind == .botSmd) || (p.layerKind == .thtPlated))).map
    fun p => (p.netId, worldPadBox p 75)) ++
  ((b.traces.filter (fun t => t.layer == .botCu)).map fun t => (t.netId, traceSegBox t 75)) ++
  (b.vias.map fun v => (v.netId, viaPadBox v 75))

def coDrcSweep (b : RoutedPcbaBoard) : Bool :=
  checkTaggedLayerDisjoint (coTopItems b) && checkTaggedLayerDisjoint (coBotItems b)

-- Exact 41-, 61-, and 82-component cascaded mixed-signal DAQ schematics via `glueStageMultiNetOntoSchematic`
private def mkDaq41Schem : SynthesizedSchematic :=
  let s0 := tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
    { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
      vOutTolPermille := 35, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }
    (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 24)
    (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
  let sub1 := tkpUnwrapSchemOpt (buildDynSubLdoPostCandidate
    { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
      vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 }
    (tkpSku 31) (tkpSku 21) (tkpSku 39) (tkpSku 22) (tkpSku 37))
  let s1 := glueStageMultiNetOntoSchematic "S1"
    "Turnkey Dual-Rail Cascaded Buck + Low-Noise LDO Power System" s0 ["J_OUT"] sub1 [] [(1, 7)]
  let s2 := glueStageMultiNetOntoSchematic "S2"
    "Turnkey Dual-Rail Regulated Power + Precision Analog Sensor AFE System" s1 ["S1_J_OUT"] tkpSkAfe1k6 ["J_PWR", "C_DEC2"] [(1, 20)]
  glueStageMultiNetOntoSchematic "S3"
    "Turnkey Dual-Rail Mixed-Signal Sensor DAQ & LinCMOS PWM Controller"
    s2 [] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]

private def mkTwinT12Schem : SynthesizedSchematic :=
  tkpUnwrapSchemOpt (synthesizeBoardSchematic specTwinTNotch15k9Hz)

private def mkDaq61Schem : SynthesizedSchematic :=
  let b41 := mkDaq41Schem
  let s4 :=
    glueStageMultiNetOntoSchematic "S4"
      "Turnkey 61-Component Multi-Channel Dual-Rail DAQ (S4 Twin-T Notch)"
      b41 [] mkTwinT12Schem [] []
  glueStageMultiNetOntoSchematic "S5"
    "Turnkey 61-Component Multi-Channel Dual-Rail Mixed-Signal DAQ"
    s4 [] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]

private def mkDaq82Schem : SynthesizedSchematic :=
  let b61 := mkDaq61Schem
  let s6 :=
    match findLatestAfeOutputTerminal b61 with
    | some (outRef, prevOutNet) =>
      glueStageMultiNetOntoSchematic "S6"
        "Turnkey 82-Component Multi-Channel Dual-Rail DAQ (S6 Cascaded AFE)"
        b61 [outRef] tkpSkAfe1k6 ["J_PWR", "J_SIG", "C_DEC1", "C_DEC2"] [(1, 20), (2, prevOutNet)]
    | none => b61
  let s7 :=
    glueStageMultiNetOntoSchematic "S7"
      "Turnkey 82-Component Multi-Channel Dual-Rail DAQ (S7 PWM Ch2)"
      s6 [] (tkpTmr1kCore 5121) ["J_PWR"] [(1, 7)]
  glueStageMultiNetOntoSchematic "S8"
    "Turnkey 82-Component Multi-Channel Dual-Rail Mixed-Signal DAQ"
    s7 [] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]

-- Complete literal Expr serializers for `RoutedPcbaBoard` (tail-recursive list builders!)
private def mkBoolE (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private def mkIntE (i : Int) : Expr :=
  match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

private def mkListE (elemTy : Expr) (xs : List Expr) : Expr :=
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) elemTy
  let consC := mkApp (mkConst ``List.cons [Level.zero]) elemTy
  xs.reverse.foldl (fun acc hd => mkApp2 consC hd acc) nilE

private def mkOptionE (ty : Expr) (o : Option Expr) : Expr :=
  match o with
  | none => mkApp (mkConst ``Option.none [Level.zero]) ty
  | some v => mkApp2 (mkConst ``Option.some [Level.zero]) ty v

private def mkNatPairE (p : Nat × Nat) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkNatLit p.1) (mkNatLit p.2)

private def mkBoxE (bx : Box2DUm) : Expr :=
  mkApp4 (mkConst ``Box2DUm.mk) (mkIntE bx.x1) (mkIntE bx.y1) (mkIntE bx.x2) (mkIntE bx.y2)

private def mkLineSegE (s : LineSeg2DUm) : Expr :=
  mkAppN (mkConst ``LineSeg2DUm.mk)
    #[mkIntE s.x1, mkIntE s.y1, mkIntE s.x2, mkIntE s.y2, mkNatLit s.widthUm]

private def mkPadLayerKindE : PadLayerKind → Expr
  | .topSmd => mkConst ``PadLayerKind.topSmd
  | .botSmd => mkConst ``PadLayerKind.botSmd
  | .thtPlated => mkConst ``PadLayerKind.thtPlated
  | .npthMech => mkConst ``PadLayerKind.npthMech

private def mkCuLayerE : CuLayer → Expr
  | .topCu => mkConst ``CuLayer.topCu
  | .botCu => mkConst ``CuLayer.botCu

private def mkRot90E : Rot90 → Expr
  | .r0 => mkConst ``Rot90.r0
  | .r90 => mkConst ``Rot90.r90
  | .r180 => mkConst ``Rot90.r180
  | .r270 => mkConst ``Rot90.r270

private def mkArchKindE : SynthesizedArchKind → Expr
  | .archLowDropoutLinear => mkConst ``SynthesizedArchKind.archLowDropoutLinear
  | .archSynchronousBuck => mkConst ``SynthesizedArchKind.archSynchronousBuck
  | .archActiveSallenKeyLowPass => mkConst ``SynthesizedArchKind.archActiveSallenKeyLowPass
  | .archActiveSallenKeyHighPass => mkConst ``SynthesizedArchKind.archActiveSallenKeyHighPass
  | .archPassiveTwinTNotch => mkConst ``SynthesizedArchKind.archPassiveTwinTNotch
  | .archConstantZBridgedT => mkConst ``SynthesizedArchKind.archConstantZBridgedT
  | .archPoweredSallenKeySystem => mkConst ``SynthesizedArchKind.archPoweredSallenKeySystem
  | .archRegulatedCmosTimerIo => mkConst ``SynthesizedArchKind.archRegulatedCmosTimerIo
  | .archMultiStageSystem => mkConst ``SynthesizedArchKind.archMultiStageSystem

private def mkFootprintPadE (p : FootprintPad) : Expr :=
  mkAppN (mkConst ``FootprintPad.mk)
    #[mkNatLit p.pinNumber, mkStrLit p.pinName, mkIntE p.dxUm, mkIntE p.dyUm,
      mkNatLit p.padWUm, mkNatLit p.padHUm, mkNatLit p.drillUm, mkPadLayerKindE p.layerKind]

private def mkFootprintE (fp : PcbaFootprint) : Expr :=
  mkAppN (mkConst ``PcbaFootprint.mk)
    #[mkStrLit fp.footprintName, mkBoolE fp.isSmdAssembly, mkNatLit fp.jlcpcbRotOffsetDeg,
      mkNatLit fp.courtyardHalfWUm, mkNatLit fp.courtyardHalfHUm,
      mkIntE fp.pin1DotDxUm, mkIntE fp.pin1DotDyUm,
      mkListE (mkConst ``FootprintPad) (fp.pads.map mkFootprintPadE),
      mkListE (mkConst ``LineSeg2DUm) (fp.silkSegments.map mkLineSegE)]

private def mkCategoryE : CotsPartCategory → Expr
  | .resistor a => mkApp (mkConst ``CotsPartCategory.resistor) (mkNatLit a)
  | .capacitorC0g a b => mkApp2 (mkConst ``CotsPartCategory.capacitorC0g) (mkNatLit a) (mkNatLit b)
  | .capacitorMlccX a b c => mkApp3 (mkConst ``CotsPartCategory.capacitorMlccX) (mkNatLit a) (mkNatLit b) (mkNatLit c)
  | .powerInductor a b c => mkApp3 (mkConst ``CotsPartCategory.powerInductor) (mkNatLit a) (mkNatLit b) (mkNatLit c)
  | .ptcResetFuse a b => mkApp2 (mkConst ``CotsPartCategory.ptcResetFuse) (mkNatLit a) (mkNatLit b)
  | .tvsClampDiode a b => mkApp2 (mkConst ``CotsPartCategory.tvsClampDiode) (mkNatLit a) (mkNatLit b)
  | .schottkyDiode a => mkApp (mkConst ``CotsPartCategory.schottkyDiode) (mkNatLit a)
  | .dualEsdDiode a => mkApp (mkConst ``CotsPartCategory.dualEsdDiode) (mkNatLit a)
  | .ldoFixedReg a b c => mkApp3 (mkConst ``CotsPartCategory.ldoFixedReg) (mkNatLit a) (mkNatLit b) (mkNatLit c)
  | .syncBuckReg a b c d => mkApp4 (mkConst ``CotsPartCategory.syncBuckReg) (mkNatLit a) (mkNatLit b) (mkNatLit c) (mkNatLit d)
  | .dualRailOpAmp a b => mkApp2 (mkConst ``CotsPartCategory.dualRailOpAmp) (mkNatLit a) (mkNatLit b)
  | .cmosTimer555 a => mkApp (mkConst ``CotsPartCategory.cmosTimer555) (mkNatLit a)
  | .statusLedGreen a => mkApp (mkConst ``CotsPartCategory.statusLedGreen) (mkNatLit a)
  | .screwTerm2P => mkConst ``CotsPartCategory.screwTerm2P
  | .gpioHeader4P => mkConst ``CotsPartCategory.gpioHeader4P

private def mkLdoPlantSpecE (pl : LdoOpenLoopPlantSpec) : Expr :=
  mkAppN (mkConst ``LdoOpenLoopPlantSpec.mk)
    #[mkNatLit pl.a0, mkNatLit pl.a1, mkNatLit pl.a2Base, mkNatLit pl.kZero, mkNatLit pl.a3]

private def mkOrderablePartE (p : OrderableCotsPart) : Expr :=
  mkAppN (mkConst ``OrderableCotsPart.mk)
    #[mkNatLit p.skuIndex, mkStrLit p.mpn, mkStrLit p.manufacturer, mkStrLit p.lcscPart,
      mkStrLit p.description, mkBoolE p.isBasicJlcpcb, mkNatLit p.unitMicroUsd,
      mkNatLit p.feederMicroUsd, mkCategoryE p.category, mkFootprintE p.footprint,
      mkNatLit p.pinCount, mkNatLit p.tolPermille, mkNatLit p.vMaxMv, mkNatLit p.iMaxMa,
      mkNatLit p.pMaxMw, mkNatLit p.rThetaJaCPerW, mkNatLit p.tJMaxC,
      mkOptionE (mkConst ``LdoOpenLoopPlantSpec) (p.ldoPlantSpec.map mkLdoPlantSpecE)]

private def mkPartRefE (p : OrderableCotsPart) : Expr :=
  if Nat.ble (p.skuIndex + 1) verifiedJlcpcbCatalog.length && (p == tkpSku p.skuIndex) then
    mkConst ((`_matSku).appendIndexAfter p.skuIndex)
  else
    mkOrderablePartE p

private def mkSchemNetE (n : SchemNet) : Expr :=
  mkApp4 (mkConst ``SchemNet.mk) (mkNatLit n.netId) (mkStrLit n.netName)
    (mkNatLit n.vPeakMv) (mkNatLit n.iPeakMa)

private def mkCostValE (cv : TurnkeyCostVal) : Expr :=
  mkApp2 (mkConst ``TurnkeyCostVal.mk) (mkNatLit cv.unitMicroUsd)
    (mkListE (mkConst ``Bool) (cv.activeSkus.map mkBoolE))

private def mkCompInstE (c : SynthesizedCompInst) : Expr :=
  let natPairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
  mkAppN (mkConst ``SynthesizedCompInst.mk)
    #[mkStrLit c.refDes, mkPartRefE c.part, mkNatLit c.vOpPeakMv, mkNatLit c.iOpPeakMa,
      mkNatLit c.pOpPeakMw, mkListE natPairTy (c.pinNets.map mkNatPairE)]

private def mkSchemE (s : SynthesizedSchematic) : Expr :=
  mkAppN (mkConst ``SynthesizedSchematic.mk)
    #[mkStrLit s.boardTitle, mkArchKindE s.archKind,
      mkListE (mkConst ``SchemNet) (s.nets.map mkSchemNetE),
      mkListE (mkConst ``SynthesizedCompInst) (s.components.map mkCompInstE),
      mkNatLit s.vOutWorstMinMv, mkNatLit s.vOutWorstMaxMv, mkNatLit s.rippleWorstMv,
      mkNatLit s.fCharWorstMinHz, mkNatLit s.fCharWorstMaxHz, mkNatLit s.maxJunctionTempMc,
      mkCostValE s.costVal]

private def mkPlacedCompE (pc : PlacedPcbaComp) : Expr :=
  mkApp4 (mkConst ``PlacedPcbaComp.mk) (mkCompInstE pc.compInst)
    (mkIntE pc.cxUm) (mkIntE pc.cyUm) (mkRot90E pc.rot)

private def mkWorldPadE (p : PlacedWorldPad) : Expr :=
  mkAppN (mkConst ``PlacedWorldPad.mk)
    #[mkNatLit p.compIdx, mkStrLit p.refDes, mkNatLit p.pinNumber, mkNatLit p.netId,
      mkIntE p.cxUm, mkIntE p.cyUm, mkNatLit p.padWUm, mkNatLit p.padHUm,
      mkNatLit p.drillUm, mkPadLayerKindE p.layerKind]

private def mkTraceSegE (t : RoutedTraceSeg) : Expr :=
  mkAppN (mkConst ``RoutedTraceSeg.mk)
    #[mkNatLit t.netId, mkCuLayerE t.layer, mkIntE t.x1Um, mkIntE t.y1Um,
      mkIntE t.x2Um, mkIntE t.y2Um, mkNatLit t.widthUm]

private def mkViaE (v : PlatedVia) : Expr :=
  mkAppN (mkConst ``PlatedVia.mk)
    #[mkNatLit v.netId, mkIntE v.cxUm, mkIntE v.cyUm, mkNatLit v.padDiaUm, mkNatLit v.drillUm]

private def mkDrillE (d : ExcellonDrillHit) : Expr :=
  mkApp4 (mkConst ``ExcellonDrillHit.mk) (mkIntE d.cxUm) (mkIntE d.cyUm)
    (mkNatLit d.drillUm) (mkBoolE d.isPlated)

private def mkGndPourE (gp : ExcisedGndPour) : Expr :=
  mkApp3 (mkConst ``ExcisedGndPour.mk) (mkNatLit gp.netId) (mkBoxE gp.pourBox)
    (mkListE (mkConst ``Box2DUm) (gp.antipadBoxes.map mkBoxE))

private def mkRoutedBoardE (b : RoutedPcbaBoard) : Expr :=
  mkAppN (mkConst ``RoutedPcbaBoard.mk)
    #[mkSchemE b.schem, mkNatLit b.boardWUm, mkNatLit b.boardHUm,
      mkListE (mkConst ``PlacedPcbaComp) (b.placedComps.map mkPlacedCompE),
      mkListE (mkConst ``Box2DUm) (b.mountingHoles.map mkBoxE),
      mkListE (mkConst ``PlacedWorldPad) (b.worldPads.map mkWorldPadE),
      mkListE (mkConst ``RoutedTraceSeg) (b.traces.map mkTraceSegE),
      mkListE (mkConst ``PlatedVia) (b.vias.map mkViaE),
      mkGndPourE b.gndPour,
      mkListE (mkConst ``ExcellonDrillHit) (b.drills.map mkDrillE),
      mkListE (mkConst ``LineSeg2DUm) (b.silkTopSegs.map mkLineSegE)]

private def addDefnChecked (declName : Name) (ty val : Expr) : MetaM Unit := do
  let env ← getEnv
  match env.addDeclCore 0 (.defnDecl {
    name := declName
    levelParams := []
    type := ty
    value := val
    hints := ReducibilityHints.regular 1
    safety := DefinitionSafety.safe
  }) none with
  | .ok env' => setEnv env'
  | .error _ => throwError "addDefnChecked failed for {declName}"

private def measureEqTrue (tag : Name) (e : Expr) (maxHb : Nat) (runKernel : Bool := true) (recLim : Nat := 65536) :
    MetaM (Bool × Nat × Nat × Nat) := do
  modify fun s => { s with cache := {} }
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let metaRes ←
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := maxHb * 1000, initHeartbeats := hb0, maxRecDepth := recLim }) do
        let ok ← Meta.withTransparency .all <| Meta.isDefEq e (mkConst ``Bool.true)
        pure (some ok))
      (fun _ => pure none)
  let hb1 ← IO.getNumHeartbeats
  let t1 ← IO.monoNanosNow
  let usedHb := (hb1 - hb0) / 1000
  let metaMs := (t1 - t0) / 1000000
  match metaRes with
  | some true =>
    if runKernel then
      let env ← getEnv
      let eqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) e (mkConst ``Bool.true)
      let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      let k0 ← IO.monoNanosNow
      let kres := env.addDeclCore 0 (.thmDecl { name := tag, levelParams := [], type := eqTy, value := pf }) none
      let k1 ← IO.monoNanosNow
      let kOk := match kres with | .ok _ => true | .error _ => false
      pure (kOk, usedHb, metaMs, (k1 - k0) / 1000000)
    else
      pure (true, usedHb, metaMs, 0)
  | _ =>
    pure (false, usedHb, metaMs, 0)

#eval show MetaM Unit from do
  -- Pre-materialize all 40 verified catalog SKUs once as literal OrderableCotsPart definitions
  for p in verifiedJlcpcbCatalog do
    addDefnChecked ((`_matSku).appendIndexAfter p.skuIndex) (mkConst ``OrderableCotsPart) (mkOrderablePartE p)

  let cases : List (String × SynthesizedSchematic) :=
    [ ("daq_41_comp", mkDaq41Schem)
    , ("daq_61_comp", mkDaq61Schem)
    , ("daq_82_comp", mkDaq82Schem)
    ]

  IO.println "CHECKONLY_JSON_BEGIN"
  IO.println "["
  let mut idx := 0
  for (label, schem) in cases do
    idx := idx + 1
    -- Pre-evaluate placeAndRoutePcbaBoard OUTSIDE the checked rfl proposition!
    let b := placeAndRoutePcbaBoard schem
    let boardDefName := (`_matBoard).appendIndexAfter idx
    let matT0 ← IO.monoNanosNow
    addDefnChecked boardDefName (mkConst ``RoutedPcbaBoard) (mkRoutedBoardE b)
    let matT1 ← IO.monoNanosNow
    let matMs := (matT1 - matT0) / 1000000
    let bE := mkConst boardDefName
    let sysE := mkConst ``sysDualRailMixedSignalDaq

    let nTop := (coTopItems b).length
    let nBot := (coBotItems b).length
    let nPrims := (boardBlindCuPrims b).length
    let maxTraceUm := b.traces.foldl (fun m tr => let l := traceLengthUm tr; if m < l then l else m) 0
    let gndContacts := (gndBotContactPoints b).length
    let gndC2sUohm := excisedGndMaxContactToSpineResUohm b
    let gndPairUohm := excisedGndMaxPairwiseResUohm b

    let (drcSwOk, drcSwHb, drcSwMs, drcSwKMs) ←
      measureEqTrue ((`_coDrcSw).appendIndexAfter idx) (mkApp (mkConst ``coDrcSweep) bE) 4000000 true 65536
    let (drcFullOk, drcFullHb, drcFullMs, drcFullKMs) ←
      measureEqTrue ((`_coDrcFull).appendIndexAfter idx) (mkApp (mkConst ``checkMultiLayerCopperDrcBool) bE) 4000000 true 65536
    let (lvsColOk, lvsColHb, lvsColMs, lvsColKMs) ←
      measureEqTrue ((`_coLvsCol).appendIndexAfter idx) (mkApp (mkConst ``checkBoardBlindLvsColoringBool) bE) 4000000 true 65536
    let (lvsSpOk, lvsSpHb, lvsSpMs, lvsSpKMs) ←
      measureEqTrue ((`_coLvsSp).appendIndexAfter idx) (mkApp (mkConst ``checkBoardBlindLvsSpanningBool) bE) 4000000 true 65536
    let (physOk, physHb, physMs, physKMs) ←
      measureEqTrue ((`_coPhys).appendIndexAfter idx) (mkApp2 (mkConst ``checkBoardProofBasedPhysicsBool) sysE bE) 4000000 true 65536
    let (gndOk, gndHb, gndMs, gndKMs) ←
      measureEqTrue ((`_coGnd).appendIndexAfter idx) (mkApp (mkConst ``checkExcisedGndPourConnectivityBool) bE) 4000000 true 65536

    let comma := if idx < cases.length then "," else ""
    let fields : List String := [
      s!"\"board\": \"{label}\"",
      s!"\"comps\": {b.placedComps.length}",
      s!"\"nets\": {b.schem.nets.length}",
      s!"\"board_w_um\": {b.boardWUm}",
      s!"\"board_h_um\": {b.boardHUm}",
      s!"\"m_top\": {nTop}",
      s!"\"m_bot\": {nBot}",
      s!"\"m_3d\": {nPrims}",
      s!"\"traces\": {b.traces.length}",
      s!"\"vias\": {b.vias.length}",
      s!"\"antipads\": {b.gndPour.antipadBoxes.length}",
      s!"\"max_trace_len_um\": {maxTraceUm}",
      s!"\"gnd_contacts\": {gndContacts}",
      s!"\"gnd_max_contact_to_spine_uohm\": {gndC2sUohm}",
      s!"\"gnd_max_pairwise_uohm\": {gndPairUohm}",
      s!"\"materialize_ms\": {matMs}",
      s!"\"drc_sweep_ok\": {drcSwOk}",
      s!"\"drc_sweep_hb\": {drcSwHb}",
      s!"\"drc_sweep_meta_ms\": {drcSwMs}",
      s!"\"drc_sweep_kernel_ms\": {drcSwKMs}",
      s!"\"drc_full_ok\": {drcFullOk}",
      s!"\"drc_full_hb\": {drcFullHb}",
      s!"\"drc_full_meta_ms\": {drcFullMs}",
      s!"\"drc_full_kernel_ms\": {drcFullKMs}",
      s!"\"lvs_col_ok\": {lvsColOk}",
      s!"\"lvs_col_hb\": {lvsColHb}",
      s!"\"lvs_col_meta_ms\": {lvsColMs}",
      s!"\"lvs_col_kernel_ms\": {lvsColKMs}",
      s!"\"lvs_span_ok\": {lvsSpOk}",
      s!"\"lvs_span_hb\": {lvsSpHb}",
      s!"\"lvs_span_meta_ms\": {lvsSpMs}",
      s!"\"lvs_span_kernel_ms\": {lvsSpKMs}",
      s!"\"phys_ok\": {physOk}",
      s!"\"phys_hb\": {physHb}",
      s!"\"phys_meta_ms\": {physMs}",
      s!"\"phys_kernel_ms\": {physKMs}",
      s!"\"excised_gnd_ok\": {gndOk}",
      s!"\"excised_gnd_hb\": {gndHb}",
      s!"\"excised_gnd_meta_ms\": {gndMs}",
      s!"\"excised_gnd_kernel_ms\": {gndKMs}"
    ]
    IO.println ("  {" ++ String.intercalate ", " fields ++ "}" ++ comma)
  IO.println "]"
  IO.println "CHECKONLY_JSON_END"
"""
    tmp_lean = Path("/tmp/tkp_checkonly_large_board_scaling.lean")
    tmp_lean.write_text(lean_script, encoding="utf-8")
    proc = subprocess.run(
        ["bash", "-c", f"ulimit -s unlimited && lake env lean -s 131072 {tmp_lean}"],
        cwd=str(REPO_ROOT),
        env=sub_env,
        capture_output=True,
        text=True,
        timeout=1800,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Check-only large-board scaling benchmark failed:\n{proc.stdout}\n{proc.stderr}")
    m = re.search(r"CHECKONLY_JSON_BEGIN\s*([\s\S]*?)\s*CHECKONLY_JSON_END", proc.stdout)
    assert m is not None, f"Could not find CHECKONLY_JSON markers in Lean output:\n{proc.stdout}"
    raw_rows: list[dict[str, Any]] = json.loads(m.group(1))
    rows: list[dict[str, Any]] = []
    for r in raw_rows:
        gate_hbs = [
            int(r["drc_sweep_hb"]),
            int(r["drc_full_hb"]),
            int(r["lvs_col_hb"]),
            int(r["lvs_span_hb"]),
            int(r["phys_hb"]),
            int(r["excised_gnd_hb"]),
        ]
        all_ok = all([
            bool(r["drc_sweep_ok"]),
            bool(r["drc_full_ok"]),
            bool(r["lvs_col_ok"]),
            bool(r["lvs_span_ok"]),
            bool(r["phys_ok"]),
            bool(r["excised_gnd_ok"]),
        ])
        max_hb = max(gate_hbs)
        rows.append({
            **r,
            "board_w_mm": round(int(r["board_w_um"]) / 1000.0, 2),
            "board_h_mm": round(int(r["board_h_um"]) / 1000.0, 2),
            "gnd_max_contact_to_spine_mohm": round(int(r["gnd_max_contact_to_spine_uohm"]) / 1000.0, 3),
            "gnd_max_pairwise_mohm": round(int(r["gnd_max_pairwise_uohm"]) / 1000.0, 3),
            "all_gates_ok": all_ok,
            "max_gate_hb": max_hb,
            "all_gates_under_200k_hb": max_hb <= 200000,
        })
    return {
        "methodology": "cold_cache_meta_isDefEq_heartbeats_plus_cpp_kernel_addDeclCore_ms_on_materialized_RoutedPcbaBoard",
        "component_sizes": [int(r["comps"]) for r in rows],
        "all_boards_all_gates_ok": all(r["all_gates_ok"] for r in rows),
        "all_boards_under_200k_hb": all(r["all_gates_under_200k_hb"] for r in rows),
        "boards": rows,
    }


# =============================================================================
# 5D. Industrial C MILP Solver (`lp_solve`) vs. Verified Primal-Dual / B&B / Greedy
# =============================================================================


def _detect_lpsolve_version(lpsolve_bin: str = "/usr/bin/lp_solve") -> str:
    proc = subprocess.run([lpsolve_bin, "-h"], capture_output=True, text=True, timeout=15)
    combined = proc.stdout + "\n" + proc.stderr
    m = re.search(r"lp_solve\s+version\s+([0-9][0-9A-Za-z._-]*)", combined, flags=re.IGNORECASE)
    return m.group(1) if m else "unknown"


def _extract_cand_active_skus(cand: dict[str, Any]) -> list[int]:
    raw = cand["active_skus"]
    if not raw:
        return []
    if isinstance(raw[0], bool):
        return [idx for idx, flag in enumerate(raw) if flag]
    return sorted({int(k) for k in raw})


def run_lpsolve_feeder_milp(
    stage_cands: list[list[dict[str, Any]]],
    fees: list[int],
    lpsolve_bin: str = "/usr/bin/lp_solve",
    repeats: int = 5,
) -> dict[str, Any]:
    """
    Formulate and solve the exact Mixed-Integer Facility-Location Feeder-Consolidation MIP
    using the real industrial C solver `/usr/bin/lp_solve`:
      - Binary x_{i}_{j} in {0, 1}: select candidate j in stage i (`sum_j x_{i}_{j} = 1`),
      - Binary y_{k} in {0, 1}: activate Extended feeder SKU k (`x_{i}_{j} - y_{k} <= 0`
        whenever candidate (i, j) uses Extended SKU k with `fees[k] > 0`),
      - Objective: `min sum_{i,j} u_{i,j} x_{i}_{j} + sum_k f_k y_{k}`.

    Times `repeats` (default 5) runs of `lp_solve`, parses the exact optimal objective and
    selected candidate indices, and cross-checks exact integer cost reconstruction.
    """
    resolved_bin = lpsolve_bin if Path(lpsolve_bin).is_file() else (shutil.which(lpsolve_bin) or lpsolve_bin)
    if not Path(resolved_bin).is_file():
        raise FileNotFoundError(f"lp_solve binary not found at {lpsolve_bin}")
    if not stage_cands or any(len(st) == 0 for st in stage_cands):
        raise ValueError("stage_cands must be a non-empty list of non-empty stage candidate lists")

    n_stages = len(stage_cands)
    fees_int = [int(f) for f in fees]
    cand_units: list[list[int]] = []
    cand_skus: list[list[list[int]]] = []
    for st in stage_cands:
        cand_units.append([int(c["unit_micro_usd"]) for c in st])
        cand_skus.append([_extract_cand_active_skus(c) for c in st])

    ext_skus = sorted({
        k
        for st_skus in cand_skus
        for sks in st_skus
        for k in sks
        if 0 <= k < len(fees_int) and fees_int[k] > 0
    })

    # Build lp_solve LP-format MIP model
    obj_terms: list[str] = []
    bin_vars: list[str] = []
    for i in range(n_stages):
        for j in range(len(stage_cands[i])):
            vname = f"x_{i}_{j}"
            bin_vars.append(vname)
            u_ij = cand_units[i][j]
            if u_ij != 0:
                obj_terms.append(f"{u_ij} {vname}")
    for k in ext_skus:
        yname = f"y_{k}"
        bin_vars.append(yname)
        obj_terms.append(f"{fees_int[k]} {yname}")
    if not obj_terms:
        obj_terms.append("0 x_0_0")

    lines: list[str] = ["min: " + " + ".join(obj_terms) + ";", ""]
    # One-hot stage selection constraints: sum_j x_{i,j} = 1
    for i in range(n_stages):
        lhs = " + ".join(f"x_{i}_{j}" for j in range(len(stage_cands[i])))
        lines.append(f"s_{i}: {lhs} = 1;")
    lines.append("")
    # Extended feeder linking constraints: y_k >= x_{i,j}  <=>  x_{i,j} - y_k <= 0
    n_link = 0
    for i in range(n_stages):
        for j in range(len(stage_cands[i])):
            for k in cand_skus[i][j]:
                if 0 <= k < len(fees_int) and fees_int[k] > 0:
                    lines.append(f"a_{i}_{j}_{k}: x_{i}_{j} - y_{k} <= 0;")
                    n_link += 1
    lines.append("")
    lines.append("bin " + ", ".join(bin_vars) + ";")
    lp_text = "\n".join(lines) + "\n"

    runs_ms: list[float] = []
    last_stdout = ""
    with tempfile.TemporaryDirectory(prefix="tkp_lpsolve_") as tmp_dir:
        lp_path = Path(tmp_dir) / "feeder_milp.lp"
        lp_path.write_text(lp_text, encoding="utf-8")
        for _ in range(max(1, repeats)):
            t0 = time.perf_counter()
            proc = subprocess.run([resolved_bin, str(lp_path)], capture_output=True, text=True, timeout=120)
            dt_ms = (time.perf_counter() - t0) * 1000.0
            if proc.returncode != 0:
                raise RuntimeError(
                    f"lp_solve failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            runs_ms.append(round(dt_ms, 3))
            last_stdout = proc.stdout

    m_obj = re.search(
        r"Value of objective function:\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)",
        last_stdout,
    )
    if m_obj is None:
        raise RuntimeError(f"Could not parse objective from lp_solve output:\n{last_stdout}")
    reported_obj = float(m_obj.group(1))

    var_vals: dict[str, float] = {}
    var_re = re.compile(r"^\s*([xy]_[0-9_]+)\s+([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*$")
    for ln in last_stdout.splitlines():
        mv = var_re.match(ln)
        if mv:
            var_vals[mv.group(1)] = float(mv.group(2))

    selected_indices: list[int] = []
    for i in range(n_stages):
        chosen = [j for j in range(len(stage_cands[i])) if var_vals.get(f"x_{i}_{j}", 0.0) > 0.5]
        if len(chosen) != 1:
            raise RuntimeError(f"Stage {i} did not select exactly 1 candidate in lp_solve output: {chosen}")
        selected_indices.append(chosen[0])

    active_y = [k for k in ext_skus if var_vals.get(f"y_{k}", 0.0) > 0.5]
    unit_total = sum(cand_units[i][j] for i, j in enumerate(selected_indices))
    used_ext = sorted({
        k
        for i, j in enumerate(selected_indices)
        for k in cand_skus[i][j]
        if 0 <= k < len(fees_int) and fees_int[k] > 0
    })
    if not set(used_ext).issubset(set(active_y)):
        raise RuntimeError(f"lp_solve linking violation: used_ext={used_ext}, active_y={active_y}")
    feeder_total = sum(fees_int[k] for k in used_ext)
    exact_opt_cost = unit_total + feeder_total
    if abs(reported_obj - float(exact_opt_cost)) > 1e-2:
        raise RuntimeError(
            f"lp_solve reported objective {reported_obj} disagrees with exact integer cost {exact_opt_cost}"
        )

    return {
        "solver": "lp_solve",
        "solver_version": _detect_lpsolve_version(resolved_bin),
        "num_stages": n_stages,
        "num_x_vars": sum(len(st) for st in stage_cands),
        "num_y_vars": len(ext_skus),
        "num_constraints": n_stages + n_link,
        "opt_cost_micro_usd": exact_opt_cost,
        "reported_obj_micro_usd": round(reported_obj, 4),
        "unit_cost_micro_usd": unit_total,
        "feeder_cost_micro_usd": feeder_total,
        "selected_indices": selected_indices,
        "active_ext_skus": used_ext,
        "median_ms": round(statistics.median(runs_ms), 3),
        "runs_ms": runs_ms,
    }


def _run_greedy_feeder_baseline(
    stage_cands: list[list[dict[str, Any]]],
    fees: list[int],
    repeats: int = 5,
) -> dict[str, Any]:
    """Independent per-stage greedy baseline on `(stage_cands, fees)` evaluated under true consolidated cost."""
    fees_int = [int(f) for f in fees]
    runs_ms: list[float] = []
    sel: list[int] = []
    total_cost = 0
    for _ in range(max(1, repeats)):
        t0 = time.perf_counter()
        cur_sel: list[int] = []
        unit_sum = 0
        union_skus: set[int] = set()
        for st in stage_cands:
            best_j = 0
            best_score = None
            for j, c in enumerate(st):
                sks = _extract_cand_active_skus(c)
                score = int(c["unit_micro_usd"]) + sum(fees_int[k] for k in sks if 0 <= k < len(fees_int))
                if best_score is None or score < best_score:
                    best_score = score
                    best_j = j
            cur_sel.append(best_j)
            chosen = st[best_j]
            unit_sum += int(chosen["unit_micro_usd"])
            union_skus.update(_extract_cand_active_skus(chosen))
        total_cost = unit_sum + sum(fees_int[k] for k in union_skus if 0 <= k < len(fees_int))
        sel = cur_sel
        runs_ms.append(round((time.perf_counter() - t0) * 1000.0, 4))
    return {
        "cost_micro_usd": total_cost,
        "selected_indices": sel,
        "median_ms": round(statistics.median(runs_ms), 4),
    }


def _lean_bool_list_lit(active_skus: list[int], n_skus: int) -> str:
    aset = set(active_skus)
    return "[" + ", ".join("true" if k in aset else "false" for k in range(n_skus)) + "]"


def _lean_cost_val_lit(cand: dict[str, Any], n_skus: int) -> str:
    u = int(cand["unit_micro_usd"])
    mask_lit = _lean_bool_list_lit(_extract_cand_active_skus(cand), n_skus)
    return f"{{ unitMicroUsd := {u}, activeSkus := {mask_lit} }}"


def certify_lpsolve_solutions_in_lean(
    sub_env: dict[str, str],
    instances_with_milp: list[dict[str, Any]],
) -> dict[str, dict[str, Any]]:
    """
    Feed `lp_solve`'s untrusted C primal solution (`selected_indices`) + dual feeder splits directly
    into Lean 4.15.0's `checkLagrangianDualCertifiedBool`, prove each instance's certificate theorem
    by `rfl`, measure cold-cache heartbeats + C++ kernel `addDeclCore` ms, and audit `CollectAxioms`
    to verify ZERO axioms (`axioms == []`)!
    """
    header = r"""
import Lean
import FieldLean.Hardware.TurnkeyPcbaFrontierBridges

open Lean AxiomaticCircuits.TurnkeyPcba

set_option maxRecDepth 65536
set_option maxHeartbeats 0

-- Zero-axiom dual feeder splitter (pure structural match, zero classical/Decidable axioms!)
def lpDualSplits (fees : List Nat) (optMasks : List SkuMask)
    (stageCands : List (List TurnkeyCostVal)) : List (List Nat) :=
  let baseSplits := computeUniformFeederDualSplits fees optMasks
  let stageUnionMasks : List SkuMask := stageCands.map fun cs =>
    cs.foldl (fun acc c => skuMaskUnion acc c.activeSkus) []
  let compSplits := computeUniformFeederDualSplits fees stageUnionMasks
  let optUnion := optMasks.foldl skuMaskUnion []
  let rec mergeRow (k : Nat) : List Nat → List Nat → List Nat
    | [], [] => []
    | a :: as, b :: bs =>
      (match optUnion.getD k false with | true => a | false => b) :: mergeRow (k + 1) as bs
    | a :: as, [] => a :: as
    | [], b :: bs => b :: bs
  let rec mergeAll : List (List Nat) → List (List Nat) → List (List Nat)
    | [], [] => []
    | r1 :: rs1, r2 :: rs2 => mergeRow 0 r1 r2 :: mergeAll rs1 rs2
    | r1 :: rs1, [] => r1 :: rs1
    | [], r2 :: rs2 => r2 :: rs2
  mergeAll baseSplits compSplits

private def collectAxiomsFor (env : Environment) (name : Name) : Array Name :=
  let ((_, st) : Unit × CollectAxioms.State) := ((CollectAxioms.collect name).run env).run {}
  st.axioms

private def measureCertEqTrue (tag : Name) (e : Expr) : MetaM (Bool × Nat × Nat × Nat) := do
  modify fun s => { s with cache := {} }
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let ok ← Meta.withTransparency .all <| Meta.isDefEq e (mkConst ``Bool.true)
  let hb1 ← IO.getNumHeartbeats
  let t1 ← IO.monoNanosNow
  let usedHb := (hb1 - hb0) / 1000
  let metaMs := (t1 - t0) / 1000000
  if ok then
    let env ← getEnv
    let eqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) e (mkConst ``Bool.true)
    let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    let k0 ← IO.monoNanosNow
    let kres := env.addDeclCore 0 (.thmDecl { name := tag, levelParams := [], type := eqTy, value := pf }) none
    let k1 ← IO.monoNanosNow
    let kOk := match kres with | .ok _ => true | .error _ => false
    pure (kOk, usedHb, metaMs, (k1 - k0) / 1000000)
  else
    pure (false, usedHb, metaMs, 0)
"""
    defs_blocks: list[str] = []
    eval_entries: list[str] = []
    for idx, item in enumerate(instances_with_milp):
        tag = str(item["case"])
        ident = re.sub(r"[^A-Za-z0-9_]", "_", tag)
        fees = [int(f) for f in item["fees"]]
        n_skus = len(fees)
        stage_cands = item["stage_cands"]
        sel = [int(j) for j in item["lpsolve"]["selected_indices"]]
        exp_cost = int(item["lpsolve"]["opt_cost_micro_usd"])

        fees_lit = "[" + ", ".join(str(f) for f in fees) + "]"
        stages_lit = "[\n    " + ",\n    ".join(
            "[" + ", ".join(_lean_cost_val_lit(c, n_skus) for c in st) + "]"
            for st in stage_cands
        ) + "\n  ]"
        sel_lit = "[" + ", ".join(_lean_cost_val_lit(stage_cands[i][sel[i]], n_skus) for i in range(len(stage_cands))) + "]"

        defs_blocks.append(f"""
def lpFees_{ident} : List Nat := {fees_lit}
def lpStageCands_{ident} : List (List TurnkeyCostVal) := {stages_lit}
def lpSelCands_{ident} : List TurnkeyCostVal := {sel_lit}
def lpSelMasks_{ident} : List SkuMask := lpSelCands_{ident}.map (·.activeSkus)
def lpPrimalCost_{ident} : Nat := turnkeyTotalMicroUsd lpFees_{ident} (combineCostList lpSelCands_{ident})
def lpDualAlloc_{ident} : List (List Nat) := lpDualSplits lpFees_{ident} lpSelMasks_{ident} lpStageCands_{ident}

theorem lp_cert_{ident} :
    checkLagrangianDualCertifiedBool lpFees_{ident} lpDualAlloc_{ident} lpStageCands_{ident} lpPrimalCost_{ident} = true := rfl
""")
        comma = "," if idx + 1 < len(instances_with_milp) else ""
        eval_entries.append(f"""
  do
    let env ← getEnv
    let axs := collectAxiomsFor env ``lp_cert_{ident}
    let axStr := "[" ++ String.intercalate ", " (axs.toList.map fun a => "\\"" ++ toString a ++ "\\"") ++ "]"
    let eCert := mkApp4 (mkConst ``checkLagrangianDualCertifiedBool)
      (mkConst ``lpFees_{ident}) (mkConst ``lpDualAlloc_{ident})
      (mkConst ``lpStageCands_{ident}) (mkConst ``lpPrimalCost_{ident})
    let (kOk, hb, metaMs, kMs) ← measureCertEqTrue `_lpCertCheck_{ident} eCert
    let dualLb := (sumDecoupledStageDualMinsOpt lpDualAlloc_{ident} lpStageCands_{ident}).getD 0
    let pCost := lpPrimalCost_{ident}
    IO.println s!"  \\"{tag}\\": \\{{\\"dual_certified_ok\\": {{kOk}}, \\"axiom_count\\": {{axs.size}}, \\"axioms\\": {{axStr}}, \\"zero_axioms\\": {{axs.isEmpty}}, \\"lean_recomputed_primal_micro_usd\\": {{pCost}}, \\"expected_milp_micro_usd\\": {exp_cost}, \\"cost_matches_milp\\": {{pCost == {exp_cost}}}, \\"dual_lb_micro_usd\\": {{dualLb}}, \\"zero_gap\\": {{pCost == dualLb}}, \\"cert_hb\\": {{hb}}, \\"cert_meta_ms\\": {{metaMs}}, \\"cert_kernel_ms\\": {{kMs}}}}{comma}"
""")

    lean_script = (
        header
        + "\n".join(defs_blocks)
        + "\n#eval show MetaM Unit from do\n  IO.println \"LPSOLVE_CERT_JSON_BEGIN\"\n  IO.println \"{\"\n"
        + "\n".join(eval_entries)
        + "\n  IO.println \"}\"\n  IO.println \"LPSOLVE_CERT_JSON_END\"\n"
    )
    tmp_lean = Path("/tmp/tkp_certify_lpsolve.lean")
    tmp_lean.write_text(lean_script, encoding="utf-8")
    proc = subprocess.run(
        ["bash", "-c", f"ulimit -s unlimited && lake env lean -s 131072 {tmp_lean}"],
        cwd=str(REPO_ROOT),
        env=sub_env,
        capture_output=True,
        text=True,
        timeout=300,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean zero-axiom certification of lp_solve output failed:\n{proc.stdout}\n{proc.stderr}")
    m = re.search(r"LPSOLVE_CERT_JSON_BEGIN\s*([\s\S]*?)\s*LPSOLVE_CERT_JSON_END", proc.stdout)
    assert m is not None, f"Could not find LPSOLVE_CERT_JSON markers:\n{proc.stdout}"
    certs: dict[str, dict[str, Any]] = json.loads(m.group(1))
    for item in instances_with_milp:
        tag = str(item["case"])
        c = certs[tag]
        assert c["dual_certified_ok"] is True, f"lp_solve dual certification failed on {tag}: {c}"
        assert c["zero_axioms"] is True and c["axiom_count"] == 0, f"Non-zero axioms on {tag}: {c}"
        assert c["cost_matches_milp"] is True, f"Cost mismatch on {tag}: {c}"
        assert c["zero_gap"] is True, f"Non-zero duality gap on {tag}: {c}"
    return certs


def run_milp_vs_verified_benchmark(
    sub_env: dict[str, str],
    milp_export: list[dict[str, Any]],
    lpsolve_bin: str = "/usr/bin/lp_solve",
    greedy_ref: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """
    Stage-5D: Compare real industrial C MILP solver (`lp_solve 5.5.2.5`, median of 5 runs) vs.
    Verified Self-Certified Primal-Dual vs. Verified Multi-Depth B&B vs. Exhaustive vs. Greedy
    across all 3 multi-stage instances (360-leaf PWM, 768-leaf DAQ, 1,536-leaf DAQ stress),
    verifying `$0.000` delta against Lean's exact global optimum AND zero-axiom Lean certification
    of `lp_solve`'s primal output via `checkLagrangianDualCertifiedBool`!
    """
    enriched: list[dict[str, Any]] = []
    for rec in milp_export:
        stage_cands = rec["stage_cands"]
        fees = rec["fees"]
        lp_res = run_lpsolve_feeder_milp(stage_cands, fees, lpsolve_bin=lpsolve_bin, repeats=5)
        greedy_py = _run_greedy_feeder_baseline(stage_cands, fees, repeats=5)
        lean_opt = int(rec["primal_cost_micro_usd"])
        delta_uusd = int(lp_res["opt_cost_micro_usd"]) - lean_opt
        assert delta_uusd == 0, (
            f"lp_solve optimum {lp_res['opt_cost_micro_usd']} != Lean exact optimum {lean_opt} on {rec['case']}"
        )
        enriched.append({
            "case": rec["case"],
            "fees": fees,
            "stage_cands": stage_cands,
            "rec": rec,
            "lpsolve": lp_res,
            "greedy_py": greedy_py,
            "delta_uusd": delta_uusd,
        })

    certs = certify_lpsolve_solutions_in_lean(sub_env, enriched)

    instances_out: list[dict[str, Any]] = []
    for item in enriched:
        tag = str(item["case"])
        rec = item["rec"]
        lp_res = item["lpsolve"]
        greedy_py = item["greedy_py"]
        cert = certs[tag]
        lean_opt = int(rec["primal_cost_micro_usd"])
        pd_ms = float(rec["dual_fastpath_ms"])
        bnb_ms = float(rec["recursive_bnb_ms"])
        exh_ms = float(rec["exhaustive_ms"])
        lp_ms = float(lp_res["median_ms"])
        instances_out.append({
            "case": tag,
            "n_skus": int(rec["n_skus"]),
            "stages": int(rec["stages"]),
            "stage_cand_counts": [len(st) for st in item["stage_cands"]],
            "total_leaves": int(rec["total_leaves"]),
            "milp_x_vars": int(lp_res["num_x_vars"]),
            "milp_y_vars": int(lp_res["num_y_vars"]),
            "milp_constraints": int(lp_res["num_constraints"]),
            "lean_exact_opt_micro_usd": lean_opt,
            "lpsolve": {
                **lp_res,
                "delta_vs_lean_micro_usd": item["delta_uusd"],
                "delta_vs_lean_usd": round(item["delta_uusd"] / 1e6, 6),
                "lean_dual_certified_ok": bool(cert["dual_certified_ok"]),
                "lean_dual_certified_zero_axioms": bool(cert["zero_axioms"]),
                "lean_dual_certified_axioms": cert["axioms"],
                "lean_dual_cert_hb": int(cert["cert_hb"]),
                "lean_dual_cert_meta_ms": int(cert["cert_meta_ms"]),
                "lean_dual_cert_kernel_ms": int(cert["cert_kernel_ms"]),
            },
            "verified_primal_dual": {
                "cost_micro_usd": lean_opt,
                "dual_lb_micro_usd": int(rec["dual_lb_micro_usd"]),
                "zero_gap": bool(rec["zero_gap"]),
                "dual_cert_ok": bool(rec["dual_cert_ok"]),
                "fastpath_ok": bool(rec["dual_fastpath_ok"]),
                "fastpath_ms": round(pd_ms, 3),
            },
            "verified_multidepth_bnb": {
                "cost_micro_usd": lean_opt,
                "ok": bool(rec["recursive_bnb_ok"]),
                "ms": round(bnb_ms, 3),
            },
            "verified_exhaustive": {
                "cost_micro_usd": lean_opt,
                "ok": bool(rec["exhaustive_ok"]),
                "ms": round(exh_ms, 3),
            },
            "greedy_per_stage": {
                "cost_micro_usd": int(greedy_py["cost_micro_usd"]),
                "lean_cost_micro_usd": int(rec.get("greedy_lean_cost_micro_usd", greedy_py["cost_micro_usd"])),
                "delta_vs_opt_micro_usd": int(greedy_py["cost_micro_usd"]) - lean_opt,
                "selected_indices": greedy_py["selected_indices"],
                "py_median_ms": greedy_py["median_ms"],
                "lean_ms": round(float(rec.get("greedy_lean_ms", 0.0)), 4),
            },
            "speedup_primal_dual_vs_lpsolve": round(lp_ms / pd_ms, 2) if pd_ms > 0 else None,
            "speedup_primal_dual_vs_bnb": round(bnb_ms / pd_ms, 2) if pd_ms > 0 else None,
            "speedup_bnb_vs_exhaustive": round(exh_ms / bnb_ms, 2) if bnb_ms > 0 else None,
        })

    return {
        "lpsolve_version": _detect_lpsolve_version(lpsolve_bin),
        "instance_count": len(instances_out),
        "all_exact_zero_delta": all(x["lpsolve"]["delta_vs_lean_micro_usd"] == 0 for x in instances_out),
        "all_lpsolve_lean_certified_zero_axioms": all(
            x["lpsolve"]["lean_dual_certified_ok"] and x["lpsolve"]["lean_dual_certified_zero_axioms"]
            for x in instances_out
        ),
        "greedy_suboptimality_reference": greedy_ref or {},
        "instances": instances_out,
    }


def run_lean_catalog_and_bnb_scaling(sub_env: dict[str, str]) -> dict[str, Any]:
    """
    Measure scaling of dynamic catalog validation (`allDistinctStr` O(N^2) vs `validCatalogInputBool`
    O(N log N)), end-to-end compilation `compileComplexSystemWithCatalog` across synthetic catalogs
    N in {40, 100, 250, 500, 1000, 2000} SKUs, and `subtreePrunedStageBnBAux` subtree pruning counts!
    """
    lean_script = r"""
import FieldLean.Hardware.TurnkeyPcbaComplexSystems
import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc
import FieldLean.Hardware.TurnkeyPcbaFrontierBridges

open AxiomaticCircuits.TurnkeyPcba

-- Generate a valid synthetic extended catalog of size N >= 40 preserving all 40 verified SKUs
-- plus (N - 40) unique high-cost decoy SKUs with distinct skuIndex and LCSC strings!
def makeSyntheticCatalog (targetN : Nat) : List OrderableCotsPart :=
  let base := verifiedJlcpcbCatalog
  match base with
  | [] => []
  | template :: _ =>
    let extraCount := targetN - base.length
    let rec go (k : Nat) (acc : List OrderableCotsPart) : List OrderableCotsPart :=
      match k with
      | 0 => acc
      | j + 1 =>
        let idx := base.length + j
        let p : OrderableCotsPart := {
          template with
          skuIndex := idx
          mpn := s!"SYN_R0603_EXT_{idx}"
          lcscPart := s!"C9{100000 + idx}"
          unitMicroUsd := 950000 + idx
          feederMicroUsd := 3000000
        }
        go j (p :: acc)
    base ++ go extraCount []

def timeMs (act : Nat → Bool) (reps : Nat := 1) : IO (Bool × Float) := do
  let mut ok := true
  let t0 ← IO.monoNanosNow
  for i in [:reps] do
    ok := ok && act i
  let t1 ← IO.monoNanosNow
  let dtMs := Float.ofNat (t1 - t0) / (1000000.0 * Float.ofNat reps)
  pure (ok, dtMs)

-- Count how many parents `subtreePrunedStageBnBAux` actually prunes vs exhaustive expansion,
-- plus verify the returned optimal turnkey cost!
def countSubtreePruned
    (expand : SynthesizedSchematic → List SynthesizedSchematic)
    (lb : SynthesizedSchematic → Nat)
    (valid : SynthesizedSchematic → Bool)
    (parents : List SynthesizedSchematic) : Nat × Nat × Nat × Nat :=
  let rec go (inc : Option SynthesizedSchematic) (ps : List SynthesizedSchematic)
      (prunedParents visitedChildren totalChildren : Nat) : Nat × Nat × Nat × Nat :=
    match ps with
    | [] =>
      let bestCost := match inc with | some b => schemDynamicTurnkeyCostMicroUsd b | none => 0
      (prunedParents, visitedChildren, totalChildren, bestCost)
    | p :: rest =>
      let ch := expand p
      let pruned :=
        match inc with
        | some best => Nat.ble (schemDynamicTurnkeyCostMicroUsd best) (lb p)
        | none => false
      if pruned then
        go inc rest (prunedParents + 1) visitedChildren (totalChildren + ch.length)
      else
        let inc' :=
          match inc with
          | some best => some (branchAndBoundMinDynamicSchemAux valid best ch)
          | none => branchAndBoundSelectMinDynamicSchem valid ch
        go inc' rest prunedParents (visitedChildren + ch.length) (totalChildren + ch.length)
  go none parents 0 0 0

def deterministicShuffle {α : Type} (xs : List α) : List α :=
  let rec splitAlt : List α → List α → List α → List α × List α
    | [], ev, od => (ev.reverse, od.reverse)
    | [x], ev, od => ((x :: ev).reverse, od.reverse)
    | x :: y :: rest, ev, od => splitAlt rest (x :: ev) (y :: od)
  let (ev, od) := splitAlt xs [] []
  od.reverse ++ ev

def makeCompetingMultiVendorCatalog (baseCat : List OrderableCotsPart)
    (nExtraBucks nExtraDownstream : Nat) : List OrderableCotsPart :=
  let extraBucks : List OrderableCotsPart :=
    (List.range nExtraBucks).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C116592") with
      | some bp =>
        { bp with
          skuIndex := 200 + j
          mpn := s!"BUCK_ALT_{j+1}"
          lcscPart := s!"C810{100 + j}"
          unitMicroUsd := bp.unitMicroUsd + (j + 1) * 750000
          feederMicroUsd := 3000000 } :: acc
      | none => acc) []
  let extraTimers : List OrderableCotsPart :=
    (List.range nExtraDownstream).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C395572") with
      | some tp =>
        { tp with
          skuIndex := 300 + j
          mpn := s!"TMR_ALT_{j+1}"
          lcscPart := s!"C820{100 + j}"
          unitMicroUsd := tp.unitMicroUsd + (j + 1) * 180000
          feederMicroUsd := if tp.feederMicroUsd > (j + 1) * 80000 then tp.feederMicroUsd - (j + 1) * 80000 else 1000000 } :: acc
      | none => acc) []
  let extraLdos : List OrderableCotsPart :=
    (List.range nExtraDownstream).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C6186") with
      | some lp =>
        { lp with
          skuIndex := 400 + j
          mpn := s!"LDO_ALT_{j+1}"
          lcscPart := s!"C830{100 + j}"
          unitMicroUsd := lp.unitMicroUsd + (j + 1) * 250000
          feederMicroUsd := 3000000 } :: acc
      | none => acc) []
  let extraOpamps : List OrderableCotsPart :=
    (List.range nExtraDownstream).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C7377") with
      | some op =>
        { op with
          skuIndex := 500 + j
          mpn := s!"OPA_ALT_{j+1}"
          lcscPart := s!"C840{100 + j}"
          unitMicroUsd := op.unitMicroUsd + (j + 1) * 300000
          feederMicroUsd := 3000000 } :: acc
      | none => acc) []
  baseCat ++ extraBucks ++ extraTimers ++ extraLdos ++ extraOpamps

-- Instrumented multi-depth mirror of `recursiveSortedStageBnBAux` counting exact pruned nodes
-- at EVERY stage depth (depth 0, depth 1, depth 2) and total visited leaves!
structure MultiDepthStats where
  inc : Option SynthesizedSchematic
  prunedD0 : Nat := 0
  prunedD1 : Nat := 0
  prunedD2 : Nat := 0
  visitedLeaves : Nat := 0

def runMultiDepthStats
    (ic : IndexedCotsCatalog) (valid : SynthesizedSchematic → Bool) (doSort : Bool) :
    Nat → List SystemGraphSpec → MultiDepthStats → List SynthesizedSchematic → MultiDepthStats
  | _, [], st, nodes =>
    let inc' := match st.inc with
      | some best => some (branchAndBoundMinDynamicSchemAux valid best nodes)
      | none => branchAndBoundSelectMinDynamicSchem valid nodes
    { st with inc := inc', visitedLeaves := st.visitedLeaves + nodes.length }
  | depth, stage :: rest, st, nodes =>
    let lbFn := match rest with
      | [] => stageParentLowerBound stage
      | _ :: _ => permanentCoreCostLowerBound
    let ordered := if doSort then sortByNatKeyAsc lbFn nodes else nodes
    let rec loop (cur : MultiDepthStats) : List SynthesizedSchematic → MultiDepthStats
      | [] => cur
      | p :: ps =>
        let pruned := match cur.inc with
          | some best => Nat.ble (schemDynamicTurnkeyCostMicroUsd best) (lbFn p)
          | none => false
        if pruned then
          let cur' :=
            if depth == 0 then { cur with prunedD0 := cur.prunedD0 + 1 }
            else if depth == 1 then { cur with prunedD1 := cur.prunedD1 + 1 }
            else { cur with prunedD2 := cur.prunedD2 + 1 }
          loop cur' ps
        else
          let next := runMultiDepthStats ic valid doSort (depth + 1) rest cur (expandStageOneStep ic stage p)
          loop next ps
    loop st ordered

-- Build a dense-indexed multi-vendor catalog (`skuIndex = 0 .. N-1` contiguous!) with genuine
-- Pareto-incomparable Basic-vs-Extended trade-offs in EVERY stage simultaneously:
--   * Stage 0 (Buck): `nExtraBucks` competing Extended Bucks (tiered unit cost + $3.00 feeder)
--   * Stage 1 (Sub-LDO): `nExtraLdos` competing Extended 3.3V LDOs with LOWER unit cost than Basic
--     AMS1117 ($0.045, $0 feeder) + $3.00 Extended feeder (genuinely Pareto-incomparable, never
--     dominated by `pruneSlotSubmodExact`!)
--   * Stage 2 (AFE / R_SK): `nExtraRes` competing Extended 10k 0.5% resistors with LOWER unit cost
--     than Basic C25804 ($0.0018, $0 feeder) + $3.00 Extended feeder (Pareto-incomparable!)
--   * Stage 3 (PWM / C_T): `nExtraCaps` competing Extended 10nF C0G caps with LOWER unit cost than
--     Basic C57112 ($0.0072, $0 feeder) + $3.00 Extended feeder (Pareto-incomparable!)
def makeDenseMultiVendorCatalog (baseCat : List OrderableCotsPart)
    (nExtraBucks nExtraLdos nExtraRes nExtraCaps : Nat) : List OrderableCotsPart :=
  let baseN := baseCat.length
  let extraBucks : List OrderableCotsPart :=
    (List.range nExtraBucks).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C116592") with
      | some bp =>
        { bp with
          skuIndex := baseN + j
          mpn := s!"BUCK_ALT_{j+1}"
          lcscPart := s!"C810{100 + j}"
          unitMicroUsd := bp.unitMicroUsd + (j + 1) * 750000
          feederMicroUsd := 3000000 } :: acc
      | none => acc) []
  let off1 := baseN + extraBucks.length
  let extraLdos : List OrderableCotsPart :=
    (List.range nExtraLdos).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C6186") with
      | some lp =>
        { lp with
          skuIndex := off1 + j
          mpn := s!"LDO_EXT_LOWU_{j+1}"
          lcscPart := s!"C830{100 + j}"
          isBasicJlcpcb := false
          unitMicroUsd := 35000 - j * 3000
          feederMicroUsd := 3000000 } :: acc
      | none => acc) []
  let off2 := off1 + extraLdos.length
  let extraRes : List OrderableCotsPart :=
    (List.range nExtraRes).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C25804") with
      | some rp =>
        { rp with
          skuIndex := off2 + j
          mpn := s!"RES10K_EXT_LOWU_{j+1}"
          lcscPart := s!"C840{100 + j}"
          isBasicJlcpcb := false
          unitMicroUsd := 1400 - j * 200
          feederMicroUsd := 3000000 } :: acc
      | none => acc) []
  let off3 := off2 + extraRes.length
  let extraCaps : List OrderableCotsPart :=
    (List.range nExtraCaps).foldr (fun j acc =>
      match baseCat.find? (fun p => p.lcscPart == "C57112") with
      | some cp =>
        { cp with
          skuIndex := off3 + j
          mpn := s!"C10N_EXT_LOWU_{j+1}"
          lcscPart := s!"C850{100 + j}"
          isBasicJlcpcb := false
          unitMicroUsd := 6000 - j * 500
          feederMicroUsd := 3000000 } :: acc
      | none => acc) []
  baseCat ++ extraBucks ++ extraLdos ++ extraRes ++ extraCaps

-- Complete dual-feasible SKU fee splitter:
-- * For SKUs active in `optMasks`, splits `f_k` uniformly across the optimal stages using `k`
--   (via `computeUniformFeederDualSplits`, closing complementary slackness identically!), AND
-- * For non-optimal competing SKUs (`f_k > 0`, inactive in `optMasks`), assigns `f_k` to the
--   stages whose candidate sets contain `k` (still satisfying `∑_i λ_{i,k} ≤ f_k` everywhere!).
def computeFullZeroGapDualSplits (fees : List Nat) (optMasks : List SkuMask)
    (stageCands : List (List TurnkeyCostVal)) : List (List Nat) :=
  let baseSplits := computeUniformFeederDualSplits fees optMasks
  let stageUnionMasks : List SkuMask := stageCands.map fun cs =>
    cs.foldl (fun acc c => skuMaskUnion acc c.activeSkus) []
  let compSplits := computeUniformFeederDualSplits fees stageUnionMasks
  let optUnion := optMasks.foldl skuMaskUnion []
  let rec mergeRow (k : Nat) : List Nat → List Nat → List Nat
    | [], [] => []
    | a :: as, b :: bs => (if optUnion.getD k false then a else b) :: mergeRow (k + 1) as bs
    | a :: as, [] => a :: as
    | [], b :: bs => b :: bs
  let rec mergeAll : List (List Nat) → List (List Nat) → List (List Nat)
    | [], [] => []
    | r1 :: rs1, r2 :: rs2 => mergeRow 0 r1 r2 :: mergeAll rs1 rs2
    | r1 :: rs1, [] => r1 :: rs1
    | [], r2 :: rs2 => r2 :: rs2
  mergeAll baseSplits compSplits

def denseFeederTable (cat : List OrderableCotsPart) : List Nat :=
  let maxIdx := cat.foldl (fun m p => if m < p.skuIndex then p.skuIndex else m) 0
  (List.range (maxIdx + 1)).map fun k =>
    match cat.find? (fun p => p.skuIndex == k) with
    | some p => p.feederMicroUsd
    | none => 0

def stageDeltaCostVal (parent child : SynthesizedSchematic) (droppedParentRefs : List String)
    (dropAddedJOut : Bool) : TurnkeyCostVal :=
  let nKept := (parent.components.filter fun c => !(droppedParentRefs.contains c.refDes)).length
  let added0 := child.components.drop nKept
  let added := if dropAddedJOut then added0.filter fun c => !(c.refDes.endsWith "_J_OUT") else added0
  partsListTurnkeyCost (added.map (·.part))

def natListToJson (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

def skuMaskActiveIndices (m : SkuMask) : List Nat :=
  let rec go (k : Nat) : SkuMask → List Nat
    | [] => []
    | b :: bs => if b then k :: go (k + 1) bs else go (k + 1) bs
  go 0 m

def costValToJson (c : TurnkeyCostVal) : String :=
  s!"\{\"unit_micro_usd\": {c.unitMicroUsd}, \"active_skus\": {natListToJson (skuMaskActiveIndices c.activeSkus)}}"

def stageCandsToJson (cs : List (List TurnkeyCostVal)) : String :=
  "[" ++ String.intercalate ", " (cs.map fun st => "[" ++ String.intercalate ", " (st.map costValToJson) ++ "]") ++ "]"

def greedyPickMinCostVal (fees : List Nat) : List TurnkeyCostVal → TurnkeyCostVal
  | [] => TurnkeyCostVal.zero
  | c0 :: cs =>
    cs.foldl (fun best c =>
      if turnkeyTotalMicroUsd fees c < turnkeyTotalMicroUsd fees best then c else best) c0

def greedyStageCandsCost (fees : List Nat) (stageCands : List (List TurnkeyCostVal)) : Nat :=
  let picked := stageCands.map (greedyPickMinCostVal fees)
  turnkeyTotalMicroUsd fees (combineCostList picked)

def main : IO Unit := do
  let sizes : List Nat := [40, 100, 250, 500, 1000, 2000, 4000]
  IO.println "SCALING_JSON_BEGIN"
  IO.println "{"
  IO.println "  \"catalog_scaling\": ["
  let mut idx := 0
  for n in sizes do
    idx := idx + 1
    let cat := makeSyntheticCatalog n
    let strs := cat.map (·.lcscPart)
    let (quadOk, quadMs) ← timeMs (fun i => allDistinctStr (if i == 999999 then [] else strs)) (if n <= 500 then 3 else 1)
    let (fastOk, fastMs) ← timeMs (fun i => validCatalogInputBool (if i == 999999 then [] else cat)) 3
    let (buckOk, buckMs) ← timeMs (fun i =>
      (compileComplexSystemWithCatalog (if i == 999999 then [] else cat) (.baseBoard specBuck12vTo5v1a0)).isSome) 1
    let (daqOk, daqMs) ← timeMs (fun i =>
      (compileComplexSystemWithCatalog (if i == 999999 then [] else cat) sysDualRailMixedSignalDaq).isSome) 1
    let ic := indexCatalogParts cat
    let buckCands := (enumerateIndexedBaseSpec ic specBuck12vTo5v1a0).length
    let comma := if idx < sizes.length then "," else ""
    IO.println s!"    \{\"n_skus\": {n}, \"buck_cands\": {buckCands}, \"quad_distinct_ok\": {quadOk}, \"quad_distinct_ms\": {quadMs}, \"fast_valid_cat_ok\": {fastOk}, \"fast_valid_cat_ms\": {fastMs}, \"compile_buck_ok\": {buckOk}, \"compile_buck_ms\": {buckMs}, \"compile_daq_ok\": {daqOk}, \"compile_daq_ms\": {daqMs}}{comma}"
  IO.println "  ],"

  -- Order-invariance B&B ablation on ascending, shuffled, and reverse-price-ordered multi-vendor catalogs
  -- using production `stageParentLowerBound`, `expandStageOneStep`, and `sortByNatKeyAsc`!
  let mvCatAsc := makeCompetingMultiVendorCatalog verifiedJlcpcbCatalog 12 4
  let mvCatShuf := deterministicShuffle mvCatAsc
  let mvCatRev := mvCatAsc.reverse
  let orderings : List (String × List OrderableCotsPart) :=
    [("ascending", mvCatAsc), ("shuffled", mvCatShuf), ("reverse", mvCatRev)]

  let pwmStage1Sys : SystemGraphSpec :=
    .digitalTimerChannel
      (.baseBoard (.dcPowerBoard
        { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
          vOutTolPermille := 35, iLoadMaxMa := 500, vRippleMaxMv := 45, tAmbMaxC := 45 }))
      1 { vInMinMv := 4800, vInMaxMv := 5200, vLogicMv := 5000
          fClockHz := 1000, freqTolPermille := 120, iGpioMaxMa := 25, tAmbMaxC := 45 }
  let afeStage1Sys : SystemGraphSpec :=
    .poweredAfeChannel
      (.baseBoard (.dcPowerBoard
        { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 3300
          vOutTolPermille := 35, iLoadMaxMa := 350, vRippleMaxMv := 45, tAmbMaxC := 45 }))
      1 { afeKind := .passiveTwinTNotch, fCharHz := 15915, z0Ohm := 1000
          attenPermille := 500, tolPermille := 120, vSupplyMv := 3300 }
  let daqStage1Sys : SystemGraphSpec :=
    .subLdoPostRail
      (.baseBoard (.dcPowerBoard
        { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
          vOutTolPermille := 35, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }))
      1 { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
          vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 }

  let bnbCases : List (String × SystemGraphSpec × SystemGraphSpec) :=
    [ ("dual_channel_pwm_stage1", pwmStage1Sys,
        match pwmStage1Sys with | .digitalTimerChannel p _ _ => p | _ => pwmStage1Sys)
    , ("cascaded_notch_afe_stage1", afeStage1Sys,
        match afeStage1Sys with | .poweredAfeChannel p _ _ => p | _ => afeStage1Sys)
    , ("dual_rail_daq_stage1", daqStage1Sys,
        match daqStage1Sys with | .subLdoPostRail p _ _ => p | _ => daqStage1Sys)
    ]

  IO.println "  \"subtree_bnb\": ["
  let mut bIdx := 0
  let totalBnb := bnbCases.length * orderings.length
  for (cname, fullSys, parSys) in bnbCases do
    for (ordName, cat) in orderings do
      bIdx := bIdx + 1
      let ic := indexCatalogParts cat
      let parents := enumerateIndexedSystemGraph ic parSys
      let lb := stageParentLowerBound fullSys
      let exp := expandStageOneStep ic fullSys
      let valid := checkComplexSchemValidWithCatalogBool cat fullSys
      let (prU, visU, totU, costU) := countSubtreePruned exp lb valid parents
      let (prS, visS, totS, costS) := countSubtreePruned exp lb valid (sortByNatKeyAsc lb parents)
      let liveCost := match synthesizeComplexSystemWithCatalog cat fullSys with
        | some s => schemDynamicTurnkeyCostMicroUsd s | none => 0
      let comma := if bIdx < totalBnb then "," else ""
      IO.println s!"    \{\"case\": \"{cname}\", \"order\": \"{ordName}\", \"parents\": {parents.length}, \"pruned_unsorted\": {prU}, \"visited_unsorted\": {visU}, \"pruned_sorted\": {prS}, \"visited_sorted\": {visS}, \"total_children\": {totS}, \"cost_unsorted\": {costU}, \"cost_sorted\": {costS}, \"cost_live\": {liveCost}, \"cost_match\": {(costU == costS) && (costS == liveCost)}}{comma}"
  IO.println "  ],"

  -- Multi-slot competing-SKU combinatorial stress test (live `sortedSubtreePrunedStageBnB` on
  -- `pwmStage1Sys` with Pareto-incomparable competing Bucks × competing Extended Timers in reverse order!)
  let compConfigs : List (Nat × Nat) := [(0, 0), (3, 2), (7, 3), (12, 4)]
  IO.println "  \"competing_sku_scaling\": ["
  let mut cIdx := 0
  for (nb, nd) in compConfigs do
    cIdx := cIdx + 1
    let cat := makeCompetingMultiVendorCatalog verifiedJlcpcbCatalog nb nd
    let catRev := cat.reverse
    let ic := indexCatalogParts catRev
    let parents := enumerateIndexedSystemGraph ic (match pwmStage1Sys with | .digitalTimerChannel p _ _ => p | _ => pwmStage1Sys)
    let lb := stageParentLowerBound pwmStage1Sys
    let exp := expandStageOneStep ic pwmStage1Sys
    let valid := checkComplexSchemValidWithCatalogBool catRev pwmStage1Sys
    let (prS, visS, totS, _costS) := countSubtreePruned exp lb valid (sortByNatKeyAsc lb parents)
    let (okS, msS) ← timeMs (fun i => (synthesizeComplexSystemWithCatalog (if i == 999999 then [] else catRev) pwmStage1Sys).isSome) 1
    let comma := if cIdx < compConfigs.length then "," else ""
    IO.println s!"    \{\"extra_bucks\": {nb}, \"extra_timers\": {nd}, \"n_skus\": {catRev.length}, \"parents\": {parents.length}, \"total_children\": {totS}, \"pruned_parents\": {prS}, \"visited_children\": {visS}, \"synth_ok\": {okS}, \"synth_ms\": {msS}}{comma}"
  IO.println "  ],"

  -- Heterogeneous cross-stage Extended-SKU feeder consolidation witness:
  -- Stage 0: Tight ±1.6% 5V Buck (forces 0.1% thin-film C107381 & C137401)
  -- Stage 1: 3.3V AMS1117 sub-LDO post-rail
  -- Stage 2: Precision ±5.5% 1592 Hz 3.3V Sallen-Key AFE (independently forces 0.1% thin-film C107381!)
  let hetBuckReq : PowerRegulatorReq :=
    { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
      vOutTolPermille := 16, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }
  let hetSubLdoReq : PowerRegulatorReq :=
    { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
      vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 }
  let hetAfeReq : AnalogFilterAfeReq :=
    { afeKind := .sallenKeyLowPass2ndOrder, fCharHz := 1592, z0Ohm := 10000
      attenPermille := 1000, tolPermille := 55, vSupplyMv := 3300 }
  let hetSys : SystemGraphSpec :=
    .poweredAfeChannel (.subLdoPostRail (.baseBoard (.dcPowerBoard hetBuckReq)) 1 hetSubLdoReq) 2 hetAfeReq
  let hetBuckOpt := synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard (.dcPowerBoard hetBuckReq))
  let hetAfeOpt := synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog (.baseBoard (.analogAfeBoard hetAfeReq))
  let hetCombOpt := compileComplexSystemWithCatalog verifiedJlcpcbCatalog hetSys
  let feederOf (sOpt : Option SynthesizedSchematic) : Nat :=
    match sOpt with
    | none => 0
    | some s =>
      let uniq := dynamicUniqueUsedParts (s.components.map (·.part))
      uniq.foldl (fun acc p => acc + p.feederMicroUsd) 0
  let fBuck := feederOf hetBuckOpt
  let fAfe := feederOf hetAfeOpt
  let fComb := match hetCombOpt with
    | none => 0
    | some bundle =>
      let uniq := dynamicUniqueUsedParts (bundle.routedBoard.schem.components.map (·.part))
      uniq.foldl (fun acc p => acc + p.feederMicroUsd) 0
  let hetComps := match hetCombOpt with | some b => b.routedBoard.placedComps.length | none => 0
  let hetTot := match hetCombOpt with | some b => schemDynamicTurnkeyCostMicroUsd b.routedBoard.schem | none => 0
  let sharedC107381 := match hetCombOpt with
    | none => false
    | some b =>
      let comps : List SynthesizedCompInst := b.routedBoard.schem.components
      let nBuck := (comps.filter (fun (c : SynthesizedCompInst) => (c.part.lcscPart == "C107381") && !(c.refDes.startsWith "S2_"))).length
      let nAfe := (comps.filter (fun (c : SynthesizedCompInst) => (c.part.lcscPart == "C107381") && (c.refDes.startsWith "S2_"))).length
      (nBuck >= 1) && (nAfe >= 1)
  IO.println s!"  \"heterogeneous_feeder_witness\": \{\"compiled\": {hetCombOpt.isSome}, \"comps\": {hetComps}, \"stage1_buck_feeder_micro_usd\": {fBuck}, \"stage2_afe_feeder_micro_usd\": {fAfe}, \"naive_feeder_micro_usd\": {fBuck + fAfe}, \"consolidated_feeder_micro_usd\": {fComb}, \"savings_micro_usd\": {(fBuck + fAfe) - fComb}, \"total_turnkey_micro_usd\": {hetTot}, \"shared_C107381_across_buck_and_afe\": {sharedC107381}},"

  -- 1. True Multi-Depth Recursive B&B Benchmark: Pareto-incomparable competing SKUs in EVERY stage simultaneously!
  -- (3, 2, 1, 1) yields 16 Buck roots -> 128 PWM leaves (3 stages) and 768 DAQ leaves (4 stages)!
  let mdCatAsc := makeDenseMultiVendorCatalog verifiedJlcpcbCatalog 3 2 1 1
  let mdCatShuf := deterministicShuffle mdCatAsc
  let mdCatRev := mdCatAsc.reverse
  let mdOrderings : List (String × List OrderableCotsPart) :=
    [("ascending", mdCatAsc), ("shuffled", mdCatShuf), ("reverse", mdCatRev)]
  let mdSystems : List (String × SystemGraphSpec) :=
    [ ("dual_channel_pwm_3stage", sysDualChannelMultiFreqPwm)
    , ("dual_rail_daq_4stage", sysDualRailMixedSignalDaq) ]
  IO.println "  \"multi_depth_bnb\": ["
  let mut mdIdx := 0
  let mdTot := mdSystems.length * mdOrderings.length
  for (sname, sys) in mdSystems do
    for (ordName, cat) in mdOrderings do
      mdIdx := mdIdx + 1
      let ic := indexCatalogParts cat
      let valid := checkComplexSchemValidWithCatalogBool cat sys
      let baseNodes := enumerateIndexedBaseSpec ic (systemBaseSpec sys)
      let chain := systemStageChain sys
      let allLeaves := enumerateIndexedSystemGraph ic sys
      let stU := runMultiDepthStats ic valid false 0 chain { inc := none } baseNodes
      let stS := runMultiDepthStats ic valid true  0 chain { inc := none } baseNodes
      let (okLive, msLive) ← timeMs (fun i => (synthesizeComplexSystemWithCatalog (if i == 999999 then [] else cat) sys).isSome) 1
      let (okExh, msExh) ← timeMs (fun i =>
        let c' := if i == 999999 then [] else cat
        (selectMinDynamicCostSchem ((enumerateSystemGraphWithCatalog c' sys).filter (checkComplexSchemValidWithCatalogBool c' sys))).isSome) 1
      let cU := match stU.inc with | some s => schemDynamicTurnkeyCostMicroUsd s | none => 0
      let cS := match stS.inc with | some s => schemDynamicTurnkeyCostMicroUsd s | none => 0
      let cLive := match synthesizeComplexSystemWithCatalog cat sys with | some s => schemDynamicTurnkeyCostMicroUsd s | none => 0
      let comma := if mdIdx < mdTot then "," else ""
      IO.println s!"    \{\"system\": \"{sname}\", \"order\": \"{ordName}\", \"n_skus\": {cat.length}, \"stage_depth\": {chain.length}, \"base_nodes\": {baseNodes.length}, \"total_leaves\": {allLeaves.length}, \"unsorted_visited_leaves\": {stU.visitedLeaves}, \"unsorted_pruned_d0\": {stU.prunedD0}, \"unsorted_pruned_d1\": {stU.prunedD1}, \"unsorted_pruned_d2\": {stU.prunedD2}, \"sorted_visited_leaves\": {stS.visitedLeaves}, \"sorted_pruned_d0\": {stS.prunedD0}, \"sorted_pruned_d1\": {stS.prunedD1}, \"sorted_pruned_d2\": {stS.prunedD2}, \"live_bnb_ok\": {okLive}, \"live_bnb_ms\": {msLive}, \"exhaustive_ok\": {okExh}, \"exhaustive_ms\": {msExh}, \"cost_unsorted\": {cU}, \"cost_sorted\": {cS}, \"cost_live\": {cLive}, \"cost_match\": {(cU == cS) && (cS == cLive)}}{comma}"
  IO.println "  ],"

  -- 2. Per-Stage Greedy Baseline vs. Exact Global Submodular Optimization:
  -- Heterogeneous 3-stage Buck (±1.6%) + sub-LDO (3.3V) + Ultra-Precision Sallen-Key AFE (±5.15%)
  -- with a competing 0.2% Extended 10k resistor (`C890010`, $0.011 unit < $0.014 for 0.1% `C107381`,
  -- both $3.00 feeder):
  --   * Independent Stage-0 Greedy picks `C890010` (0.2%, saves $0.003 unit on Buck!)
  --   * Stage-2 AFE (±5.15% with 5% C0G cap) MUST use 0.1% `C107381` (5.0%+0.1%=5.1% <= 5.15%,
  --     whereas 0.2% fails!), forcing a SECOND $3.00 Extended reel!
  --   * Exact global `synthesizeComplexSystemWithCatalog` shares `C107381` across BOTH stages,
  --     saving $2.997 net ($3.00 feeder minus $0.003 unit)!
  let greedyBuckReq : PowerRegulatorReq :=
    { vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
      vOutTolPermille := 18, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }
  let greedyLdoReq : PowerRegulatorReq :=
    { vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
      vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 }
  let greedyAfeReq : AnalogFilterAfeReq :=
    { afeKind := .sallenKeyLowPass2ndOrder, fCharHz := 1592, z0Ohm := 10000
      attenPermille := 1000, tolPermille := 54, vSupplyMv := 3300 }
  let greedySys : SystemGraphSpec :=
    .poweredAfeChannel (.subLdoPostRail (.baseBoard (.dcPowerBoard greedyBuckReq)) 1 greedyLdoReq) 2 greedyAfeReq
  let greedyCat : List OrderableCotsPart :=
    match verifiedJlcpcbCatalog.find? (fun p => p.lcscPart == "C107381") with
    | some rp =>
      verifiedJlcpcbCatalog ++
        [{ rp with
            skuIndex := verifiedJlcpcbCatalog.length
            mpn := "ARG03_10K_0P3PCT_ALT"
            lcscPart := "C890010"
            unitMicroUsd := 11000
            feederMicroUsd := 3000000
            tolPermille := 3 }]
    | none => verifiedJlcpcbCatalog
  let gIc := indexCatalogParts greedyCat
  let gStage0Opt := synthesizeComplexSystemWithCatalog greedyCat (.baseBoard (systemBaseSpec greedySys))
  let gStage1Sys := match greedySys with | .poweredAfeChannel p _ _ => p | _ => greedySys
  let gStage1Opt := match gStage0Opt with
    | some s0 =>
      let c1s := expandStageOneStep gIc gStage1Sys s0
      branchAndBoundSelectMinDynamicSchem (checkComplexSchemValidWithCatalogBool greedyCat gStage1Sys) c1s
    | none => none
  let gGreedyOpt := match gStage1Opt with
    | some s1 =>
      let c2s := expandStageOneStep gIc greedySys s1
      branchAndBoundSelectMinDynamicSchem (checkComplexSchemValidWithCatalogBool greedyCat greedySys) c2s
    | none => none
  let gExactOpt := synthesizeComplexSystemWithCatalog greedyCat greedySys
  let gGreedyCost := match gGreedyOpt with | some s => schemDynamicTurnkeyCostMicroUsd s | none => 0
  let gExactCost := match gExactOpt with | some s => schemDynamicTurnkeyCostMicroUsd s | none => 0
  let gGreedyFeeder := feederOf gGreedyOpt
  let gExactFeeder := feederOf gExactOpt
  IO.println s!"  \"greedy_vs_exact\": \{\"greedy_ok\": {gGreedyOpt.isSome}, \"exact_ok\": {gExactOpt.isSome}, \"greedy_total_micro_usd\": {gGreedyCost}, \"exact_total_micro_usd\": {gExactCost}, \"greedy_feeder_micro_usd\": {gGreedyFeeder}, \"exact_feeder_micro_usd\": {gExactFeeder}, \"exact_savings_micro_usd\": {gGreedyCost - gExactCost}},"

  -- 3. Live Self-Certifying Primal-Dual Fast-Path & Industrial MILP Export Benchmark (Algorithm 1, Line 1):
  -- Run `computeFullZeroGapDualSplits` + `checkLagrangianDualCertifiedBool` + `synthesizeComplexSystemWithDualHint`
  -- across 3 instances:
  --   (i)   360-leaf 3-stage PWM (`sysDualChannelMultiFreqPwm`),
  --   (ii)  768-leaf 4-stage DAQ (`sysDualRailMixedSignalDaq`),
  --   (iii) 1,536-leaf 4-stage DAQ stress instance (2x competing Buck candidates)!
  let pdCatPwm := makeDenseMultiVendorCatalog verifiedJlcpcbCatalog 4 2 1 2
  let pdCatDaq := makeDenseMultiVendorCatalog verifiedJlcpcbCatalog 3 2 1 1
  let pdCatDaqStress := makeDenseMultiVendorCatalog verifiedJlcpcbCatalog 7 2 1 1
  let benchPrimalDual (tag : String) (cat : List OrderableCotsPart) (sys : SystemGraphSpec) : IO (String × String) := do
    let ic := indexCatalogParts cat
    let fees := denseFeederTable cat
    let baseList := enumerateIndexedBaseSpec ic (systemBaseSpec sys)
    let chain := systemStageChain sys
    let totalLeaves := (enumerateIndexedSystemGraph ic sys).length
    let bestOpt := synthesizeComplexSystemWithCatalog cat sys
    match bestOpt with
    | none =>
      let err := s!"    \{\"case\": \"{tag}\", \"ok\": false}"
      pure (err, err)
    | some witness =>
      let wCost := schemDynamicTurnkeyCostMicroUsd witness
      let stage0Cands : List TurnkeyCostVal := baseList.map (fun s =>
        let kept := s.components.filter (fun c => c.refDes != "J_OUT")
        partsListTurnkeyCost (kept.map (·.part)))
      -- Choose cheapest Basic-first anchor (index 0 in ascending catalog)
      let anchor0 := match baseList.head? with | some b0 => b0 | none => witness
      let rec buildStageCands (prev : SynthesizedSchematic) : List SystemGraphSpec → List (List TurnkeyCostVal)
        | [] => []
        | st :: rest =>
          let dropRefs := match st with
            | .subLdoPostRail _ _ _ => ["J_OUT"]
            | .poweredAfeChannel _ _ _ => ["S1_J_OUT", "J_OUT"]
            | .digitalTimerChannel _ _ _ => ["J_OUT"]
            | _ => []
          let dropNextJOut := match st, rest with
            | .subLdoPostRail _ _ _, (.poweredAfeChannel _ _ _ :: _) => true
            | _, _ => false
          let children := expandStageOneStep ic st prev
          let cVals := children.map (fun ch => stageDeltaCostVal prev ch dropRefs dropNextJOut)
          -- Pick the minimum-standalone-cost child as next anchor (which matches the Basic/cheapest witness)
          let nextAnchor := match children.head? with | some c0 => c0 | none => prev
          cVals :: buildStageCands nextAnchor rest
      let stageCands : List (List TurnkeyCostVal) := stage0Cands :: buildStageCands anchor0 chain
      -- Pick the minimum-cost candidate mask in each stage (using full feeder fees) as `optMasks`
      let optMasks : List SkuMask := stageCands.map fun cs =>
        match cs with
        | [] => []
        | c0 :: rest =>
          let bestC := rest.foldl (fun b c =>
            if turnkeyTotalMicroUsd fees c < turnkeyTotalMicroUsd fees b then c else b) c0
          bestC.activeSkus
      let dualAlloc := computeFullZeroGapDualSplits fees optMasks stageCands
      let dualLb := (sumDecoupledStageDualMinsOpt dualAlloc stageCands).getD 0
      let certOk := checkLagrangianDualCertifiedBool fees dualAlloc stageCands wCost
      let hint := some (witness, fees, dualAlloc, stageCands)
      let (dualResOk, dualMs) ← timeMs (fun i =>
        let c' := cat.map fun p => { p with skuIndex := p.skuIndex + i - i }
        match synthesizeComplexSystemWithDualHint c' sys hint with
        | some s => schemDynamicTurnkeyCostMicroUsd s == wCost
        | none => false) 5
      let (bnbOk, bnbMs) ← timeMs (fun i =>
        let c' := cat.map fun p => { p with skuIndex := p.skuIndex + i - i }
        (synthesizeComplexSystemWithCatalog c' sys).isSome) 2
      let (exhOk, exhMs) ← timeMs (fun i =>
        let c' := cat.map fun p => { p with skuIndex := p.skuIndex + i - i }
        (selectMinDynamicCostSchem ((enumerateSystemGraphWithCatalog c' sys).filter (checkComplexSchemValidWithCatalogBool c' sys))).isSome) 1
      let greedyCost := greedyStageCandsCost fees stageCands
      let (_greedyOk, greedyMs) ← timeMs (fun i =>
        let f' := if i == 999999 then [] else fees
        greedyStageCandsCost f' stageCands == greedyCost) 5
      let pdRow := s!"    \{\"case\": \"{tag}\", \"n_skus\": {cat.length}, \"stages\": {stageCands.length}, \"total_leaves\": {totalLeaves}, \"primal_cost_micro_usd\": {wCost}, \"dual_lb_micro_usd\": {dualLb}, \"zero_gap\": {wCost == dualLb}, \"dual_cert_ok\": {certOk}, \"dual_fastpath_ok\": {dualResOk}, \"dual_fastpath_ms\": {dualMs}, \"recursive_bnb_ok\": {bnbOk}, \"recursive_bnb_ms\": {bnbMs}, \"exhaustive_ok\": {exhOk}, \"exhaustive_ms\": {exhMs}, \"greedy_lean_cost_micro_usd\": {greedyCost}, \"greedy_lean_ms\": {greedyMs}}"
      let milpRow := s!"    \{\"case\": \"{tag}\", \"n_skus\": {cat.length}, \"stages\": {stageCands.length}, \"total_leaves\": {totalLeaves}, \"primal_cost_micro_usd\": {wCost}, \"dual_lb_micro_usd\": {dualLb}, \"zero_gap\": {wCost == dualLb}, \"dual_cert_ok\": {certOk}, \"dual_fastpath_ok\": {dualResOk}, \"dual_fastpath_ms\": {dualMs}, \"recursive_bnb_ok\": {bnbOk}, \"recursive_bnb_ms\": {bnbMs}, \"exhaustive_ok\": {exhOk}, \"exhaustive_ms\": {exhMs}, \"greedy_lean_cost_micro_usd\": {greedyCost}, \"greedy_lean_ms\": {greedyMs}, \"fees\": {natListToJson fees}, \"stage_cands\": {stageCandsToJson stageCands}}"
      pure (pdRow, milpRow)
  let (pd1, m1) ← benchPrimalDual "dual_channel_pwm_pareto" pdCatPwm sysDualChannelMultiFreqPwm
  let (pd2, m2) ← benchPrimalDual "dual_rail_daq_pareto" pdCatDaq sysDualRailMixedSignalDaq
  let (pd3, m3) ← benchPrimalDual "dual_rail_daq_stress_1536" pdCatDaqStress sysDualRailMixedSignalDaq
  IO.println "  \"primal_dual_fastpath\": ["
  IO.println (pd1 ++ ",")
  IO.println (pd2 ++ ",")
  IO.println pd3
  IO.println "  ],"
  IO.println "  \"milp_export\": ["
  IO.println (m1 ++ ",")
  IO.println (m2 ++ ",")
  IO.println m3
  IO.println "  ],"

  -- 4. Stage-5E: Triple Adversarial Physics Mutation Kills (live against `checkBoardProofBasedPhysicsBool`):
  --   (a) Q = 5 Sallen-Key resonance (C_SK1=100nF C1525, C_SK2=1nF C1523) on powered_sallen_key & complex_dual_rail_daq
  --   (b) Broken unity-gain op-amp follower wiring (pin 6 reassigned off V_out to GND) on powered_sallen_key & complex_dual_rail_daq
  --   (c) Uncalibrated LDO (ldoPlantSpec := none) on ldo_3v3 & complex_dual_rail_daq
  let checkAdvHighQ (sys : SystemGraphSpec) : Bool × Bool :=
    match verifiedJlcpcbCatalog.find? (·.lcscPart == "C1525"),
          verifiedJlcpcbCatalog.find? (·.lcscPart == "C1523"),
          synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sys with
    | some c100n, some c1n, some s =>
      let nomOk := checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard s)
      let mutHighQ : SynthesizedSchematic :=
        { s with
          components := s.components.map fun c =>
            if c.refDes == "C_SK1" || c.refDes.endsWith "_C_SK1" then { c with part := c100n }
            else if c.refDes == "C_SK2" || c.refDes.endsWith "_C_SK2" then { c with part := c1n }
            else c }
      let mutOk := checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard mutHighQ)
      (nomOk, mutOk)
    | _, _, _ => (false, true)
  let checkAdvBrokenFollower (sys : SystemGraphSpec) : Bool × Bool :=
    match synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sys with
    | some s =>
      let nomOk := checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard s)
      let mutBroken : SynthesizedSchematic :=
        { s with
          components := s.components.map fun c =>
            match c.part.category with
            | .dualRailOpAmp _ _ =>
              { c with pinNets := c.pinNets.map fun (p, n) => if p == 6 then (6, 0) else (p, n) }
            | _ => c }
      let mutOk := checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard mutBroken)
      (nomOk, mutOk)
    | none => (false, true)
  let checkAdvUncalibLdo (sys : SystemGraphSpec) : Bool × Bool :=
    match synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sys with
    | some s =>
      let nomOk := checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard s)
      let mutUncalib : SynthesizedSchematic :=
        { s with
          components := s.components.map fun c =>
            match c.part.category with
            | .ldoFixedReg _ _ _ => { c with part := { c.part with ldoPlantSpec := none } }
            | _ => c }
      let mutOk := checkBoardProofBasedPhysicsBool sys (placeAndRoutePcbaBoard mutUncalib)
      (nomOk, mutOk)
    | none => (false, true)

  let (hqPskNom, hqPskMut) := checkAdvHighQ (.baseBoard specPoweredSallenKey1k6Hz)
  let (hqDaqNom, hqDaqMut) := checkAdvHighQ sysDualRailMixedSignalDaq
  let (bfPskNom, bfPskMut) := checkAdvBrokenFollower (.baseBoard specPoweredSallenKey1k6Hz)
  let (bfDaqNom, bfDaqMut) := checkAdvBrokenFollower sysDualRailMixedSignalDaq
  let (ulLdoNom, ulLdoMut) := checkAdvUncalibLdo (.baseBoard specLdo5vTo3v3_250ma)
  let (ulDaqNom, ulDaqMut) := checkAdvUncalibLdo sysDualRailMixedSignalDaq
  let allNomPass := hqPskNom && hqDaqNom && bfPskNom && bfDaqNom && ulLdoNom && ulDaqNom
  let allMutKilled := (!hqPskMut) && (!hqDaqMut) && (!bfPskMut) && (!bfDaqMut) && (!ulLdoMut) && (!ulDaqMut)
  let killedCnt :=
    (if !hqPskMut then 1 else 0) + (if !hqDaqMut then 1 else 0) +
    (if !bfPskMut then 1 else 0) + (if !bfDaqMut then 1 else 0) +
    (if !ulLdoMut then 1 else 0) + (if !ulDaqMut then 1 else 0)
  IO.println s!"  \"adversarial_kharitonov\": \{\"psk_nom_ok\": {hqPskNom}, \"psk_highQ_rejected\": {!hqPskMut}, \"daq_nom_ok\": {hqDaqNom}, \"daq_highQ_rejected\": {!hqDaqMut}},"
  IO.println s!"  \"adversarial_physics_mutations\": \{\"all_nominal_pass\": {allNomPass}, \"all_mutations_killed\": {allMutKilled}, \"total_mutations\": 6, \"killed_count\": {killedCnt}, \"mutations\": \{\"high_q_sallen_key_resonance\": \{\"powered_sallen_key\": \{\"nominal_ok\": {hqPskNom}, \"mutated_ok\": {hqPskMut}, \"killed\": {!hqPskMut}}, \"complex_dual_rail_daq\": \{\"nominal_ok\": {hqDaqNom}, \"mutated_ok\": {hqDaqMut}, \"killed\": {!hqDaqMut}}}, \"broken_opamp_unity_follower\": \{\"powered_sallen_key\": \{\"nominal_ok\": {bfPskNom}, \"mutated_ok\": {bfPskMut}, \"killed\": {!bfPskMut}}, \"complex_dual_rail_daq\": \{\"nominal_ok\": {bfDaqNom}, \"mutated_ok\": {bfDaqMut}, \"killed\": {!bfDaqMut}}}, \"uncalibrated_ldo_plant_spec\": \{\"ldo_3v3\": \{\"nominal_ok\": {ulLdoNom}, \"mutated_ok\": {ulLdoMut}, \"killed\": {!ulLdoMut}}, \"complex_dual_rail_daq\": \{\"nominal_ok\": {ulDaqNom}, \"mutated_ok\": {ulDaqMut}, \"killed\": {!ulDaqMut}}}}}"
  IO.println "}"
  IO.println "SCALING_JSON_END"
"""
    tmp_lean = Path("/tmp/tkp_scaling_bench.lean")
    tmp_lean.write_text(lean_script, encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", str(tmp_lean)],
        cwd=str(REPO_ROOT),
        env=sub_env,
        capture_output=True,
        text=True,
        timeout=600,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Catalog/B&B scaling benchmark failed:\n{proc.stdout}\n{proc.stderr}")
    m = re.search(r"SCALING_JSON_BEGIN\s*([\s\S]*?)\s*SCALING_JSON_END", proc.stdout)
    assert m is not None, f"Could not find SCALING_JSON markers:\n{proc.stdout}"
    data: dict[str, Any] = json.loads(m.group(1))
    adv_mut = data.get("adversarial_physics_mutations", {})
    assert adv_mut.get("all_nominal_pass") is True, f"Nominal physics failed in Stage-5E: {adv_mut}"
    assert adv_mut.get("all_mutations_killed") is True, f"Adversarial physics mutation escaped in Stage-5E: {adv_mut}"

    milp_export = data.pop("milp_export", [])
    if milp_export:
        data["milp_vs_verified"] = run_milp_vs_verified_benchmark(
            sub_env,
            milp_export,
            greedy_ref=data.get("greedy_vs_exact"),
        )
    return data


# =============================================================================
# Master Runner
# =============================================================================


def main() -> None:
    parser = argparse.ArgumentParser(description="Run FieldLean Turnkey PCBA full empirical benchmark suite.")
    parser.add_argument("--out-json", type=Path, default=Path("/tmp/tkp_bench_results.json"))
    parser.add_argument("--boards-dir", type=Path, default=Path("/tmp/tkp_paper_boards"))
    parser.add_argument("--discovery-json", type=Path, default=Path("/tmp/tkp_discovery.json"))
    parser.add_argument("--skip-kernel", action="store_true", help="Skip Lean kernel ablation/signoff timing")
    parser.add_argument("--only-kernel", action="store_true", help="Run only Stage 2/6 kernel benchmarks (signoff timings, 10-board DRC/LVS + ground corridor impedance, 41/61/82-comp check-only scaling) and merge into --out-json")
    parser.add_argument("--only-stage5", action="store_true", help="Run only Stage 5 (catalog/B&B/primal-dual scaling, lp_solve MILP vs verified, triple adversarial physics mutations) and merge into --out-json")
    args = parser.parse_args()

    sub_env = e2e._fab_subprocess_env()
    if args.only_stage5:
        print("[5/6] Running Stage 5 (catalog/B&B scaling, Stage-5D lp_solve MILP vs verified, Stage-5E triple adversarial physics kills)...", flush=True)
        catalog_scaling = run_lean_catalog_and_bnb_scaling(sub_env)
        payload = json.loads(args.out_json.read_text(encoding="utf-8")) if args.out_json.is_file() else {}
        payload["catalog_and_bnb_scaling"] = catalog_scaling
        stage5_dict = dict(payload.get("stage5", {}))
        stage5_dict["milp_vs_verified"] = catalog_scaling.get("milp_vs_verified", {})
        stage5_dict["adversarial_physics_mutations"] = catalog_scaling.get("adversarial_physics_mutations", {})
        payload["stage5"] = stage5_dict
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"[DONE] Merged Stage 5 results into {args.out_json}", flush=True)
        return

    if args.only_kernel:
        print("[6/6] Running Lean 4.15.0 per-module signoff check times, 10-board kernel DRC/LVS + Stage-2D ground corridor impedance & Stage-2C 41/61/82-comp check-only scaling...", flush=True)
        signoff_times = measure_lean_signoff_module_times(sub_env)
        kernel_ablation = run_lean_kernel_drc_lvs_ablation(sub_env)
        ground_corridor_impedance = build_ground_corridor_impedance_summary(kernel_ablation)
        checkonly_large_board_scaling = run_lean_checkonly_large_board_scaling(sub_env)
        payload = json.loads(args.out_json.read_text(encoding="utf-8")) if args.out_json.is_file() else {}
        payload["signoff_module_times"] = signoff_times
        payload["kernel_drc_lvs_ablation"] = kernel_ablation
        payload["ground_corridor_impedance"] = ground_corridor_impedance
        payload["checkonly_large_board_scaling"] = checkonly_large_board_scaling
        stage2_dict = dict(payload.get("stage2", {}))
        stage2_dict["kernel_drc_lvs_ablation"] = kernel_ablation
        stage2_dict["ground_corridor_impedance"] = ground_corridor_impedance
        stage2_dict["checkonly_large_board_scaling"] = checkonly_large_board_scaling
        payload["stage2"] = stage2_dict
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"[DONE] Merged Stage 2/6 kernel results into {args.out_json}", flush=True)
        return

    fab_bin = REPO_ROOT / ".lake" / "build" / "bin" / "field_lean_pcba_fab"
    assert fab_bin.is_file(), f"Missing {fab_bin}; run `lake build field_lean_pcba_fab` first."
    ngspice_bin = shutil.which("ngspice")
    assert ngspice_bin is not None, "ngspice not found on PATH"
    ng_ver = subprocess.run([ngspice_bin, "--version"], capture_output=True, text=True).stdout.splitlines()
    ngspice_version = next((ln.strip("* ") for ln in ng_ver if "ngspice-" in ln), "ngspice")
    base_catalog = e2e.load_verified_jlcpcb_catalog_from_lean()
    out_root = args.boards_dir
    if out_root.exists():
        shutil.rmtree(out_root)
    out_root.mkdir(parents=True, exist_ok=True)

    print("[1/6] Collecting exact 22-module Turnkey PCBA inventory...", flush=True)
    inventory = collect_module_inventory(args.discovery_json if args.discovery_json.is_file() else None)
    print(f"      {inventory['file_count']} files, {inventory['total_lines']} lines, "
          f"{inventory['total_pub_theorems_src']} pub + {inventory['total_priv_theorems_src']} priv "
          f"= {inventory['total_theorems_src']} thms, {inventory['total_defs_src']} defs", flush=True)

    print("[2/6] Compiling & timing all 14 boards + running nominal ngspice...", flush=True)
    boards_data: dict[str, dict[str, Any]] = {}
    board_dirs: dict[str, Path] = {}

    # 10 presets timed individually (3 runs each for stable median)
    for preset in e2e.ALL_PRESETS:
        bdir = out_root / preset
        cmd = [str(fab_bin), "--preset", preset, "--zip-jlcpcb", "--out-dir", str(bdir)]
        med_ms, raw_ms = _run_timed_cli(cmd, sub_env, repeats=3)
        res = e2e.verify_single_board_cam_and_spice(bdir, preset, ngspice_bin, input_catalog=base_catalog, require_jlcpcb_zip=True)
        geom = _extract_board_geometry_summary(bdir, res["cert"])
        boards_data[preset] = {
            "cli_median_ms": med_ms,
            "cli_runs_ms": raw_ms,
            "arch": res["cert"]["synthesized_architecture"],
            "geom": geom,
            "meas": res["meas"],
        }
        board_dirs[preset] = bdir
        print(f"      {preset:28s}: {med_ms:6.1f} ms | {geom['component_count']:2d} comps | "
              f"{geom['board_width_mm']:.1f}x{geom['board_height_mm']:.1f}mm | "
              f"${geom['total_turnkey_micro_usd']/1e6:.3f} | meas={len(res['meas'])}", flush=True)

    # 11. custom_power
    bdir_cp = out_root / "custom_power"
    med_ms, raw_ms = _run_timed_cli(
        [str(fab_bin), "--power-req", "9000", "13200", "3300", "35", "600", "45", "--zip-jlcpcb", "--out-dir", str(bdir_cp)],
        sub_env,
        repeats=3,
    )
    res_cp = e2e.verify_single_board_cam_and_spice(bdir_cp, "custom_power", ngspice_bin, input_catalog=base_catalog, require_jlcpcb_zip=True)
    boards_data["custom_power"] = {
        "cli_median_ms": med_ms,
        "cli_runs_ms": raw_ms,
        "arch": res_cp["cert"]["synthesized_architecture"],
        "geom": _extract_board_geometry_summary(bdir_cp, res_cp["cert"]),
        "meas": res_cp["meas"],
    }
    board_dirs["custom_power"] = bdir_cp

    # 12. buck_5v_cost_override
    ov_cat = {k: dict(v) for k, v in base_catalog.items()}
    ov_cat["C12891"] = {**ov_cat["C12891"], "unit_micro_usd": 5000, "feeder_micro_usd": 0}
    bdir_ov = out_root / "buck_5v_cost_override"
    med_ms, raw_ms = _run_timed_cli(
        [str(fab_bin), "--preset", "buck_5v", "--catalog-override-sku-cost", "C12891", "5000", "0", "--zip-jlcpcb", "--out-dir", str(bdir_ov)],
        sub_env,
        repeats=3,
    )
    res_ov = e2e.verify_single_board_cam_and_spice(bdir_ov, "buck_5v_cost_override", ngspice_bin, input_catalog=ov_cat, require_jlcpcb_zip=True)
    boards_data["buck_5v_cost_override"] = {
        "cli_median_ms": med_ms,
        "cli_runs_ms": raw_ms,
        "arch": res_ov["cert"]["synthesized_architecture"],
        "geom": _extract_board_geometry_summary(bdir_ov, res_ov["cert"]),
        "meas": res_ov["meas"],
    }
    board_dirs["buck_5v_cost_override"] = bdir_ov

    # 13. json_safe_3v3_600ma
    spec_json_p = out_root / "untrusted_power_spec.json"
    spec_json_p.write_text(
        json.dumps({
            "name": "json_safe_3v3_600ma",
            "power_req": {
                "vInMinMv": 9000, "vInMaxMv": 13200, "vOutTargetMv": 3300,
                "vOutTolPermille": 35, "iLoadMaxMa": 600, "vRippleMaxMv": 45, "tAmbMaxC": 45,
            },
            "catalog_overrides": [{"lcsc": "C12891", "unit_micro_usd": 5000, "feeder_micro_usd": 0}],
        }, indent=2),
        encoding="utf-8",
    )
    bdir_js = out_root / "json_safe_3v3_600ma"
    med_ms, raw_ms = _run_timed_cli(
        [str(fab_bin), "--spec-json", str(spec_json_p), "--zip-jlcpcb", "--out-dir", str(bdir_js)],
        sub_env,
        repeats=3,
    )
    res_js = e2e.verify_single_board_cam_and_spice(bdir_js, "custom_power", ngspice_bin, input_catalog=ov_cat, require_jlcpcb_zip=True)
    boards_data["json_safe_3v3_600ma"] = {
        "cli_median_ms": med_ms,
        "cli_runs_ms": raw_ms,
        "arch": res_js["cert"]["synthesized_architecture"],
        "geom": _extract_board_geometry_summary(bdir_js, res_js["cert"]),
        "meas": res_js["meas"],
    }
    board_dirs["json_safe_3v3_600ma"] = bdir_js

    # 14. user_custom_lean
    user_lean_p = out_root / "UserCustomTelemetryBoard.lean"
    e2e._build_user_custom_lean_spec_file(user_lean_p)
    user_cat = {k: dict(v) for k, v in base_catalog.items()}
    user_cat["C12891"] = {**user_cat["C12891"], "unit_micro_usd": 5000, "feeder_micro_usd": 0}
    user_cat["C116592"] = {**user_cat["C116592"], "unit_micro_usd": 175000, "feeder_micro_usd": 2500000}
    bdir_ul = out_root / "user_custom_lean"
    med_ms, raw_ms = _run_timed_cli(
        [str(fab_bin), "--lean-spec", str(user_lean_p), "--zip-jlcpcb", "--out-dir", str(bdir_ul)],
        sub_env,
        repeats=1,
    )
    res_ul = e2e.verify_single_board_cam_and_spice(bdir_ul, "user_custom_lean", ngspice_bin, input_catalog=user_cat, require_jlcpcb_zip=True)
    boards_data["user_custom_lean"] = {
        "cli_median_ms": med_ms,
        "cli_runs_ms": raw_ms,
        "arch": res_ul["cert"]["synthesized_architecture"],
        "geom": _extract_board_geometry_summary(bdir_ul, res_ul["cert"]),
        "meas": res_ul["meas"],
    }
    board_dirs["user_custom_lean"] = bdir_ul
    print("      All 14 boards compiled & nominal ngspice verified!", flush=True)

    print("[3/6] Running 5-board multi-corner/load-step stress, 3 fault kills, waveforms & feeder ablation...", flush=True)
    stress_results: dict[str, Any] = {}
    for sp in e2e.MULTI_CORNER_STRESS_PRESETS:
        stress_results[sp] = e2e.verify_multi_corner_and_load_transient_spice(board_dirs[sp], sp, ngspice_bin)
    fault_results = _collect_fault_injection_measurements(out_root, ngspice_bin)
    waveforms = _extract_spice_waveforms(out_root, ngspice_bin)
    feeder_ablation = compute_multistage_feeder_ablation(boards_data, base_catalog, user_cat)
    pcb_vectors = {
        "buck_5v": _extract_vector_pcb_geometry(board_dirs["buck_5v"]),
        "complex_dual_rail_daq": _extract_vector_pcb_geometry(board_dirs["complex_dual_rail_daq"]),
    }

    print("[4/6] Running independent third-party pygerber CAM validation across all 14 canonical + 4 arbitrary = 18 boards (162 layers)...", flush=True)
    arb_presets = ["arb_wheatstone_inst_amp", "arb_spi_i2c_bus", "arb_pi_lc_filter", "arb_window_comparator"]
    arbitrary_boards_data: dict[str, Any] = {}
    for ap in arb_presets:
        adir = out_root / ap
        med_ms, raw_ms = _run_timed_cli(
            [str(fab_bin), "--preset", ap, "--zip-jlcpcb", "--out-dir", str(adir)],
            sub_env,
            repeats=3,
        )
        cert = json.loads((adir / "signoff_certificate.json").read_text(encoding="utf-8"))
        sp = subprocess.run([ngspice_bin, "-b", str(adir / "board_post_layout.cir")], capture_output=True, text=True)
        assert sp.returncode == 0, f"ngspice failed on arbitrary preset {ap}: {sp.stderr}"
        geom = _extract_board_geometry_summary(adir, cert)
        geom["bom_skus"] = [r["JLCPCB Part # (LCSC)"].strip() for r in geom.pop("bom_rows")]
        arbitrary_boards_data[ap] = {
            "cli_median_ms": med_ms,
            "cli_runs_ms": raw_ms,
            "arch": cert.get("synthesized_architecture", "ArbitraryNetlist"),
            "geom": geom,
            "ngspice_ok": True,
        }
        board_dirs[ap] = adir
    pygerber_audit = run_pygerber_third_party_audit(board_dirs)
    print(f"      pygerber {pygerber_audit.get('pygerber_version')}: "
          f"{pygerber_audit.get('parsed_ok')}/{pygerber_audit.get('total_layers')} layers parsed, "
          f"all >=1mm keepout={pygerber_audit.get('all_edge_keepout_ge_1mm')}", flush=True)

    print("[4B/6] Running fair zero-subprocess C-API MILP (liblpsolve55.so) & external SA+A* PCB router baseline...", flush=True)
    fair_capi_milp = tcad_baselines.run_fair_capi_milp_suite(repeats=11, warmup=2)
    baseline_dirs = [str(board_dirs[p]) for p in list(e2e.ALL_PRESETS) + arb_presets]
    external_sa_astar_baseline = tcad_baselines.run_external_sa_astar_baseline(baseline_dirs)

    signoff_times: list[dict[str, Any]] = []
    kernel_ablation: list[dict[str, Any]] = []
    ground_corridor_impedance: dict[str, Any] = {}
    checkonly_large_board_scaling: dict[str, Any] = {}
    catalog_scaling: dict[str, Any] = {}
    if not args.skip_kernel:
        print("[5/6] Measuring dynamic catalog scaling (N=40..4000), Stage-5D lp_solve MILP vs verified & Stage-5E triple adversarial physics kills...", flush=True)
        catalog_scaling = run_lean_catalog_and_bnb_scaling(sub_env)
        print("[6/6] Running Lean 4.15.0 in-kernel DRC/LVS ablation, Stage-2D ground corridor impedance, Stage-2C 41/61/82-comp check-only scaling & signoff timings...", flush=True)
        signoff_times = measure_lean_signoff_module_times(sub_env)
        kernel_ablation = run_lean_kernel_drc_lvs_ablation(sub_env)
        ground_corridor_impedance = build_ground_corridor_impedance_summary(kernel_ablation)
        checkonly_large_board_scaling = run_lean_checkonly_large_board_scaling(sub_env)

    # Strip verbose bom_rows into compact summary for clean JSON size
    boards_compact = {}
    for k, v in boards_data.items():
        g = dict(v["geom"])
        g["bom_skus"] = [r["JLCPCB Part # (LCSC)"].strip() for r in g.pop("bom_rows")]
        boards_compact[k] = {**v, "geom": g}

    out_payload = {
        "ngspice_version": ngspice_version,
        "inventory": inventory,
        "boards": boards_compact,
        "arbitrary_boards": arbitrary_boards_data,
        "fair_capi_milp": fair_capi_milp,
        "external_sa_astar_baseline": external_sa_astar_baseline,
        "multi_corner_stress": stress_results,
        "fault_injection": fault_results,
        "feeder_ablation": feeder_ablation,
        "pygerber_audit": pygerber_audit,
        "catalog_and_bnb_scaling": catalog_scaling,
        "signoff_module_times": signoff_times,
        "kernel_drc_lvs_ablation": kernel_ablation,
        "ground_corridor_impedance": ground_corridor_impedance,
        "checkonly_large_board_scaling": checkonly_large_board_scaling,
        "stage2": {
            "kernel_drc_lvs_ablation": kernel_ablation,
            "ground_corridor_impedance": ground_corridor_impedance,
            "checkonly_large_board_scaling": checkonly_large_board_scaling,
        },
        "stage5": {
            "milp_vs_verified": catalog_scaling.get("milp_vs_verified", {}),
            "adversarial_physics_mutations": catalog_scaling.get("adversarial_physics_mutations", {}),
        },
        "waveforms": waveforms,
        "pcb_vectors": pcb_vectors,
    }
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(out_payload, indent=2), encoding="utf-8")
    print(f"[DONE] Wrote complete benchmark dataset to {args.out_json}", flush=True)


if __name__ == "__main__":
    main()
