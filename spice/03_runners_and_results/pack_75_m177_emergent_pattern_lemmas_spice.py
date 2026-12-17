"""
pack_75_m177_emergent_pattern_lemmas_spice.py

Executes COTS `ngspice-39` Pack 75 (`B177_05`..`B177_08`) for FieldLean Module 177
(Theorems 177.36-177.50), strictly audits 100% PHYSICAL_COTS compliance (zero behavioral
or controlled `B/E/G/H/F` cards; pure physical `V, I, R, L, C, D, Q` devices), validates
all benchtop hardware assertions, and writes `pack_75_summary.json`.
"""

from __future__ import annotations
import json
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_75_m177_emergent_spice"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_75_m177_emergent"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_75_m177"


def classify_cir_scrutiny(cir_path: Path) -> str:
    """Exact element-card audit matching run_all_spice_benchmarks_v176.py (lines 123-152)."""
    in_control = False
    has_b = False
    has_hybrid = False
    for idx, raw_line in enumerate(cir_path.read_text(encoding="utf-8").splitlines()):
        s = raw_line.strip()
        if idx == 0 or not s or s.startswith("*") or s.startswith("+"):
            continue
        low = s.lower()
        if low.startswith(".control"):
            in_control = True
            continue
        if low.startswith(".endc"):
            in_control = False
            continue
        if in_control or s.startswith("."):
            continue
        lead = s[0].upper()
        if lead == "B":
            has_b = True
        elif lead in ("E", "G", "H", "F"):
            has_hybrid = True
    if has_b:
        return "BEHAVIORAL_EMULATION"
    if has_hybrid:
        return "HYBRID_ANALOG"
    return "PHYSICAL_COTS"


def assert_zero_behavioral_cards(cpath: Path) -> int:
    """Strictly verifies only physical COTS V, I, R, L, C, D, Q cards exist outside .control."""
    assert classify_cir_scrutiny(cpath) == "PHYSICAL_COTS", (
        f"{cpath.name} failed PHYSICAL_COTS classification!"
    )
    in_control = False
    device_count = 0
    for lineno, raw in enumerate(cpath.read_text(encoding="utf-8").splitlines(), start=1):
        ln = raw.strip()
        if not ln or ln.startswith("*"):
            continue
        low = ln.lower()
        if low.startswith(".control"):
            in_control = True
            continue
        if low.startswith(".endc"):
            in_control = False
            continue
        if in_control or ln.startswith(".") or ln.startswith("+"):
            continue
        lead = ln[0].upper()
        assert lead not in {"B", "E", "G", "H", "F"}, (
            f"Forbidden behavioral/controlled SPICE card on {cpath.name}:{lineno}: {ln}"
        )
        assert lead in {"V", "I", "R", "L", "C", "D", "Q"}, (
            f"Unexpected non-COTS SPICE card on {cpath.name}:{lineno}: {ln}"
        )
        device_count += 1
    assert device_count > 0, f"No physical COTS devices found in {cpath.name}"
    return device_count


def parse_results(stdout: str) -> dict[str, float]:
    out: dict[str, float] = {}
    for ln in stdout.splitlines():
        m = re.match(r"^\s*(RESULT_[A-Za-z0-9_]+)\s*=\s*([-+0-9.eE]+)\s*$", ln.strip())
        if m:
            out[m.group(1)] = float(m.group(2))
    return out


def main() -> None:
    netlists = [
        "B177_05_redheffer_mobius_ramsauer_tunneling_and_zobel_allfreq_diplexer.cir",
        "B177_06_cots_bjt_gyrator_c3_chiral_circulator_vs_c4_bipartite_beamformer.cir",
        "B177_07_holographic_dtn_calderon_cloak_and_blind_two_end_fault_locator.cir",
        "B177_08_optimal_matched_5x_overrail_50v_lazarus_boost_from_10v_rail.cir",
    ]
    summary: dict[str, dict] = {}
    for cname in netlists:
        cpath = PACK_DIR / cname
        cots_devices = assert_zero_behavioral_cards(cpath)
        res = subprocess.run(
            [shutil.which("ngspice") or "ngspice", "-b", str(cpath)],
            capture_output=True,
            text=True,
            check=True,
        )
        metrics = parse_results(res.stdout)
        assert metrics, f"No RESULT_* metrics parsed from {cname}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        summary[cname] = {
            "status": "PASS",
            "scrutiny_tier": "PHYSICAL_COTS",
            "cots_device_count": cots_devices,
            "behavioral_beghf_count": 0,
            "metrics": metrics,
        }

    # B177_05 Assertions: T177.38 Ramsauer-Townsend Tunneling & T177.45 All-Frequency Zobel Diplexer
    m05 = summary[netlists[0]]["metrics"]
    assert m05["RESULT_B177_05_SINGLE_REFL_PCT"] > 75.0
    assert m05["RESULT_B177_05_RAMSAUER_S11_MAG"] < 0.01
    assert m05["RESULT_B177_05_RAMSAUER_TRANS_PCT"] > 99.0
    assert 99.8 < m05["RESULT_B177_05_ZOBEL_ZIN_MIN_OHM"] <= m05["RESULT_B177_05_ZOBEL_ZIN_MAX_OHM"] < 100.2
    assert m05["RESULT_B177_05_ZOBEL_ZIN_MAX_DEV_OHM"] < 0.2
    assert m05["RESULT_B177_05_ZOBEL_PHASE_MAX_DEG"] < 0.2
    assert m05["RESULT_B177_05_ZOBEL_PBAL_MAX_ERR_W"] < 1.0e-9
    for zkey in (
        "RESULT_B177_05_ZOBEL_ZIN_1KHZ_OHM",
        "RESULT_B177_05_ZOBEL_ZIN_50KHZ_OHM",
        "RESULT_B177_05_ZOBEL_ZIN_159KHZ_OHM",
        "RESULT_B177_05_ZOBEL_ZIN_1MHZ_OHM",
        "RESULT_B177_05_ZOBEL_ZIN_10MHZ_OHM",
    ):
        assert 99.8 < m05[zkey] < 100.2

    # B177_06 Assertions: T177.39 COTS BJT C3 Chiral Circulator & T177.40 C4 Bipartite Beamformer
    m06 = summary[netlists[1]]["metrics"]
    assert 0.485 < m06["RESULT_B177_06_C3_V0_V"] < 0.515
    assert 0.485 < m06["RESULT_B177_06_C3_V1_V"] < 0.515
    assert m06["RESULT_B177_06_C3_ISO_RATIO"] > 25.0
    assert m06["RESULT_B177_06_C3_ISO_DB"] > 28.0
    assert 0.585 < m06["RESULT_B177_06_C4_V0_V"] < 0.615
    assert 0.194 < m06["RESULT_B177_06_C4_V1_V"] < 0.206
    assert 0.390 < m06["RESULT_B177_06_C4_V2_V"] < 0.410
    assert 0.194 < m06["RESULT_B177_06_C4_V3_V"] < 0.206
    assert m06["RESULT_B177_06_C4_NEIGHBOR_ASYM_PCT"] < 2.0
    assert 178.0 < m06["RESULT_B177_06_C4_NEIGHBOR_PHASE_DEG"] < 182.0
    assert 1.96 < m06["RESULT_B177_06_C4_ANTIPODAL_V_RATIO"] < 2.04
    assert 3.85 < m06["RESULT_B177_06_C4_ANTIPODAL_P_RATIO"] < 4.15

    # B177_07 Assertions: T177.43 Calderon DtN Cloak, T177.44 Blind Fault Locator & T177.48 Wheatstone Gap
    m07 = summary[netlists[2]]["metrics"]
    assert m07["RESULT_B177_07_DTN_MAX_REL_ERR"] < 1.0e-5
    assert m07["RESULT_B177_07_DTN_VHUB_DIFF_V"] < 1.0e-9
    assert abs(m07["RESULT_B177_07_FAULT_X_EST_RF50"] - 7.0) < 1.0e-5
    assert abs(m07["RESULT_B177_07_FAULT_RF_EST_50_OHM"] - 50.0) < 1.0e-3
    assert abs(m07["RESULT_B177_07_FAULT_X_EST_RF5000"] - 7.0) < 1.0e-5
    assert abs(m07["RESULT_B177_07_FAULT_RF_EST_5000_OHM"] - 5000.0) < 1.0e-1
    assert 1.224 < m07["RESULT_B177_07_WHEAT_UNBAL_GAP_MS"] < 1.227
    assert m07["RESULT_B177_07_WHEAT_UNBAL_FORMULA_ERR_S"] < 1.0e-11
    assert m07["RESULT_B177_07_WHEAT_BAL_GAP_ABS_S"] < 1.0e-11

    # B177_08 Assertions: T177.49 Optimal Conjugate-Matched 5x Over-Rail 50V Lazarus Boost
    m08 = summary[netlists[3]]["metrics"]
    assert m08["RESULT_B177_08_0SHORT_V0_PK_V"] < 0.05
    assert 1.95 < m08["RESULT_B177_08_0SHORT_PIN_W"] < 2.05
    assert m08["RESULT_B177_08_3SHORT_XOPT1000_V0_PK_V"] > 45.0
    assert m08["RESULT_B177_08_3SHORT_XOPT1000_V0_PK_V"] > m08["RESULT_B177_08_3SHORT_X300_V0_PK_V"]
    assert m08["RESULT_B177_08_3SHORT_XOPT1000_V0_PK_V"] > m08["RESULT_B177_08_3SHORT_X3000_V0_PK_V"]
    assert 26.5 < m08["RESULT_B177_08_3SHORT_X300_V0_PK_V"] < 28.0
    assert 29.0 < m08["RESULT_B177_08_3SHORT_X3000_V0_PK_V"] < 30.5
    assert m08["RESULT_B177_08_3SHORT_XOPT_VDC_V"] > 85.0
    assert m08["RESULT_B177_08_4SHORT_V0_PK_V"] < 0.05
    assert m08["RESULT_B177_08_4SHORT_PIN_MW"] < 5.0

    summary_target = (PACK_DIR / "pack_75_summary.json") if PACK_DIR.name.endswith("_spice") else (Path("/tmp") / "pack_75_summary.json")
    summary_target.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    total_cots = sum(item["cots_device_count"] for item in summary.values())
    print(f"PACK 75 COTS NGSPICE-39: 4/4 PASS (100% PHYSICAL_COTS, {total_cots} COTS devices, 0 B/E/G/H/F cards)")


if __name__ == "__main__":
    main()
