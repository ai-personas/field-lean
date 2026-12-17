"""
pack_76_m177_grand_emergent_spice.py

Executes COTS `ngspice-39` Pack 76 (`B177_09`..`B177_12`) for FieldLean Module 177's
Grand Emergent Expansion (Theorems 177.51-177.70), strictly audits 100% PHYSICAL_COTS
compliance (zero behavioral, controlled, or switch `B/E/G/H/F/S/W` cards; pure physical
`V, I, R, L, C, D, Q, M` devices), validates all benchtop hardware assertions, and writes
`pack_76_summary.json` safely without polluting tracked git netlist directories.
"""

from __future__ import annotations
import json
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_76_m177_grand_emergent_spice"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_76_m177_grand_emergent"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_76_m177"


def classify_cir_scrutiny(cir_path: Path) -> str:
    """Exact element-card audit matching pack_75_m177_emergent_pattern_lemmas_spice.py and run_all_spice_benchmarks_v176.py."""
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
    """Strictly verifies only physical COTS V, I, R, L, C, D, Q, M cards exist outside .control."""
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
        assert lead not in {"B", "E", "G", "H", "F", "S", "W"}, (
            f"Forbidden behavioral/controlled/switch SPICE card on {cpath.name}:{lineno}: {ln}"
        )
        assert lead in {"V", "I", "R", "L", "C", "D", "Q", "M"}, (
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
        "B177_09_bott_duffin_transformerless_bridge_and_foster_slope_cots.cir",
        "B177_10_passive_braess_voltage_drop_and_cohn_tellegen_sensitivity_cots.cir",
        "B177_11_quarter_wave_inverter_vswr_and_2adj_vs_3short_lazarus_ceiling_cots.cir",
        "B177_12_adiabatic_staircase_and_cmos_3cap_charge_sharing_braid_cots.cir",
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

    # B177_09 Assertions: T177.59 Bott-Duffin Transformerless Bridge & T177.58 Foster Reactance Slope Positivity
    m09 = summary[netlists[0]]["metrics"]
    assert m09["RESULT_B177_09_BD_IDET_MAX_A"] < 1.0e-4
    assert m09["RESULT_B177_09_BD_IUNB_MAX_A"] > 0.020
    assert m09["RESULT_B177_09_BD_ZERR_MAX_PCT"] < 0.30
    for ftag in ("10KHZ", "50KHZ", "159KHZ", "500KHZ", "1MHZ"):
        assert m09[f"RESULT_B177_09_BD_IDET_{ftag}_A"] < 1.0e-4
        assert m09[f"RESULT_B177_09_BD_ZERR_{ftag}_PCT"] < 0.30
        assert m09[f"RESULT_B177_09_BD_ZRE_{ftag}_OHM"] > 50.0
    assert m09["RESULT_B177_09_FOSTER_SLOPE_BAND1_OHM_PER_KHZ"] > 0.0
    assert m09["RESULT_B177_09_FOSTER_SLOPE_BAND2_OHM_PER_KHZ"] > 0.0
    assert m09["RESULT_B177_09_FOSTER_SLOPE_BAND3_OHM_PER_KHZ"] > 0.0
    assert m09["RESULT_B177_09_FOSTER_X_B1_HI_OHM"] > m09["RESULT_B177_09_FOSTER_X_B1_LO_OHM"]
    assert m09["RESULT_B177_09_FOSTER_X_B2_HI_OHM"] > m09["RESULT_B177_09_FOSTER_X_B2_LO_OHM"]
    assert m09["RESULT_B177_09_FOSTER_X_B3_HI_OHM"] > m09["RESULT_B177_09_FOSTER_X_B3_LO_OHM"]

    # B177_10 Assertions: T177.63 Passive Braess Paradox, T177.60 Cohn-Tellegen Sensitivity & T177.64 Green's / Max Principle
    m10 = summary[netlists[1]]["metrics"]
    assert abs(m10["RESULT_B177_10_BRAESS_IIN_OPEN_MA"] - 16.0) < 1.0e-9
    assert abs(m10["RESULT_B177_10_BRAESS_VB_OPEN_V"] - 8.0) < 1.0e-9
    assert abs(m10["RESULT_B177_10_BRAESS_PLOAD_OPEN_MW"] - 64.0) < 1.0e-9
    assert abs(m10["RESULT_B177_10_BRAESS_IIN_RM200_MA"] - 22.0) < 1.0e-9
    assert abs(m10["RESULT_B177_10_BRAESS_VB_RM200_V"] - 6.0) < 1.0e-9
    assert abs(m10["RESULT_B177_10_BRAESS_PLOAD_RM200_MW"] - 36.0) < 1.0e-9
    assert m10["RESULT_B177_10_BRAESS_FORMULA_RM200_ERR_V"] < 1.0e-12
    assert abs(m10["RESULT_B177_10_BRAESS_IIN_RM80_MA"] - 23.5) < 1.0e-9
    assert abs(m10["RESULT_B177_10_BRAESS_VB_RM80_V"] - 5.5) < 1.0e-9
    assert abs(m10["RESULT_B177_10_BRAESS_PLOAD_RM80_MW"] - 30.25) < 1.0e-9
    assert m10["RESULT_B177_10_BRAESS_FORMULA_RM80_ERR_V"] < 1.0e-12
    assert m10["RESULT_B177_10_COHN_REL_ERR"] < 1.0e-12
    assert m10["RESULT_B177_10_GREEN_RECIP_ERR_V"] < 1.0e-14
    assert 0.0 < m10["RESULT_B177_10_MAXPRINC_VINT_MIN_V"] <= m10["RESULT_B177_10_MAXPRINC_VINT_MAX_V"] < m10["RESULT_B177_10_MAXPRINC_VDRIVE_V"]
    assert m10["RESULT_B177_10_MAXPRINC_MARGIN_LOW_V"] > 0.1
    assert m10["RESULT_B177_10_MAXPRINC_MARGIN_HIGH_V"] > 0.1

    # B177_11 Assertions: T177.67 Quarter-Wave Inverter / Smith-Chart Power & T177.65 Equal-Ceiling Lazarus Boost
    m11 = summary[netlists[2]]["metrics"]
    assert 397.0 < m11["RESULT_B177_11_QW_ZIN_25_OHM"] < 403.0
    assert 49.6 < m11["RESULT_B177_11_QW_ZIN_200_OHM"] < 50.4
    assert 99.2 < m11["RESULT_B177_11_HW_ZIN_25_OHM"] < 100.8
    assert m11["RESULT_B177_11_SMITH_BAL_ERR"] < 2.0e-3
    assert m11["RESULT_B177_11_SMITH_PWR_ERR"] < 2.0e-3
    assert 47.5 < m11["RESULT_B177_11_LAZ_2ADJ_V0_PK_V"] < 50.0
    assert 47.5 < m11["RESULT_B177_11_LAZ_3SHORT_V0_PK_V"] < 50.0
    assert m11["RESULT_B177_11_LAZ_2ADJ_VDC_V"] > 88.0
    assert m11["RESULT_B177_11_LAZ_3SHORT_VDC_V"] > 88.0
    assert m11["RESULT_B177_11_LAZ_2ADJ_VS_3SH_DIFF_PCT"] < 2.5
    assert 27.8 < m11["RESULT_B177_11_LAZ_1SHORT_V0_PK_V"] < 29.2
    assert 2.75 < m11["RESULT_B177_11_LAZ_2ADJ_TO_1SH_PWR_RATIO"] < 3.15
    assert m11["RESULT_B177_11_LAZ_2ANTI_V0_PK_V"] < 0.055

    # B177_12 Assertions: T177.68 Adiabatic Staircase Charging & T177.69 CMOS 3-Capacitor Yang-Baxter Braid
    m12 = summary[netlists[3]]["metrics"]
    assert 497.0 < m12["RESULT_B177_12_ADIAB_EDISS_N1_UJ"] < 503.0
    assert 123.5 < m12["RESULT_B177_12_ADIAB_EDISS_N4_UJ"] < 126.5
    assert 61.5 < m12["RESULT_B177_12_ADIAB_EDISS_N8_UJ"] < 63.5
    assert 3.95 < m12["RESULT_B177_12_ADIAB_RATIO_N1_TO_N4"] < 4.05
    assert 7.90 < m12["RESULT_B177_12_ADIAB_RATIO_N1_TO_N8"] < 8.10
    assert 9.98 < m12["RESULT_B177_12_ADIAB_VFIN_N8_V"] < 10.01
    assert abs(m12["RESULT_B177_12_BRAID_A_V1_V"] - 3.75) < 0.02
    assert abs(m12["RESULT_B177_12_BRAID_A_V2_V"] - 3.75) < 0.02
    assert abs(m12["RESULT_B177_12_BRAID_A_V3_V"] - 2.50) < 0.02
    assert abs(m12["RESULT_B177_12_BRAID_B_V1_V"] - 5.00) < 0.02
    assert abs(m12["RESULT_B177_12_BRAID_B_V2_V"] - 2.50) < 0.02
    assert abs(m12["RESULT_B177_12_BRAID_B_V3_V"] - 2.50) < 0.02
    assert m12["RESULT_B177_12_BRAID_QA_ERR_PCT"] < 0.5
    assert m12["RESULT_B177_12_BRAID_QB_ERR_PCT"] < 0.5
    assert 171.0 < m12["RESULT_B177_12_BRAID_EA_UJ"] < 172.8
    assert 186.5 < m12["RESULT_B177_12_BRAID_EB_UJ"] < 188.5
    assert 1.23 < m12["RESULT_B177_12_BRAID_V1_GAP_V"] < 1.27
    assert 15.3 < m12["RESULT_B177_12_BRAID_EGAP_UJ"] < 15.9

    summary_out = PACK_DIR / "pack_76_summary.json" if PACK_DIR.name.endswith("_spice") else Path("/tmp/pack_76_summary.json")
    summary_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    total_cots = sum(item["cots_device_count"] for item in summary.values())
    print(f"PACK 76 COTS NGSPICE-39: 4/4 PASS (100% PHYSICAL_COTS, {total_cots} COTS devices, 0 B/E/G/H/F cards)")


if __name__ == "__main__":
    main()
