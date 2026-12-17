"""
pack_77_m177_casimir_zpe_spice.py

Executes COTS `ngspice-39` Pack 77 (`B177_13`..`B177_16`) for FieldLean Module 177's
Zero-Point Energy, Casimir/Boyer Repulsive Anti-Stiction, Seeger-Crary MEMS Guard,
Casimir-Zobel EMI Recycler, Sub-Ambient Gyrator Cold Damping, and Passive Bennet
Elastance Harvester expansion (Theorems 177.71-177.80), strictly audits 100%
PHYSICAL_COTS compliance (zero behavioral, controlled, or switch `B/E/G/H/F/S/W`
cards; pure physical `V, I, R, L, C, D, Q, M` devices), validates all benchtop
hardware assertions, and writes `pack_77_summary.json` safely.
"""

from __future__ import annotations
import json
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_77_m177_casimir_zpe_spice"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_77_m177_casimir_zpe"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_77_m177"


def classify_cir_scrutiny(cir_path: Path) -> str:
    """Exact element-card audit matching pack_76_m177_grand_emergent_spice.py and run_all_spice_benchmarks_v176.py."""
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
        "B177_13_boyer_pec_pmc_cavity_spectrum_and_seeger_crary_mems_guard_cots.cir",
        "B177_14_casimir_zobel_mode_exclusion_emi_recycling_harvester_cots.cir",
        "B177_15_isothermal_nyquist_zero_transfer_vs_gyrator_sub_ambient_cold_damping_cots.cir",
        "B177_16_elastance_squeeze_and_passive_bennet_cmos_charge_doubler_cots.cir",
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

    # B177_13 Assertions: T177.72-T177.73 Boyer PEC-PMC vs PEC-PEC Waveguide Spectrum & T177.74 Seeger-Crary MEMS Guard
    m13 = summary[netlists[0]]["metrics"]
    assert 30800.0 < m13["RESULT_B177_13_F_PEC1_HZ"] < 31600.0
    assert 1.97 < m13["RESULT_B177_13_RATIO_PEC2_TO_PEC1"] < 2.02
    assert 2.93 < m13["RESULT_B177_13_RATIO_PEC3_TO_PEC1"] < 3.02
    assert abs(m13["RESULT_B177_13_RATIO_BOYER1_TO_PEC1"] - 0.500) < 0.005  # < 1% error!
    assert m13["RESULT_B177_13_BOYER1_ERR_PCT"] < 1.0
    assert 1.48 < m13["RESULT_B177_13_RATIO_BOYER2_TO_PEC1"] < 1.52
    assert 2.45 < m13["RESULT_B177_13_RATIO_BOYER3_TO_PEC1"] < 2.52
    # Unguarded MEMS peaks at x/d0 = 2/3 and collapses downward below 2/3 (pull-in instability!)
    assert m13["RESULT_B177_13_VREQ_UNG_090_V"] < m13["RESULT_B177_13_VREQ_UNG_070_V"] < m13["RESULT_B177_13_VREQ_UNG_667_V"]
    assert m13["RESULT_B177_13_VREQ_UNG_667_V"] > m13["RESULT_B177_13_VREQ_UNG_050_V"] > m13["RESULT_B177_13_VREQ_UNG_030_V"] > m13["RESULT_B177_13_VREQ_UNG_010_V"]
    assert m13["RESULT_B177_13_UNG_PULLIN_COLLAPSE_V"] > 2.80
    # Seeger-Crary series guard C_s = 45 pF (< C0/2): strictly monotonically increasing across entire stroke 0.9 -> 0.1!
    assert (
        m13["RESULT_B177_13_VREQ_GRD_090_V"]
        < m13["RESULT_B177_13_VREQ_GRD_070_V"]
        < m13["RESULT_B177_13_VREQ_GRD_667_V"]
        < m13["RESULT_B177_13_VREQ_GRD_050_V"]
        < m13["RESULT_B177_13_VREQ_GRD_030_V"]
        < m13["RESULT_B177_13_VREQ_GRD_010_V"]
    )
    assert m13["RESULT_B177_13_GRD_MIN_MONOTONIC_STEP_V"] > 0.50

    # B177_14 Assertions: T177.77 Casimir-Zobel Zero-Reflection Quiet Zone & 1N4148 Excluded-EMI DC Harvester
    m14 = summary[netlists[1]]["metrics"]
    assert 99.7 <= m14["RESULT_B177_14_ZIN_MIN_OHM"] <= m14["RESULT_B177_14_ZIN_MAX_OHM"] <= 100.3
    assert m14["RESULT_B177_14_S11_MAX"] < 0.002
    assert m14["RESULT_B177_14_QUIET_PASS_F0_PCT"] > 99.8
    assert m14["RESULT_B177_14_DUMP_LOSS_F0_PCT"] < 0.20
    assert m14["RESULT_B177_14_EMI_REJ_20KHZ_DB"] > 26.0
    assert m14["RESULT_B177_14_EMI_REJ_1P2MHZ_DB"] > 26.0
    assert m14["RESULT_B177_14_DUMP_ROUTE_20KHZ_PCT"] > 99.5
    assert m14["RESULT_B177_14_DUMP_ROUTE_1P2MHZ_PCT"] > 99.5
    assert m14["RESULT_B177_14_TRAN_EMI_ATTEN_X"] > 9.5
    assert m14["RESULT_B177_14_HARV_VDC_V"] > 8.0
    assert m14["RESULT_B177_14_HARV_PDC_MW"] > 6.0

    # B177_15 Assertions: T177.75 Isothermal Nyquist Detailed Balance vs T177.78 Lossless T-Gyrator Sub-Ambient Cold Damping
    m15 = summary[netlists[2]]["metrics"]
    assert 635.0 < m15["RESULT_B177_15_WIDE_ARM1_UNDAMPED_NV"] < 652.0, f"m15={m15}"
    assert 635.0 < m15["RESULT_B177_15_WIDE_ARM2_ISODAMPED_NV"] < 652.0, f"m15={m15}"
    assert m15["RESULT_B177_15_ISO_WIDE_DIFF_PCT"] < 0.50, f"m15={m15}"
    assert m15["RESULT_B177_15_COOL_VOLT_RATIO_X"] > 2.80, f"m15={m15}"
    assert m15["RESULT_B177_15_COOL_VOLT_RATIO_VS_ISO_X"] > 2.80, f"m15={m15}"
    assert m15["RESULT_B177_15_COOL_PWR_RATIO_X"] > 8.0, f"m15={m15}"
    assert m15["RESULT_B177_15_COOL_PWR_RATIO_VS_ISO_X"] > 8.0, f"m15={m15}"
    assert m15["RESULT_B177_15_TEFF_TANK_K"] < 38.0, f"m15={m15}"

    # B177_16 Assertions: T177.79 6-Cycle Synchronous Passive Bennet 2N7002/BSS84 CMOS Electrostatic Multiplier
    m16 = summary[netlists[3]]["metrics"]
    assert abs(m16["RESULT_B177_16_V_SEED_V"] - 0.30) < 0.002
    assert (
        m16["RESULT_B177_16_V_SEED_V"]
        < m16["RESULT_B177_16_V_CYCLE1_V"]
        < m16["RESULT_B177_16_V_CYCLE2_V"]
        < m16["RESULT_B177_16_V_CYCLE3_V"]
        < m16["RESULT_B177_16_V_CYCLE4_V"]
        < m16["RESULT_B177_16_V_CYCLE5_V"]
        < m16["RESULT_B177_16_V_CYCLE6_V"]
    )
    assert abs(m16["RESULT_B177_16_V_CYCLE6_V"] - 3.4171875) < 0.005
    assert m16["RESULT_B177_16_V_CYCLE6_ERR_PCT"] < 0.20
    assert 11.35 < m16["RESULT_B177_16_VOLT_GAIN_X"] < 11.43
    assert 129.0 < m16["RESULT_B177_16_ENERGY_GAIN_X"] < 130.5
    assert abs(m16["RESULT_B177_16_CTRL_VFIN_V"] - 0.30) < 0.002
    assert abs(m16["RESULT_B177_16_CTRL_GAIN_X"] - 1.0) < 0.005
    assert m16["RESULT_B177_16_DIODE_HARV_BOOTSTRAPPED_V"] > 2.80
    assert m16["RESULT_B177_16_DIODE_HARV_RAW_SEED_V"] < 0.05

    summary_out = (
        PACK_DIR / "pack_77_summary.json"
        if PACK_DIR.name.endswith("_spice")
        else Path("/tmp/pack_77_summary.json")
    )
    summary_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    total_cots = sum(item["cots_device_count"] for item in summary.values())
    print(
        f"PACK 77 COTS NGSPICE-39: 4/4 PASS (100% PHYSICAL_COTS, {total_cots} COTS devices, 0 B/E/G/H/F/S/W cards)"
    )


if __name__ == "__main__":
    main()
