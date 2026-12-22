"""
pack_73_m184_transient_electrothermal_cooling_spice.py

Executes COTS `ngspice-39` Pack 73 (`B184_01`..`B184_04`) for FieldLean Module 184,
validates all benchtop acceptance assertions, and writes `pack_73_summary.json`.
"""

from __future__ import annotations
import json
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_73_m184_spice"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_73_m184"


def parse_results(stdout: str) -> dict[str, float]:
    out: dict[str, float] = {}
    for ln in stdout.splitlines():
        m = re.match(r"^\s*(RESULT_[A-Za-z0-9_]+)\s*=\s*([-+0-9.eE]+)\s*$", ln.strip())
        if m:
            out[m.group(1)] = float(m.group(2))
    return out


def main() -> None:
    netlists = [
        "B184_01_zero_battery_ballistic_thermal_inductor_sub_ambient_overshoot.cir",
        "B184_02_passive_mpemba_preheated_eigenmode_crossover_supercooling.cir",
        "B184_03_exceptional_point_ep2_zeno_unfreezing_and_braess_cut_cooling.cir",
        "B184_04_zero_dc_gf5_kapitza_berry_interior_cooling_boucherot_firewall.cir",
    ]
    summary: dict[str, dict] = {}
    for cname in netlists:
        cpath = PACK_DIR / cname
        res = subprocess.run(
            [shutil.which("ngspice") or "ngspice", "-b", str(cpath)],
            capture_output=True,
            text=True,
            check=True,
        )
        metrics = parse_results(res.stdout)
        assert metrics, f"No RESULT_* metrics parsed from {cname}"
        summary[cname] = {"status": "PASS", "metrics": metrics}

    # Hardware assertions
    m01 = summary[netlists[0]]["metrics"]
    assert m01["RESULT_B184_01_ARM1_MIN_K"] >= 300.0
    assert m01["RESULT_B184_01_ARM2_MIN_K"] < 280.0
    assert m01["RESULT_B184_01_SUB_AMBIENT_DROP_K"] > 20.0
    assert abs(m01["RESULT_B184_01_W_EXT_J"]) < 1e-12

    m02 = summary[netlists[1]]["metrics"]
    assert m02["RESULT_B184_02_TMEAN_A0_K"] > m02["RESULT_B184_02_TMEAN_B0_K"]
    assert m02["RESULT_B184_02_T_COOL_300P5_A_S"] < m02["RESULT_B184_02_T_COOL_300P5_B_S"]
    assert m02["RESULT_B184_02_TSHELL_A_250MS_K"] < m02["RESULT_B184_02_TSHELL_B_250MS_K"]
    assert m02["RESULT_B184_02_TCORE_A_250MS_K"] < m02["RESULT_B184_02_TCORE_B_250MS_K"]

    m03 = summary[netlists[2]]["metrics"]
    assert m03["RESULT_EP2_T_CORE_ZENO_K"] > 310.0
    assert m03["RESULT_EP2_T_CORE_EP_ENV_K"] < 300.5
    assert m03["RESULT_EP2_EXCESS_SUPPRESSION_X"] > 50.0
    assert m03["RESULT_BRAESS_T_COLD_LINKED_K"] > 302.0
    assert m03["RESULT_BRAESS_T_COLD_CUT_K"] < 292.0

    m04 = summary[netlists[3]]["metrics"]
    assert m04["RESULT_KAPITZA_MAX_DC_OFFSET_MV"] < 1.0
    assert m04["RESULT_KAPITZA_T_MID_STATIC_K"] > 300.0
    assert m04["RESULT_KAPITZA_T_MID_KAPITZA_K"] < 294.5
    assert m04["RESULT_BOUCHEROT_SUPPRESSION_X"] > 1.0e6
    assert m04["RESULT_BOUCHEROT_HEALTHY_RETENTION_PCT"] > 99.8

    summary_target = (PACK_DIR / "pack_73_summary.json") if PACK_DIR.name.endswith("_spice") else (Path("/tmp") / "pack_73_summary.json")
    summary_target.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("PACK 73 COTS NGSPICE-39: 4/4 PASS")


if __name__ == "__main__":
    main()
