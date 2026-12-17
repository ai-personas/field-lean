"""
pack_74_m177_categorical_lemma_expansion_spice.py

Executes COTS `ngspice-39` Pack 74 (`B177_01`..`B177_04`) for FieldLean Module 177,
audits 100% PHYSICAL_COTS compliance (zero behavioral/dependent `B/E/G/H/F` cards),
validates all benchtop acceptance assertions, and writes `pack_74_summary.json`.
"""

from __future__ import annotations
import json
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_74_m177_spice"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_74_m177"


def assert_zero_behavioral_cards(cpath: Path) -> int:
    """Strictly verifies only passive/independent physical COTS V, R, L, C, D cards exist outside .control."""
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
        assert lead in {"V", "R", "L", "C", "D"}, (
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
        "B177_01_cascaded_gyrator_transformer_and_braid_sliding_interchange.cir",
        "B177_02_cochain_quotient_kron_dirichlet_and_kcl_pushforward.cir",
        "B177_03_galois_conjugate_unity_pf_and_cayley_allpass_unitarity.cir",
        "B177_04_pentagrammic_lazarus_matrix_overrail_boost_and_fault_compass.cir",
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
            "cots_device_count": cots_devices,
            "behavioral_beghf_count": 0,
            "metrics": metrics,
        }

    # B177_01 Hardware Assertions: T177.18 & T177.32 Cascaded Gyrator Transformer, Self-Inverse EIso & Braid Swap
    m01 = summary[netlists[0]]["metrics"]
    assert 1.98 < m01["RESULT_B177_01_CH1_STEPUP_GAIN_X"] < 2.02
    assert 98.5 < m01["RESULT_B177_01_CH1_ZIN_OHM"] < 101.5
    assert 0.246 < m01["RESULT_B177_01_CH1_ZIN_TO_RLOAD_RATIO"] < 0.254
    assert 0.990 < m01["RESULT_B177_01_CH2_IDENTITY_GAIN_X"] < 1.010
    assert 148.0 < m01["RESULT_B177_01_CH2_ZIN_OHM"] < 152.0
    assert 0.985 < m01["RESULT_B177_01_CH2_ZIN_TO_RLOAD_RATIO"] < 1.015
    assert m01["RESULT_B177_01_TWO_PORT_EFFICIENCY_PCT"] > 99.0
    assert m01["RESULT_B177_01_BRAID_SWAP_MAX_ERR_V"] < 1.0e-5

    # B177_02 Hardware Assertions: T177.26 & T177.28 Kron Quotient Dirichlet Power & KCL Pushforward
    m02 = summary[netlists[1]]["metrics"]
    assert m02["RESULT_B177_02_P_DIRICHLET_REL_ERR"] < 1.0e-6
    assert m02["RESULT_B177_02_OHM_PUSHFORWARD_MAX_ERR_A"] < 1.0e-12
    assert m02["RESULT_B177_02_DIV_PUSHFORWARD_MAX_ERR_A"] < 1.0e-12
    assert m02["RESULT_B177_02_GLOBAL_DIV_SUM_G1_A"] < 1.0e-12
    assert m02["RESULT_B177_02_GLOBAL_DIV_SUM_G2_A"] < 1.0e-12
    assert 0.0 < m02["RESULT_B177_02_P_HARMONIC_FREE_W"] < m02["RESULT_B177_02_P_DIRICHLET_G2_W"]

    # B177_03 Hardware Assertions: T177.23 Cayley All-Pass Unitarity & T177.34 Galois-Conjugate Unity PF
    m03 = summary[netlists[2]]["metrics"]
    for gkey in ("RESULT_CAYLEY_GAIN_0P5F0", "RESULT_CAYLEY_GAIN_1P0F0", "RESULT_CAYLEY_GAIN_1P5F0"):
        assert 0.9995 < m03[gkey] < 1.0005
    assert -180.0 < m03["RESULT_CAYLEY_PHASE_1P5F0_DEG"] < m03["RESULT_CAYLEY_PHASE_1P0F0_DEG"] < m03["RESULT_CAYLEY_PHASE_0P5F0_DEG"] < 0.0
    assert -90.2 < m03["RESULT_CAYLEY_PHASE_1P0F0_DEG"] < -89.8
    assert m03["RESULT_GALOIS_R0_PAIR_PHASE_DEG"] < 0.2
    assert m03["RESULT_GALOIS_R0_PAIR_PF"] > 0.9999
    assert m03["RESULT_GALOIS_CONJ_PAIR_PHASE_DEG"] < 0.2
    assert m03["RESULT_GALOIS_CONJ_PAIR_PF"] > 0.9999
    assert m03["RESULT_UNPAIRED_LCL_PHASE_DEG"] > 35.0
    assert m03["RESULT_UNPAIRED_LCL_IQ_MA"] > 75.0
    assert m03["RESULT_MISTUNED_PHASE_DEG"] > 60.0
    assert m03["RESULT_MISTUNED_IQ_MA"] > 35.0

    # B177_04 Hardware Assertions: T177.35 Pentagrammic Lazarus Matrix Over-Rail Boost, Fault Compass & Hibernation
    m04 = summary[netlists[3]]["metrics"]
    assert m04["RESULT_PLM_0SHORT_V0_PK_V"] < 0.05
    assert 1.95 < m04["RESULT_PLM_0SHORT_PIN_W"] < 2.05
    assert 7.45 < m04["RESULT_PLM_1SHORT_P1_V0_PK_V"] < 7.75
    assert 88.5 < m04["RESULT_PLM_1SHORT_P1_PHASE_DEG"] < 91.5
    assert m04["RESULT_PLM_1SHORT_P1_IIN_MA"] < 2.0
    assert m04["RESULT_PLM_2ANTIPODAL_V0_PK_V"] < 0.05
    assert m04["RESULT_PLM_2ADJACENT_V0_PK_V"] > 14.0
    assert m04["RESULT_PLM_3SHORT_V0_PK_V"] > 15.0
    assert m04["RESULT_PLM_3SHORT_VDC_V"] > 27.5
    assert m04["RESULT_PLM_4SHORT_V0_PK_V"] < 0.05
    assert m04["RESULT_PLM_4SHORT_PIN_MW"] < 5.0

    summary_target = (PACK_DIR / "pack_74_summary.json") if PACK_DIR.name.endswith("_spice") else (Path("/tmp") / "pack_74_summary.json")
    summary_target.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("PACK 74 COTS NGSPICE-39: 4/4 PASS")


if __name__ == "__main__":
    main()
