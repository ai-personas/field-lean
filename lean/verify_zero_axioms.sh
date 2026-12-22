#!/usr/bin/env bash
# Zero-axiom & zero-warning verification script for FieldLean (v1.76.0 + M177–M192 + FieldLeanSpecs + Kernel Audit)
# Usage:
#   ./lean/verify_zero_axioms.sh [path/to/target.lean]
#   ./lean/verify_zero_axioms.sh --m175 | --m176 | --m177 | --m178 | --m179 | --m180 | --m181 | --m182 | --m183 | --m184 | --m185 | --m186 | --m187 | --m188 | --m189 | --hardware-dag
#   ./lean/verify_zero_axioms.sh --unified
#   ./lean/verify_zero_axioms.sh --specs
#   ./lean/verify_zero_axioms.sh --kernel-module <ModName>
#   ./lean/verify_zero_axioms.sh --lake

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
EXPECTED_TOOLCHAIN="4.15.0"
ZIP_BUNDLE="${SCRIPT_DIR}/field_lean_v176_176modules_6769theorems_zero_axiom.zip"
M175_MONOGRAPH="${SCRIPT_DIR}/m175_non_ordered_field_complex_ext_monograph.lean"
M176_MONOGRAPH="${SCRIPT_DIR}/m176_non_ordered_field_self_sustaining_generation_monograph.lean"
M177_MONOGRAPH="${SCRIPT_DIR}/m177_zero_axiom_categorical_root_foundation_monograph.lean"
M178_MONOGRAPH="${SCRIPT_DIR}/m178_sbcg_cdi_water_filter_monograph.lean"
M179_MONOGRAPH="${SCRIPT_DIR}/m179_out_of_the_blue_gf5_vortex_water_filter.lean"
M180_MONOGRAPH="${SCRIPT_DIR}/m180_total_solid_state_water_purification_monograph.lean"
M181_MONOGRAPH="${SCRIPT_DIR}/m181_optimal_galois_projective_quaternion_water_system_monograph.lean"
M182_MONOGRAPH="${SCRIPT_DIR}/m182_zero_litho_bloch_sheet_seawater_intercalation_monograph.lean"
M183_MONOGRAPH="${SCRIPT_DIR}/m183_gf5_boucherot_cosmic_space_portal_cooling_monograph.lean"
M184_MONOGRAPH="${SCRIPT_DIR}/m184_emergent_impossible_cooling_monograph.lean"
M185_MONOGRAPH="${SCRIPT_DIR}/m185_categorical_casimir_cohomology_monograph.lean"
M186_MONOGRAPH="${SCRIPT_DIR}/m186_categorical_stock_oneshot_synthesis_monograph.lean"
M187_MONOGRAPH="${SCRIPT_DIR}/m187_lean_spec_to_gerber_foundry_compiler_monograph.lean"
M188_MONOGRAPH="${SCRIPT_DIR}/m188_universal_monoidal_ir_pcb_and_cmos_gdsii_monograph.lean"
M189_MONOGRAPH="${SCRIPT_DIR}/m189_sync_rtl_sta_cts_and_mixed_signal_gdsii_monograph.lean"
HARDWARE_DAG="${SCRIPT_DIR}/field_lean_hardware_dag.lean"
USE_LAKE=0
UNIFIED_MODE=0
STRICT_AUDIT=0
SPECS_MODE=0
KERNEL_MODULE=""
EXPECT_KERNEL_MODULE=0
LAKE_TARGET="AxiomaticCircuits"
TARGET_FILE="${SCRIPT_DIR}/axiomatic_circuits.lean"
MIN_AUDITS=5050

ALL_SPEC_MODULES=(
  "specs.spec_1kw_smps_400v_to_48v"
  "specs.spec_1m_param_analog_ai_accelerator"
  "specs.spec_3kw2_800v_ev_to_48v_zvs_llc"
  "specs.spec_precision_zobel_rf_afe"
  "specs.spec_universal_biomedical_ecg_ai_soc"
  "specs.spec_universal_foc_motor_drive_bms"
  "specs.spec_universal_sdr_rf_transceiver"
  "specs.spec_universal_solar_mppt_dab_microgrid"
  "specs.spec_sync_cordic_svpwm_foc_motor_soc"
  "specs.spec_sync_ddc_sdr_radar_baseband_soc"
  "specs.spec_sync_digital_pid_dab_microgrid_soc"
  "specs.spec_sync_rv32i_edge_ai_biomedical_soc"
  "specs.spec_multisystem_complex_spef_gf5_foundry_soc"
  "specs.spec_multisystem_kurokawa_k33_k5_gf5_yee_cauer_bist_soc"
  "specs.spec_3dic_topological_cloaked_thue_morse_foundry_soc"
)

for arg in "$@"; do
  if [[ "${EXPECT_KERNEL_MODULE}" -eq 1 ]]; then
    KERNEL_MODULE="$arg"
    EXPECT_KERNEL_MODULE=0
    continue
  fi
  case "$arg" in
    --lake)
      USE_LAKE=1
      ;;
    --unified)
      UNIFIED_MODE=1
      ;;
    --strict-audit|--audit-all)
      STRICT_AUDIT=1
      ;;
    --specs)
      SPECS_MODE=1
      ;;
    --kernel-module)
      EXPECT_KERNEL_MODULE=1
      ;;
    --m175)
      TARGET_FILE="${M175_MONOGRAPH}"
      LAKE_TARGET="M175Monograph"
      MIN_AUDITS=242
      ;;
    --m176)
      TARGET_FILE="${M176_MONOGRAPH}"
      LAKE_TARGET="M176Monograph"
      MIN_AUDITS=308
      ;;
    --m177)
      TARGET_FILE="${M177_MONOGRAPH}"
      LAKE_TARGET="M177Monograph"
      MIN_AUDITS=85
      ;;
    --m178)
      TARGET_FILE="${M178_MONOGRAPH}"
      LAKE_TARGET="M178Monograph"
      MIN_AUDITS=16
      ;;
    --m179)
      TARGET_FILE="${M179_MONOGRAPH}"
      LAKE_TARGET="M179Monograph"
      MIN_AUDITS=4
      ;;
    --m180)
      TARGET_FILE="${M180_MONOGRAPH}"
      LAKE_TARGET="M180Monograph"
      MIN_AUDITS=10
      ;;
    --m181)
      TARGET_FILE="${M181_MONOGRAPH}"
      LAKE_TARGET="M181Monograph"
      MIN_AUDITS=8
      ;;
    --m182)
      TARGET_FILE="${M182_MONOGRAPH}"
      LAKE_TARGET="M182Monograph"
      MIN_AUDITS=8
      ;;
    --m183)
      TARGET_FILE="${M183_MONOGRAPH}"
      LAKE_TARGET="M183Monograph"
      MIN_AUDITS=12
      ;;
    --m184)
      TARGET_FILE="${M184_MONOGRAPH}"
      LAKE_TARGET="M184Monograph"
      MIN_AUDITS=14
      ;;
    --m185)
      TARGET_FILE="${M185_MONOGRAPH}"
      LAKE_TARGET="M185Monograph"
      MIN_AUDITS=60
      ;;
    --m186)
      TARGET_FILE="${M186_MONOGRAPH}"
      LAKE_TARGET="M186Monograph"
      MIN_AUDITS=50
      ;;
    --m187)
      TARGET_FILE="${M187_MONOGRAPH}"
      LAKE_TARGET="M187Monograph"
      MIN_AUDITS=50
      ;;
    --m188)
      TARGET_FILE="${M188_MONOGRAPH}"
      LAKE_TARGET="M188Monograph"
      MIN_AUDITS=50
      ;;
    --m189)
      TARGET_FILE="${M189_MONOGRAPH}"
      LAKE_TARGET="M189Monograph"
      MIN_AUDITS=50
      ;;
    --hardware-dag)
      USE_LAKE=1
      TARGET_FILE="${HARDWARE_DAG}"
      LAKE_TARGET="FieldLeanHardwareDag"
      MIN_AUDITS=201
      ;;
    -h|--help)
      echo "Usage: $0 [--lake] [--unified|--specs|--kernel-module <ModName>|--m175..--m189|--hardware-dag|target.lean]"
      echo "  Default: verifies lean/axiomatic_circuits.lean (5,050 '#print axioms' audits)."
      echo "  --m175..--m189: verifies the corresponding standalone monograph (M175–M189)."
      echo "  --hardware-dag: builds & verifies FieldLeanHardwareDag (201 '#print axioms' audits)."
      echo "  --unified: builds FieldLean & field_lean_discovery and audits FieldLean.All (trustLevel := 0)."
      echo "  --specs: builds FieldLeanSpecs & field_lean_discovery and audits all 15 hardware spec modules (trustLevel := 0)."
      echo "  --kernel-module <ModName>: builds <ModName> & field_lean_discovery and audits 100% of public + private constants via CollectAxioms.collect (trustLevel := 0)."
      echo "  --lake:  also runs 'lake build <target>' from the repository root."
      exit 0
      ;;
    *)
      TARGET_FILE="$arg"
      MIN_AUDITS=1
      case "$(basename "$arg")" in
        m175_non_ordered_field_complex_ext_monograph.lean)
          LAKE_TARGET="M175Monograph"; MIN_AUDITS=242 ;;
        m176_non_ordered_field_self_sustaining_generation_monograph.lean)
          LAKE_TARGET="M176Monograph"; MIN_AUDITS=308 ;;
        m177_zero_axiom_categorical_root_foundation_monograph.lean)
          LAKE_TARGET="M177Monograph"; MIN_AUDITS=85 ;;
        m178_sbcg_cdi_water_filter_monograph.lean)
          LAKE_TARGET="M178Monograph"; MIN_AUDITS=16 ;;
        m179_out_of_the_blue_gf5_vortex_water_filter.lean)
          LAKE_TARGET="M179Monograph"; MIN_AUDITS=4 ;;
        m180_total_solid_state_water_purification_monograph.lean)
          LAKE_TARGET="M180Monograph"; MIN_AUDITS=10 ;;
        m181_optimal_galois_projective_quaternion_water_system_monograph.lean)
          LAKE_TARGET="M181Monograph"; MIN_AUDITS=8 ;;
        m182_zero_litho_bloch_sheet_seawater_intercalation_monograph.lean)
          LAKE_TARGET="M182Monograph"; MIN_AUDITS=8 ;;
        m183_gf5_boucherot_cosmic_space_portal_cooling_monograph.lean)
          LAKE_TARGET="M183Monograph"; MIN_AUDITS=12 ;;
        m184_emergent_impossible_cooling_monograph.lean)
          LAKE_TARGET="M184Monograph"; MIN_AUDITS=14 ;;
        m185_categorical_casimir_cohomology_monograph.lean)
          LAKE_TARGET="M185Monograph"; MIN_AUDITS=60 ;;
        m186_categorical_stock_oneshot_synthesis_monograph.lean)
          LAKE_TARGET="M186Monograph"; MIN_AUDITS=50 ;;
        m187_lean_spec_to_gerber_foundry_compiler_monograph.lean)
          LAKE_TARGET="M187Monograph"; MIN_AUDITS=50 ;;
        m188_universal_monoidal_ir_pcb_and_cmos_gdsii_monograph.lean)
          LAKE_TARGET="M188Monograph"; MIN_AUDITS=50 ;;
        m189_sync_rtl_sta_cts_and_mixed_signal_gdsii_monograph.lean)
          LAKE_TARGET="M189Monograph"; MIN_AUDITS=50 ;;
        field_lean_hardware_dag.lean)
          LAKE_TARGET="FieldLeanHardwareDag"; MIN_AUDITS=201 ;;
        axiomatic_circuits.lean)
          LAKE_TARGET="AxiomaticCircuits"; MIN_AUDITS=5050 ;;
        *)
          LAKE_TARGET="AxiomaticCircuits" ;;
      esac
      ;;
  esac
done

if [[ "${EXPECT_KERNEL_MODULE}" -eq 1 ]]; then
  echo "ERROR: --kernel-module requires a module name argument." >&2
  exit 1
fi

ulimit -s unlimited 2>/dev/null || true

echo "=== [1/4] Checking Lean 4 toolchain ==="
if ! command -v lean >/dev/null 2>&1; then
  echo "ERROR: 'lean' not found in PATH. Install via elan (toolchain pinned in lean-toolchain)." >&2
  exit 1
fi

LEAN_VER="$(cd "${REPO_ROOT}" && lean --version)"
echo "Detected: ${LEAN_VER}"
if [[ "${LEAN_VER}" != *"${EXPECTED_TOOLCHAIN}"* ]]; then
  echo "WARNING: Expected Lean ${EXPECTED_TOOLCHAIN} (see lean-toolchain), got: ${LEAN_VER}" >&2
fi

if [[ "${UNIFIED_MODE}" -eq 1 ]]; then
  echo "=== [2/4] Building unified 192-module FieldLean DAG & Discovery executable via Lake ==="
  (cd "${REPO_ROOT}" && lake build FieldLean field_lean_discovery)
  echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) & theorem discovery across FieldLean.All ==="
  DISCOVERY_FLAGS=()
  if [[ "${STRICT_AUDIT}" -eq 1 ]]; then
    DISCOVERY_FLAGS+=("--strict-audit")
  fi
  (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" --module FieldLean.All)
  echo "=== [4/4] Unified 192-module multi-system categorical zero-axiom gate PASSED ==="
  exit 0
fi

if [[ "${SPECS_MODE}" -eq 1 ]]; then
  echo "=== [2/4] Building FieldLeanSpecs (3 IR bases + 15 hardware specs) & Discovery executable via Lake ==="
  (cd "${REPO_ROOT}" && lake build FieldLeanSpecs field_lean_discovery)
  echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) across all 15 hardware spec modules ==="
  SPEC_ARGS=()
  for mod in "${ALL_SPEC_MODULES[@]}"; do
    SPEC_ARGS+=("--module" "${mod}")
  done
  (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${SPEC_ARGS[@]}")
  echo "=== [4/4] FieldLeanSpecs 15-spec zero-axiom kernel audit PASSED ==="
  exit 0
fi

if [[ -n "${KERNEL_MODULE}" ]]; then
  echo "=== [2/4] Building ${KERNEL_MODULE} & field_lean_discovery via Lake ==="
  (cd "${REPO_ROOT}" && lake build "${KERNEL_MODULE}" field_lean_discovery)
  echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) over 100% of public + private constants in ${KERNEL_MODULE} ==="
  (cd "${REPO_ROOT}" && lake exe field_lean_discovery --module "${KERNEL_MODULE}")
  echo "=== [4/4] Kernel module zero-axiom audit PASSED for ${KERNEL_MODULE} ==="
  exit 0
fi

if [[ ! -f "${TARGET_FILE}" ]]; then
  if [[ -f "${ZIP_BUNDLE}" && "${TARGET_FILE}" == "${SCRIPT_DIR}/axiomatic_circuits.lean" ]]; then
    echo "Unpacking axiomatic_circuits.lean from $(basename "${ZIP_BUNDLE}")..."
    unzip -o -q "${ZIP_BUNDLE}" axiomatic_circuits.lean -d "${SCRIPT_DIR}"
  else
    echo "ERROR: Target file not found: ${TARGET_FILE}" >&2
    exit 1
  fi
fi

if [[ "${USE_LAKE}" -eq 1 ]]; then
  echo "=== [2/4] Building ${LAKE_TARGET} via Lake ==="
  (cd "${REPO_ROOT}" && lake build "${LAKE_TARGET}")
else
  echo "=== [2/4] Skipping Lake build (pass --lake to enable) ==="
fi

echo "=== [3/4] Typechecking $(basename "${TARGET_FILE}") with -DwarningAsError=true --tstack=131072 ==="
AUDIT_LOG="$(mktemp)"
trap 'rm -f "${AUDIT_LOG}"' EXIT

if [[ "${USE_LAKE}" -eq 1 ]]; then
  (cd "${REPO_ROOT}" && lake env lean -DwarningAsError=true --tstack=131072 "${TARGET_FILE}") >"${AUDIT_LOG}" 2>&1
else
  (cd "${REPO_ROOT}" && lean -DwarningAsError=true --tstack=131072 "${TARGET_FILE}") >"${AUDIT_LOG}" 2>&1
fi
echo "Typecheck passed with 0 errors and 0 warnings."

echo "=== [4/4] Auditing #print axioms output for zero axioms ==="
ZERO_COUNT="$(grep -c "does not depend on any axioms" "${AUDIT_LOG}" || true)"
DEPENDS_COUNT="$(grep -c "depends on axioms:" "${AUDIT_LOG}" || true)"
FORBIDDEN_HITS="$(grep -E "propext|Quot\.sound|Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "${AUDIT_LOG}" || true)"

if [[ "${ZERO_COUNT}" -lt "${MIN_AUDITS}" ]]; then
  echo "ERROR: Expected at least ${MIN_AUDITS} '#print axioms' zero-axiom lines, found ${ZERO_COUNT}." >&2
  exit 1
fi

if [[ "${DEPENDS_COUNT}" -gt 0 || -n "${FORBIDDEN_HITS}" ]]; then
  echo "FAIL: Axiom or compiler-trust dependency detected in ${TARGET_FILE}!" >&2
  grep -E "depends on axioms:|propext|Quot\.sound|Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "${AUDIT_LOG}" >&2 || true
  exit 1
fi

echo "PASS: ${ZERO_COUNT}/${ZERO_COUNT} '#print axioms' audits passed (expected >= ${MIN_AUDITS})."
echo "      propext=0, Quot.sound=0, Classical.choice=0, sorryAx=0, ofReduceBool=0, trustCompiler=0, warnings=0."

ROOT_MOD="$(basename "${TARGET_FILE}" .lean)"
case "${LAKE_TARGET}" in
  M*Monograph|FieldLeanHardwareDag)
    echo "=== [5/5] Running kernel CollectAxioms via field_lean_discovery --module ${ROOT_MOD} ==="
    if [[ "${USE_LAKE}" -eq 1 || -x "${REPO_ROOT}/.lake/build/bin/field_lean_discovery" ]]; then
      DISCOVERY_FLAGS=()
      if [[ "${STRICT_AUDIT}" -eq 1 ]]; then
        DISCOVERY_FLAGS+=("--strict-audit")
      fi
      (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" --module "${ROOT_MOD}")
    else
      echo "  (skipping discovery: field_lean_discovery binary not built; pass --lake to build)"
    fi
    ;;
esac
