#!/usr/bin/env bash
# Zero-axiom & hardened kernel hygiene audit script for the canonical FieldLean 4.15.0 DAG.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
EXPECTED_TOOLCHAIN="4.15.0"

MODE="unified"
STRICT_AUDIT=1
STRICT_PRIVATE_DUPS=0
KERNEL_MODULE=""
EXPECT_KERNEL_MODULE=0

ALL_SPEC_MODULES=(
  "specs.spec_m187_ir_base"
  "specs.spec_1kw_smps_400v_to_48v"
  "specs.spec_1m_param_analog_ai_accelerator"
  "specs.spec_3kw2_800v_ev_to_48v_zvs_llc"
  "specs.spec_precision_zobel_rf_afe"
  "specs.spec_m188_ir_base"
  "specs.spec_universal_biomedical_ecg_ai_soc"
  "specs.spec_universal_foc_motor_drive_bms"
  "specs.spec_universal_sdr_rf_transceiver"
  "specs.spec_universal_solar_mppt_dab_microgrid"
  "specs.spec_m189_ir_base"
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
    --unified) MODE="unified" ;;
    --specs) MODE="specs" ;;
    --kernel-module) MODE="kernel-module"; EXPECT_KERNEL_MODULE=1 ;;
    --strict-audit|--audit-all) STRICT_AUDIT=1 ;;
    --no-strict-audit) STRICT_AUDIT=0 ;;
    --strict-private-dups) STRICT_PRIVATE_DUPS=1 ;;
    -h|--help)
      echo "Usage: $0 [--unified | --specs | --kernel-module <ModName>] [--strict-audit] [--strict-private-dups]"
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument: ${arg}" >&2
      exit 1
      ;;
  esac
done

ulimit -s unlimited 2>/dev/null || true

echo "=== [1/4] Checking Lean 4 toolchain (strict) ==="
LEAN_VER="$(cd "${REPO_ROOT}" && lean --version)"
echo "Detected: ${LEAN_VER}"
if [[ "${LEAN_VER}" != *"${EXPECTED_TOOLCHAIN}"* ]]; then
  echo "ERROR: Expected Lean ${EXPECTED_TOOLCHAIN}, got: ${LEAN_VER}" >&2
  exit 1
fi

DISCOVERY_FLAGS=()
if [[ "${STRICT_AUDIT}" -eq 1 ]]; then
  DISCOVERY_FLAGS+=("--strict-audit")
fi
if [[ "${STRICT_PRIVATE_DUPS}" -eq 1 ]]; then
  DISCOVERY_FLAGS+=("--strict-private-dups")
fi

case "${MODE}" in
  unified)
    echo "=== [2/4] Building FieldLean, FieldLeanSpecs, FieldLeanVerification & field_lean_discovery ==="
    (cd "${REPO_ROOT}" && lake build FieldLean FieldLeanSpecs FieldLeanVerification field_lean_discovery)
    echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) on FieldLean.All ==="
    (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" --module FieldLean.All)
    echo "=== [4/4] Unified FieldLean.All zero-axiom gate PASSED ==="
    ;;
  specs)
    echo "=== [2/4] Building FieldLeanSpecs & field_lean_discovery ==="
    (cd "${REPO_ROOT}" && lake build FieldLeanSpecs field_lean_discovery)
    echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) on all 18 FieldLeanSpecs modules ==="
    SPEC_ARGS=()
    for mod in "${ALL_SPEC_MODULES[@]}"; do
      SPEC_ARGS+=("--module" "${mod}")
    done
    (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" "${SPEC_ARGS[@]}")
    echo "=== [4/4] FieldLeanSpecs (3 IR bases + 15 specs) zero-axiom gate PASSED ==="
    ;;
  kernel-module)
    echo "=== [2/4] Building ${KERNEL_MODULE} & field_lean_discovery ==="
    (cd "${REPO_ROOT}" && lake build "${KERNEL_MODULE}" field_lean_discovery)
    echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) on ${KERNEL_MODULE} ==="
    (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" --module "${KERNEL_MODULE}")
    echo "=== [4/4] Kernel module zero-axiom audit PASSED for ${KERNEL_MODULE} ==="
    ;;
esac
