#!/usr/bin/env bash
# Zero-axiom & hardened kernel hygiene audit script for the canonical FieldLean 4.15.0 DAG.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
EXPECTED_TOOLCHAIN="4.15.0"

MODE="unified"
STRICT_AUDIT=1
STRICT_PRIVATE_DUPS=1
STRICT_SEMANTIC_WALLS=1
STRICT_GLOBAL_ARITH=1
REPLAY_KERNEL=0
KERNEL_MODULE=""
EXPECT_KERNEL_MODULE=0

ALL_SPEC_MODULES=(
  "FieldLean.Hardware.Specs.PcbTileIrBase"
  "FieldLean.Hardware.Specs.Smps1Kw400vTo48v"
  "FieldLean.Hardware.Specs.AnalogAiAccelerator1M"
  "FieldLean.Hardware.Specs.EvZvsLlc3Kw2"
  "FieldLean.Hardware.Specs.ZobelRfAfe"
  "FieldLean.Hardware.Specs.TracedRtlIrBase"
  "FieldLean.Hardware.Specs.BiomedicalEcgAiSoc"
  "FieldLean.Hardware.Specs.FocMotorDriveBms"
  "FieldLean.Hardware.Specs.SdrRfTransceiver"
  "FieldLean.Hardware.Specs.SolarMpptDabMicrogrid"
  "FieldLean.Hardware.Specs.SyncStreamIrBase"
  "FieldLean.Hardware.Specs.CordicSvpwmFocSoc"
  "FieldLean.Hardware.Specs.DdcSdrRadarBasebandSoc"
  "FieldLean.Hardware.Specs.DigitalPidDabMicrogridSoc"
  "FieldLean.Hardware.Specs.Rv32iEdgeAiBiomedicalSoc"
  "FieldLean.Hardware.Specs.ComplexSpefGf5FoundrySoc"
  "FieldLean.Hardware.Specs.KurokawaYeeCauerBistSoc"
  "FieldLean.Hardware.Specs.ThreeDicThueMorseCloakedSoc"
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
    --no-strict-private-dups) STRICT_PRIVATE_DUPS=0 ;;
    --strict-semantic-walls) STRICT_SEMANTIC_WALLS=1 ;;
    --no-strict-semantic-walls) STRICT_SEMANTIC_WALLS=0 ;;
    --strict-global-arith) STRICT_GLOBAL_ARITH=1 ;;
    --no-strict-global-arith) STRICT_GLOBAL_ARITH=0 ;;
    --replay-kernel) REPLAY_KERNEL=1 ;;
    -h|--help)
      echo "Usage: $0 [--unified | --specs | --kernel-module <ModName>] [--[no-]strict-audit] [--[no-]strict-private-dups] [--[no-]strict-semantic-walls] [--[no-]strict-global-arith] [--replay-kernel]"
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
if [[ "${STRICT_SEMANTIC_WALLS}" -eq 1 ]]; then
  DISCOVERY_FLAGS+=("--strict-semantic-walls")
fi
if [[ "${STRICT_GLOBAL_ARITH}" -eq 1 ]]; then
  DISCOVERY_FLAGS+=("--strict-global-arith")
fi
if [[ "${REPLAY_KERNEL}" -eq 1 ]]; then
  DISCOVERY_FLAGS+=("--replay-kernel")
fi

case "${MODE}" in
  unified)
    echo "=== [2/4] Building FieldLeanCore, FieldLean, FieldLeanHardwareSpecs, FieldLeanAnalysis & field_lean_discovery ==="
    (cd "${REPO_ROOT}" && lake build FieldLeanCore FieldLean FieldLeanHardwareSpecs FieldLeanAnalysis field_lean_discovery)
    echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) on FieldLean.All ==="
    (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" --module FieldLean.All)
    echo "=== [4/4] Unified FieldLean.All zero-axiom gate PASSED ==="
    ;;
  specs)
    echo "=== [2/4] Building FieldLeanHardwareSpecs & field_lean_discovery ==="
    (cd "${REPO_ROOT}" && lake build FieldLeanHardwareSpecs field_lean_discovery)
    echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) on all 18 FieldLeanHardwareSpecs modules ==="
    SPEC_ARGS=()
    for mod in "${ALL_SPEC_MODULES[@]}"; do
      SPEC_ARGS+=("--module" "${mod}")
    done
    (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" "${SPEC_ARGS[@]}")
    echo "=== [4/4] FieldLeanHardwareSpecs (3 IR bases + 15 specs) zero-axiom gate PASSED ==="
    ;;
  kernel-module)
    echo "=== [2/4] Building ${KERNEL_MODULE} & field_lean_discovery ==="
    (cd "${REPO_ROOT}" && lake build "${KERNEL_MODULE}" field_lean_discovery)
    echo "=== [3/4] Running kernel CollectAxioms (trustLevel := 0) on ${KERNEL_MODULE} ==="
    (cd "${REPO_ROOT}" && lake exe field_lean_discovery "${DISCOVERY_FLAGS[@]}" --module "${KERNEL_MODULE}")
    echo "=== [4/4] Kernel module zero-axiom audit PASSED for ${KERNEL_MODULE} ==="
    ;;
esac
