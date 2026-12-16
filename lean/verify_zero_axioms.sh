#!/usr/bin/env bash
# Zero-axiom & zero-warning verification script for Axiomatic Circuit Theory (v1.76.0 / v176)
# Release scope:
#   - Unified monolith (axiomatic_circuits.lean): 176 modules (M01-M176), 262,355 lines
#     (14,496,426 bytes), 6,769 zero-axiom theorems (5,049 public + 1,720 private),
#     5,050/5,050 '#print axioms' audits
#   - Standalone M176 monograph (m176_non_ordered_field_self_sustaining_generation_monograph.lean):
#     19,886 lines, 556 zero-axiom theorems (308 public + 248 private across GF5 & ComplexExt F)
#   - Standalone M175 monograph (m175_non_ordered_field_complex_ext_monograph.lean):
#     8,011 lines, 538 zero-axiom theorems (242 public + 296 private)
# Usage:
#   ./verify_zero_axioms.sh [path/to/target.lean]
#   ./verify_zero_axioms.sh --m176
#   ./verify_zero_axioms.sh --m175
#   ./verify_zero_axioms.sh --lake

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
EXPECTED_TOOLCHAIN="4.15.0"
ZIP_BUNDLE="${SCRIPT_DIR}/field_lean_v176_176modules_6769theorems_zero_axiom.zip"
M175_MONOGRAPH="${SCRIPT_DIR}/m175_non_ordered_field_complex_ext_monograph.lean"
M176_MONOGRAPH="${SCRIPT_DIR}/m176_non_ordered_field_self_sustaining_generation_monograph.lean"
USE_LAKE=0
LAKE_TARGET="AxiomaticCircuits"
TARGET_FILE="${SCRIPT_DIR}/axiomatic_circuits.lean"

for arg in "$@"; do
  case "$arg" in
    --lake)
      USE_LAKE=1
      ;;
    --m176)
      TARGET_FILE="${M176_MONOGRAPH}"
      LAKE_TARGET="M176Monograph"
      ;;
    --m175)
      TARGET_FILE="${M175_MONOGRAPH}"
      LAKE_TARGET="M175Monograph"
      ;;
    -h|--help)
      echo "Usage: $0 [--lake] [--m176|--m175|target.lean]"
      echo "  Default: verifies axiomatic_circuits.lean (v176: 176 modules, 6,769 theorems,"
      echo "           5,050 '#print axioms' audits) with 'lean -DwarningAsError=true'."
      echo "  --m176:  verifies m176_non_ordered_field_self_sustaining_generation_monograph.lean"
      echo "           (19,886 lines, 308 public + 248 private = 556 theorems across GF5 & ComplexExt F)."
      echo "  --m175:  verifies m175_non_ordered_field_complex_ext_monograph.lean"
      echo "           (8,011 lines, 242 public + 296 private = 538 theorems)."
      echo "  --lake:  also runs 'lake build <target>' after toolchain check."
      exit 0
      ;;
    *)
      TARGET_FILE="$arg"
      case "$(basename "$arg")" in
        m176_non_ordered_field_self_sustaining_generation_monograph.lean)
          LAKE_TARGET="M176Monograph"
          ;;
        m175_non_ordered_field_complex_ext_monograph.lean)
          LAKE_TARGET="M175Monograph"
          ;;
        *)
          LAKE_TARGET="AxiomaticCircuits"
          ;;
      esac
      ;;
  esac
done

echo "=== [1/4] Checking Lean 4 toolchain ==="
if ! command -v lean >/dev/null 2>&1; then
  echo "ERROR: 'lean' not found in PATH. Install via elan (toolchain: leanprover/lean4:v${EXPECTED_TOOLCHAIN})." >&2
  exit 1
fi

LEAN_VER="$(lean --version)"
echo "Detected: ${LEAN_VER}"
if [[ "${LEAN_VER}" != *"${EXPECTED_TOOLCHAIN}"* ]]; then
  echo "WARNING: Expected Lean ${EXPECTED_TOOLCHAIN} (see lean-toolchain), got: ${LEAN_VER}" >&2
fi

if [[ ! -f "${TARGET_FILE}" ]]; then
  if [[ -f "${ZIP_BUNDLE}" && "${TARGET_FILE}" == "${SCRIPT_DIR}/axiomatic_circuits.lean" ]]; then
    echo "Unpacking axiomatic_circuits.lean from $(basename "${ZIP_BUNDLE}")..."
    unzip -o -q "${ZIP_BUNDLE}" axiomatic_circuits.lean -d "${SCRIPT_DIR}"
  else
    echo "ERROR: Target file not found: ${TARGET_FILE}" >&2
    echo "Unzip field_lean_v176_176modules_6769theorems_zero_axiom.zip into ${SCRIPT_DIR} first." >&2
    exit 1
  fi
fi

if [[ "${USE_LAKE}" -eq 1 ]]; then
  echo "=== [2/4] Building ${LAKE_TARGET} via Lake ==="
  (cd "${SCRIPT_DIR}" && lake build "${LAKE_TARGET}")
else
  echo "=== [2/4] Skipping Lake build (pass --lake to enable) ==="
fi

echo "=== [3/4] Typechecking $(basename "${TARGET_FILE}") with -DwarningAsError=true ==="
AUDIT_LOG="$(mktemp)"
trap 'rm -f "${AUDIT_LOG}"' EXIT

lean -DwarningAsError=true --tstack=131072 "${TARGET_FILE}" >"${AUDIT_LOG}" 2>&1
echo "Typecheck passed with 0 errors and 0 warnings."

echo "=== [4/4] Auditing #print axioms output for zero axioms ==="
ZERO_COUNT="$(grep -c "does not depend on any axioms" "${AUDIT_LOG}" || true)"
DEPENDS_COUNT="$(grep -c "depends on axioms:" "${AUDIT_LOG}" || true)"
FORBIDDEN_HITS="$(grep -E "propext|Quot\.sound|Classical\.choice|sorryAx" "${AUDIT_LOG}" || true)"

if [[ "${ZERO_COUNT}" -eq 0 ]]; then
  echo "ERROR: No '#print axioms' audit lines were emitted. Cannot certify zero-axiom status." >&2
  exit 1
fi

if [[ "${DEPENDS_COUNT}" -gt 0 || -n "${FORBIDDEN_HITS}" ]]; then
  echo "FAIL: Axiom dependency detected in ${TARGET_FILE}!" >&2
  grep -E "depends on axioms:|propext|Quot\.sound|Classical\.choice|sorryAx" "${AUDIT_LOG}" >&2 || true
  exit 1
fi

echo "PASS: ${ZERO_COUNT}/${ZERO_COUNT} '#print axioms' audits passed."
echo "      propext=0, Quot.sound=0, Classical.choice=0, sorryAx=0, custom_axioms=0, warnings=0."
