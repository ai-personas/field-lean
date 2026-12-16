#!/usr/bin/env bash
# Zero-axiom & zero-warning verification script for FieldLean (v1.76.0 + M177 preview)
# Release scope:
#   - Unified monolith (lean/axiomatic_circuits.lean): 176 modules (M01-M176), 262,355 lines
#     (14,496,426 bytes), 6,769 zero-axiom theorems (5,049 public + 1,720 private),
#     5,050/5,050 '#print axioms' audits
#   - Standalone M175 monograph (lean/m175_non_ordered_field_complex_ext_monograph.lean):
#     8,011 lines, 538 zero-axiom theorems (242 public + 296 private, 242 '#print axioms' audits)
#   - Standalone M176 monograph (lean/m176_non_ordered_field_self_sustaining_generation_monograph.lean):
#     19,886 lines, 556 zero-axiom theorems (308 public + 248 private, 308 '#print axioms' audits)
#   - Standalone M177 preview monograph (lean/m177_zero_axiom_categorical_root_foundation_monograph.lean):
#     2,376 lines, 114 zero-axiom theorems (13 '#print axioms' audits)
# Usage:
#   ./lean/verify_zero_axioms.sh [path/to/target.lean]
#   ./lean/verify_zero_axioms.sh --m175
#   ./lean/verify_zero_axioms.sh --m176
#   ./lean/verify_zero_axioms.sh --m177
#   ./lean/verify_zero_axioms.sh --lake

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
EXPECTED_TOOLCHAIN="4.15.0"
ZIP_BUNDLE="${SCRIPT_DIR}/field_lean_v176_176modules_6769theorems_zero_axiom.zip"
M175_MONOGRAPH="${SCRIPT_DIR}/m175_non_ordered_field_complex_ext_monograph.lean"
M176_MONOGRAPH="${SCRIPT_DIR}/m176_non_ordered_field_self_sustaining_generation_monograph.lean"
M177_MONOGRAPH="${SCRIPT_DIR}/m177_zero_axiom_categorical_root_foundation_monograph.lean"
USE_LAKE=0
LAKE_TARGET="AxiomaticCircuits"
TARGET_FILE="${SCRIPT_DIR}/axiomatic_circuits.lean"
MIN_AUDITS=5050

for arg in "$@"; do
  case "$arg" in
    --lake)
      USE_LAKE=1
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
      MIN_AUDITS=13
      ;;
    -h|--help)
      echo "Usage: $0 [--lake] [--m175|--m176|--m177|target.lean]"
      echo "  Default: verifies lean/axiomatic_circuits.lean (v1.76.0: 176 modules, 6,769 theorems,"
      echo "           5,050 '#print axioms' audits) with 'lean -DwarningAsError=true --tstack=131072'."
      echo "  --m175:  verifies m175_non_ordered_field_complex_ext_monograph.lean (242 '#print axioms')."
      echo "  --m176:  verifies m176_non_ordered_field_self_sustaining_generation_monograph.lean (308 '#print axioms')."
      echo "  --m177:  verifies m177_zero_axiom_categorical_root_foundation_monograph.lean (13 '#print axioms')."
      echo "  --lake:  also runs 'lake build <target>' from the repository root."
      exit 0
      ;;
    *)
      TARGET_FILE="$arg"
      MIN_AUDITS=1
      case "$(basename "$arg")" in
        m175_non_ordered_field_complex_ext_monograph.lean)
          LAKE_TARGET="M175Monograph"
          MIN_AUDITS=242
          ;;
        m176_non_ordered_field_self_sustaining_generation_monograph.lean)
          LAKE_TARGET="M176Monograph"
          MIN_AUDITS=308
          ;;
        m177_zero_axiom_categorical_root_foundation_monograph.lean)
          LAKE_TARGET="M177Monograph"
          MIN_AUDITS=13
          ;;
        axiomatic_circuits.lean)
          LAKE_TARGET="AxiomaticCircuits"
          MIN_AUDITS=5050
          ;;
        *)
          LAKE_TARGET="AxiomaticCircuits"
          ;;
      esac
      ;;
  esac
done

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

(cd "${REPO_ROOT}" && lean -DwarningAsError=true --tstack=131072 "${TARGET_FILE}") >"${AUDIT_LOG}" 2>&1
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
