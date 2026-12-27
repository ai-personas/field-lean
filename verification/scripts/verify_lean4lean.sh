#!/usr/bin/env bash
set -euo pipefail

# Independent External-Kernel Verification via Mario Carneiro's Lean4Lean
# Replays compiled FieldLean .olean environments inside Lean4Lean's verified
# Lean-in-Lean typechecker (pinned to digama0/lean4lean @ 9787817 built on
# stock Lean 4.15.0) — completely independent of Lean 4's C++ kernel.
#
# Usage:
#   bash verification/scripts/verify_lean4lean.sh                 # Core (all 10 modules) + Automation
#   bash verification/scripts/verify_lean4lean.sh --bridge        # Also check UniversalCoreBridge
#   bash verification/scripts/verify_lean4lean.sh --all           # Also check full FieldLean.All
#   bash verification/scripts/verify_lean4lean.sh Module.Name     # Check specific module(s)

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
L4L_DIR="${LEAN4LEAN_DIR:-$HOME/.cache/lean4lean}"
L4L_COMMIT="9787817957f50eafb47702f4d23a482f2d6783c2"
L4L_BIN="$L4L_DIR/.lake/build/bin/lean4lean"

ulimit -s unlimited 2>/dev/null || true

if [[ ! -x "$L4L_BIN" ]]; then
  echo ">>> Cloning & building Lean4Lean ($L4L_COMMIT) on stock Lean 4.15.0 into $L4L_DIR ..."
  mkdir -p "$(dirname "$L4L_DIR")"
  if [[ ! -d "$L4L_DIR/.git" ]]; then
    git clone https://github.com/digama0/lean4lean.git "$L4L_DIR"
  fi
  (
    cd "$L4L_DIR"
    git fetch --all --quiet || true
    git checkout --quiet "$L4L_COMMIT"
    echo "leanprover/lean4:v4.15.0" > lean-toolchain
    lake build lean4lean
  )
fi

MODULES=()
if [[ $# -eq 0 ]]; then
  MODULES=("FieldLean.Core.DiracSheafTheory" "FieldLean.Automation.URingAutoTests")
else
  for arg in "$@"; do
    case "$arg" in
      --core)
        MODULES+=("FieldLean.Core.DiracSheafTheory")
        ;;
      --automation)
        MODULES+=("FieldLean.Automation.URingAutoTests")
        ;;
      --bridge)
        MODULES+=("FieldLean.Core.DiracSheafTheory" "FieldLean.Automation.URingAutoTests" "FieldLean.Synthesis.UniversalCoreBridge")
        ;;
      --all)
        MODULES+=("FieldLean.Core.DiracSheafTheory" "FieldLean.Automation.URingAutoTests" "FieldLean.All")
        ;;
      *)
        MODULES+=("$arg")
        ;;
    esac
  done
fi

cd "$REPO_ROOT"
for mod in "${MODULES[@]}"; do
  if [[ "$mod" == FieldLean.Automation.* ]]; then
    echo ">>> [Lean4Lean] Externally type-checking $mod ..."
    t0="$(date +%s.%N)"
    lake env "$L4L_BIN" "$mod"
  else
    echo ">>> [Lean4Lean --fresh] Externally type-checking transitive closure of $mod ..."
    t0="$(date +%s.%N)"
    lake env "$L4L_BIN" --fresh "$mod"
  fi
  t1="$(date +%s.%N)"
  dt="$(python3 -c "print(f'{float(\"$t1\") - float(\"$t0\"):.2f}')")"
  echo "    [PASS] Lean4Lean verified $mod cleanly in ${dt}s (exit=0)"
done
