#!/usr/bin/env python3
"""Head-to-head benchmark comparing FieldLean's zero-axiom Setoid reflective tactic
(`u_ring_auto`, Init-only pure CIC, 0 axioms) against Mathlib v4.15.0's classical
`ring` tactic (`[propext, Classical.choice, Quot.sound]`, quotient `Eq`) on five
identical polynomial identities over an arbitrary commutative ring.

IMPORTANT: Mathlib is NEVER added to FieldLean's `lakefile.toml`. By default, this
script uses an isolated temporary checkout in `/tmp/mathlib_v415_bench` (shallow clone
of `mathlib4` tag `v4.15.0` + `lake exe cache get Mathlib/Tactic/Ring.lean`).

Usage:
  python3 verification/benchmarks/compare_mathlib_ring.py
  python3 verification/benchmarks/compare_mathlib_ring.py --mathlib-dir /tmp/mathlib_v415_bench --keep-mathlib
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time

REPO = pathlib.Path(__file__).resolve().parents[2]


def set_unlimited_stack() -> None:
    try:
        _, hard = resource.getrlimit(resource.RLIMIT_STACK)
        resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    except Exception:
        pass


def run_cmd(
    cmd: list[str],
    *,
    cwd: pathlib.Path,
    env: dict[str, str] | None = None,
    check: bool = False,
) -> tuple[int, str, float]:
    t0 = time.monotonic()
    p = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        preexec_fn=set_unlimited_stack,
    )
    dt = time.monotonic() - t0
    if check and p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}\n{p.stdout}")
    return p.returncode, p.stdout, dt


def fieldlean_env() -> dict[str, str]:
    env = os.environ.copy()
    parts = [str(REPO / ".lake" / "build" / "lib")]
    if env.get("LEAN_PATH"):
        parts.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = ":".join(parts)
    return env


def ensure_mathlib(mathlib_dir: pathlib.Path) -> None:
    ring_olean = mathlib_dir / ".lake" / "build" / "lib" / "Mathlib" / "Tactic" / "Ring.olean"
    if ring_olean.exists():
        return
    if not (mathlib_dir / "lakefile.lean").exists() and not (mathlib_dir / "lakefile.toml").exists():
        mathlib_dir.parent.mkdir(parents=True, exist_ok=True)
        run_cmd(
            [
                "git",
                "clone",
                "--depth",
                "1",
                "--branch",
                "v4.15.0",
                "https://github.com/leanprover-community/mathlib4.git",
                str(mathlib_dir),
            ],
            cwd=mathlib_dir.parent,
            check=True,
        )
    run_cmd(["lake", "exe", "cache", "get", "Mathlib/Tactic/Ring.lean"], cwd=mathlib_dir, check=True)


FIELDLEAN_HEADER = """import FieldLean.Core.Normalizers
import FieldLean.Core.Functors.CayleyDicksonAndJets
import FieldLean.Core.DiracSheafTheory
import FieldLean.Automation.URingAuto

open FieldLean.Core
universe u
set_option profiler true
set_option profiler.threshold 1
"""

MATHLIB_HEADER = """import Mathlib.Tactic.Ring

universe u

section Helpers
variable {R : Type u} [CommRing R]

structure MQuat (α : Type u) where
  q0 : α
  q1 : α
  q2 : α
  q3 : α

def mQuatAdd (a b : MQuat R) : MQuat R :=
  ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3⟩
def mQuatNeg (a : MQuat R) : MQuat R :=
  ⟨-a.q0, -a.q1, -a.q2, -a.q3⟩
def mQuatSub (a b : MQuat R) : MQuat R :=
  ⟨a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3⟩
def mQuatConj (a : MQuat R) : MQuat R :=
  ⟨a.q0, -a.q1, -a.q2, -a.q3⟩
def mQuatMul (a b : MQuat R) : MQuat R where
  q0 := ((a.q0 * b.q0 - a.q1 * b.q1) - a.q2 * b.q2) - a.q3 * b.q3
  q1 := ((a.q0 * b.q1 + a.q1 * b.q0) + a.q2 * b.q3) - a.q3 * b.q2
  q2 := ((a.q0 * b.q2 - a.q1 * b.q3) + a.q2 * b.q0) + a.q3 * b.q1
  q3 := ((a.q0 * b.q3 + a.q1 * b.q2) - a.q2 * b.q1) + a.q3 * b.q0
def mQuatNormSq (a : MQuat R) : R :=
  ((a.q0 * a.q0 + a.q1 * a.q1) + a.q2 * a.q2) + a.q3 * a.q3
def mQuatEq (a b : MQuat R) : Prop :=
  a.q0 = b.q0 ∧ a.q1 = b.q1 ∧ a.q2 = b.q2 ∧ a.q3 = b.q3

structure MOct (α : Type u) where
  lo : MQuat α
  hi : MQuat α

def mOctConj (x : MOct R) : MOct R :=
  ⟨mQuatConj x.lo, mQuatNeg x.hi⟩
def mOctMul (x y : MOct R) : MOct R where
  lo := mQuatSub (mQuatMul x.lo y.lo) (mQuatMul (mQuatConj y.hi) x.hi)
  hi := mQuatAdd (mQuatMul y.hi x.lo) (mQuatMul x.hi (mQuatConj y.lo))
def mOctNormSq (x : MOct R) : R :=
  mQuatNormSq x.lo + mQuatNormSq x.hi
def mOctEq (x y : MOct R) : Prop :=
  mQuatEq x.lo y.lo ∧ mQuatEq x.hi y.hi

end Helpers

set_option profiler true
set_option profiler.threshold 1
"""

BENCHMARKS: list[tuple[str, str, str, str]] = [
    (
        "gauss_cubic_3v",
        "Gauss cubic (3v, 1 eq)",
        FIELDLEAN_HEADER
        + """
theorem bench_fl {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (a b c : S.Carrier) :
    let three := R.add (R.add R.one R.one) R.one
    S.equiv
      (R.sub (R.add (R.add (R.mul (R.mul a a) a) (R.mul (R.mul b b) b)) (R.mul (R.mul c c) c))
             (R.mul three (R.mul (R.mul a b) c)))
      (R.mul (R.add (R.add a b) c)
             (R.sub (R.sub (R.sub (R.add (R.add (R.mul a a) (R.mul b b)) (R.mul c c))
                                  (R.mul a b))
                           (R.mul b c))
                    (R.mul c a))) := by
  u_ring_auto

#print axioms bench_fl
""",
        MATHLIB_HEADER
        + """
theorem bench_ml {R : Type u} [CommRing R] (a b c : R) :
    let three : R := (1 + 1) + 1
    (((a * a) * a + (b * b) * b) + (c * c) * c) - three * ((a * b) * c) =
    ((a + b) + c) * (((((a * a + b * b) + c * c) - a * b) - b * c) - c * a) := by
  ring

#print axioms bench_ml
""",
    ),
    (
        "euler_4sq_8v",
        "Euler 4-square (8v, 1 eq)",
        FIELDLEAN_HEADER
        + """
theorem bench_fl {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a1 a2 a3 a4 b1 b2 b3 b4 : S.Carrier) :
    let c1 := R.sub (R.sub (R.sub (R.mul a1 b1) (R.mul a2 b2)) (R.mul a3 b3)) (R.mul a4 b4)
    let c2 := R.sub (R.add (R.add (R.mul a1 b2) (R.mul a2 b1)) (R.mul a3 b4)) (R.mul a4 b3)
    let c3 := R.add (R.add (R.sub (R.mul a1 b3) (R.mul a2 b4)) (R.mul a3 b1)) (R.mul a4 b2)
    let c4 := R.add (R.sub (R.add (R.mul a1 b4) (R.mul a2 b3)) (R.mul a3 b2)) (R.mul a4 b1)
    let nA := R.add (R.add (R.add (R.mul a1 a1) (R.mul a2 a2)) (R.mul a3 a3)) (R.mul a4 a4)
    let nB := R.add (R.add (R.add (R.mul b1 b1) (R.mul b2 b2)) (R.mul b3 b3)) (R.mul b4 b4)
    let nC := R.add (R.add (R.add (R.mul c1 c1) (R.mul c2 c2)) (R.mul c3 c3)) (R.mul c4 c4)
    S.equiv nC (R.mul nA nB) := by
  u_ring_auto

#print axioms bench_fl
""",
        MATHLIB_HEADER
        + """
theorem bench_ml {R : Type u} [CommRing R] (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    let c1 := ((a1 * b1 - a2 * b2) - a3 * b3) - a4 * b4
    let c2 := ((a1 * b2 + a2 * b1) + a3 * b4) - a4 * b3
    let c3 := ((a1 * b3 - a2 * b4) + a3 * b1) + a4 * b2
    let c4 := ((a1 * b4 + a2 * b3) - a3 * b2) + a4 * b1
    let nA := ((a1 * a1 + a2 * a2) + a3 * a3) + a4 * a4
    let nB := ((b1 * b1 + b2 * b2) + b3 * b3) + b4 * b4
    let nC := ((c1 * c1 + c2 * c2) + c3 * c3) + c4 * c4
    nC = nA * nB := by
  ring

#print axioms bench_ml
""",
    ),
    (
        "mat3_det_18v",
        "3x3 det mul (18v, 1 eq)",
        FIELDLEAN_HEADER
        + """
theorem bench_fl {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22
     b00 b01 b02 b10 b11 b12 b20 b21 b22 : S.Carrier) :
    let c00 := R.add (R.add (R.mul a00 b00) (R.mul a01 b10)) (R.mul a02 b20)
    let c01 := R.add (R.add (R.mul a00 b01) (R.mul a01 b11)) (R.mul a02 b21)
    let c02 := R.add (R.add (R.mul a00 b02) (R.mul a01 b12)) (R.mul a02 b22)
    let c10 := R.add (R.add (R.mul a10 b00) (R.mul a11 b10)) (R.mul a12 b20)
    let c11 := R.add (R.add (R.mul a10 b01) (R.mul a11 b11)) (R.mul a12 b21)
    let c12 := R.add (R.add (R.mul a10 b02) (R.mul a11 b12)) (R.mul a12 b22)
    let c20 := R.add (R.add (R.mul a20 b00) (R.mul a21 b10)) (R.mul a22 b20)
    let c21 := R.add (R.add (R.mul a20 b01) (R.mul a21 b11)) (R.mul a22 b21)
    let c22 := R.add (R.add (R.mul a20 b02) (R.mul a21 b12)) (R.mul a22 b22)
    let detA := R.add (R.sub (R.mul a00 (R.sub (R.mul a11 a22) (R.mul a12 a21)))
                             (R.mul a01 (R.sub (R.mul a10 a22) (R.mul a12 a20))))
                      (R.mul a02 (R.sub (R.mul a10 a21) (R.mul a11 a20)))
    let detB := R.add (R.sub (R.mul b00 (R.sub (R.mul b11 b22) (R.mul b12 b21)))
                             (R.mul b01 (R.sub (R.mul b10 b22) (R.mul b12 b20))))
                      (R.mul b02 (R.sub (R.mul b10 b21) (R.mul b11 b20)))
    let detC := R.add (R.sub (R.mul c00 (R.sub (R.mul c11 c22) (R.mul c12 c21)))
                             (R.mul c01 (R.sub (R.mul c10 c22) (R.mul c12 c20))))
                      (R.mul c02 (R.sub (R.mul c10 c21) (R.mul c11 c20)))
    S.equiv detC (R.mul detA detB) := by
  u_ring_auto

#print axioms bench_fl
""",
        MATHLIB_HEADER
        + """
theorem bench_ml {R : Type u} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22
     b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    let c00 := (a00 * b00 + a01 * b10) + a02 * b20
    let c01 := (a00 * b01 + a01 * b11) + a02 * b21
    let c02 := (a00 * b02 + a01 * b12) + a02 * b22
    let c10 := (a10 * b00 + a11 * b10) + a12 * b20
    let c11 := (a10 * b01 + a11 * b11) + a12 * b21
    let c12 := (a10 * b02 + a11 * b12) + a12 * b22
    let c20 := (a20 * b00 + a21 * b10) + a22 * b20
    let c21 := (a20 * b01 + a21 * b11) + a22 * b21
    let c22 := (a20 * b02 + a21 * b12) + a22 * b22
    let detA := (a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20)) + a02 * (a10 * a21 - a11 * a20)
    let detB := (b00 * (b11 * b22 - b12 * b21) - b01 * (b10 * b22 - b12 * b20)) + b02 * (b10 * b21 - b11 * b20)
    let detC := (c00 * (c11 * c22 - c12 * c21) - c01 * (c10 * c22 - c12 * c20)) + c02 * (c10 * c21 - c11 * c20)
    detC = detA * detB := by
  ring

#print axioms bench_ml
""",
    ),
    (
        "oct_degen8_16v",
        "Degen-Graves 8-sq (16v, 9 eqs)",
        FIELDLEAN_HEADER
        + """
theorem bench_fl {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv (uOctMul R x (uOctConj R x))
      ⟨⟨uOctNormSq R x, R.zero, R.zero, R.zero⟩, (UQuatRing R).zero⟩ ∧
    S.equiv (uOctNormSq R (uOctMul R x y)) (R.mul (uOctNormSq R x) (uOctNormSq R y)) := by
  u_ring_auto

#print axioms bench_fl
""",
        MATHLIB_HEADER
        + """
theorem bench_ml {R : Type u} [CommRing R] (x y : MOct R) :
    mOctEq (mOctMul x (mOctConj x)) ⟨⟨mOctNormSq x, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ ∧
    mOctNormSq (mOctMul x y) = mOctNormSq x * mOctNormSq y := by
  dsimp only [mOctEq, mQuatEq, mOctMul, mOctConj, mOctNormSq,
    mQuatAdd, mQuatNeg, mQuatSub, mQuatConj, mQuatMul, mQuatNormSq]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩ <;> ring

#print axioms bench_ml
""",
    ),
    (
        "oct_alt_16v",
        "Octonion alt+anti (16v, 24 eqs)",
        FIELDLEAN_HEADER
        + """
theorem bench_fl {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv (uOctMul R (uOctMul R x x) y) (uOctMul R x (uOctMul R x y)) ∧
    (UOctSetoid S).equiv (uOctMul R (uOctMul R y x) x) (uOctMul R y (uOctMul R x x)) ∧
    (UOctSetoid S).equiv (uOctConj R (uOctMul R x y)) (uOctMul R (uOctConj R y) (uOctConj R x)) := by
  u_ring_auto

#print axioms bench_fl
""",
        MATHLIB_HEADER
        + """
theorem bench_ml {R : Type u} [CommRing R] (x y : MOct R) :
    mOctEq (mOctMul (mOctMul x x) y) (mOctMul x (mOctMul x y)) ∧
    mOctEq (mOctMul (mOctMul y x) x) (mOctMul y (mOctMul x x)) ∧
    mOctEq (mOctConj (mOctMul x y)) (mOctMul (mOctConj y) (mOctConj x)) := by
  dsimp only [mOctEq, mQuatEq, mOctMul, mOctConj,
    mQuatAdd, mQuatNeg, mQuatSub, mQuatConj, mQuatMul]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩,
          ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩,
          ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩⟩ <;> ring

#print axioms bench_ml
""",
    ),
]


def _to_ms(tok: str) -> float:
    if tok.endswith("ms"):
        return float(tok[:-2])
    if tok.endswith("s"):
        return float(tok[:-1]) * 1000.0
    return 0.0


def _fmt_ms(ms: float) -> str:
    if ms >= 1000.0:
        return f"{ms / 1000.0:.2f}s"
    if ms >= 100.0:
        return f"{ms:.0f}ms"
    if ms >= 10.0:
        return f"{ms:.1f}ms"
    return f"{ms:.2f}ms"


def parse_profiler(out: str, *, is_mathlib: bool = False) -> tuple[str, str, str, str]:
    cum = out.split("cumulative profiling times:", 1)[-1] if "cumulative profiling times:" in out else out
    buckets: dict[str, float] = {}
    for line in cum.splitlines():
        m = re.match(r"^\s+([a-zA-Z0-9_ ]+?)\s+([0-9.]+(?:ms|s))\s*$", line)
        if m:
            buckets[m.group(1).strip()] = _to_ms(m.group(2))
    if is_mathlib:
        # Mathlib's `ring` registers its own profiler bucket (`ring`), plus `dsimp` and `tactic execution`.
        tac_ms = buckets.get("ring", 0.0) + buckets.get("dsimp", 0.0) + buckets.get("tactic execution", 0.0)
    else:
        tac_ms = buckets.get("tactic execution", 0.0)
    tci_ms = buckets.get("typeclass inference", 0.0)
    tc_ms = buckets.get("type checking", 0.0)
    m_ax_zero = "does not depend on any axioms" in out
    m_ax = re.search(r"depends on axioms:\s*\[([^\]]+)\]", out)
    if m_ax_zero:
        axioms = "0 (pure CIC)"
    elif m_ax:
        axioms = "[" + ", ".join(x.strip() for x in m_ax.group(1).split(",")) + "]"
    else:
        axioms = "unknown"
    return _fmt_ms(tac_ms), _fmt_ms(tci_ms), _fmt_ms(tc_ms), axioms


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--mathlib-dir",
        type=pathlib.Path,
        default=pathlib.Path("/tmp/mathlib_v415_bench"),
        help="Isolated Mathlib v4.15.0 directory (outside FieldLean).",
    )
    parser.add_argument("--keep-mathlib", action="store_true")
    args = parser.parse_args()

    ensure_mathlib(args.mathlib_dir)
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="compare_mathlib_ring_"))
    all_ok = True
    try:
        print("=== Head-to-Head Ring Benchmark: FieldLean `u_ring_auto` (0 axioms) vs. Mathlib v4.15.0 `ring` ===")
        print(
            f"{'Benchmark':32s} | {'FL tactic':>9s} {'FL tc':>8s} {'FL axioms':>14s} | "
            f"{'ML tactic':>9s} {'ML tci':>8s} {'ML tc':>8s} {'ML axioms'}"
        )
        print("-" * 122)
        for key, label, fl_code, ml_code in BENCHMARKS:
            fl_src = tmp_dir / f"fl_{key}.lean"
            ml_src = tmp_dir / f"ml_{key}.lean"
            fl_src.write_text(fl_code, encoding="utf-8")
            ml_src.write_text(ml_code, encoding="utf-8")

            rc_fl, out_fl, _ = run_cmd(["lean", "--tstack=131072", str(fl_src)], cwd=REPO, env=fieldlean_env())
            rc_ml, out_ml, _ = run_cmd(["lake", "env", "lean", "--tstack=131072", str(ml_src)], cwd=args.mathlib_dir)

            if rc_fl != 0:
                print(f"ERROR in FieldLean {key}:\n{out_fl}", file=sys.stderr)
                all_ok = False
                continue
            if rc_ml != 0:
                print(f"ERROR in Mathlib {key}:\n{out_ml}", file=sys.stderr)
                all_ok = False
                continue

            fl_tac, fl_tci, fl_tc, fl_ax = parse_profiler(out_fl, is_mathlib=False)
            ml_tac, ml_tci, ml_tc, ml_ax = parse_profiler(out_ml, is_mathlib=True)
            print(
                f"{label:32s} | {fl_tac:>9s} {fl_tc:>8s} {fl_ax:>14s} | "
                f"{ml_tac:>9s} {ml_tci:>8s} {ml_tc:>8s} {ml_ax}"
            )
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        if not args.keep_mathlib and args.mathlib_dir.exists():
            shutil.rmtree(args.mathlib_dir, ignore_errors=True)

    print(f"\nCOMPARISON RESULT: {'PASS' if all_ok else 'FAIL'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
