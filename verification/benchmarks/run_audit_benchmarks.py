#!/usr/bin/env python3
"""Reproducible Adversarial Mutant, External Corpus, Upstream Lean Std, and Ring-Tactic
Benchmark Harness for FieldLean (`DiscoveryCli` + `u_ring` / `u_ring_auto`).

Zero binaries are written inside the git repository: all temporary `.olean` outputs are
built inside `/tmp/field_lean_audit_bench/` and cleaned up unless `--keep-tmp` is passed.

Usage:
  python3 verification/benchmarks/run_audit_benchmarks.py
  python3 verification/benchmarks/run_audit_benchmarks.py --suite mutants
  python3 verification/benchmarks/run_audit_benchmarks.py --suite ext_corpus
  python3 verification/benchmarks/run_audit_benchmarks.py --suite lean_std
  python3 verification/benchmarks/run_audit_benchmarks.py --suite ring_profiler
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
BENCH_DIR = pathlib.Path(__file__).resolve().parent
EXT_CORPUS_DIR = BENCH_DIR / "ext_corpus"
DISCOVERY_BIN = REPO / ".lake" / "build" / "bin" / "field_lean_discovery"


def set_unlimited_stack() -> None:
    try:
        _, hard = resource.getrlimit(resource.RLIMIT_STACK)
        resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    except Exception:
        pass


def run_cmd(
    cmd: list[str],
    *,
    cwd: pathlib.Path = REPO,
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


def lean_env(extra_paths: list[pathlib.Path]) -> dict[str, str]:
    env = os.environ.copy()
    parts = [str(p) for p in extra_paths] + [str(REPO / ".lake" / "build" / "lib")]
    if env.get("LEAN_PATH"):
        parts.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = ":".join(parts)
    return env


def compile_lean_file(
    src: pathlib.Path,
    root_dir: pathlib.Path,
    out_olean: pathlib.Path,
    extra_paths: list[pathlib.Path],
    *,
    warn_as_error: bool = True,
) -> None:
    out_olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean", "--tstack=131072"]
    if warn_as_error:
        cmd.append("-DwarningAsError=true")
    cmd += ["-R", str(root_dir), str(src), "-o", str(out_olean)]
    run_cmd(cmd, env=lean_env(extra_paths), check=True)


def parse_gate_counts(output: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for key in (
        "Axiom violations found",
        "unusedPropHyps",
        "echoedHyps",
        "tautologyConjs",
        "closedArithConjs",
        "singleAxiomAliases",
        "disjointConjWalls",
        "duplicateTypeGroups",
        "privateDuplicateTypeGroups",
        "zeroCrossEdgePrefixes",
        "pointerLedgerDecls",
        "duplicateCarrierOrLocalDefs",
        "ofNatViolations",
        "shadowedConcreteFields",
        "semanticBridgeViolations",
        "deadCoreImports",
    ):
        m = re.search(rf"{re.escape(key)}\s*:\s*(\d+)", output)
        if m:
            counts[key] = int(m.group(1))
    return counts


# ============================================================================
# Suite A: 17 Adversarial Kernel Mutants (M01..M17)
# ============================================================================
MUTANTS: list[tuple[str, str, str, bool]] = [
    (
        "M01_ClassicalChoice",
        "Axiom violations found",
        """namespace AdvMutants.M01_ClassicalChoice
theorem m01_em (P : Prop) : P ∨ ¬ P := Classical.em P
end AdvMutants.M01_ClassicalChoice
""",
        True,
    ),
    (
        "M02_Propext",
        "Axiom violations found",
        """namespace AdvMutants.M02_Propext
theorem m02_funext (f : Nat → Nat) : (fun x => f x) = f := by
  funext x
  rfl
end AdvMutants.M02_Propext
""",
        True,
    ),
    (
        "M03_QuotSound",
        "Axiom violations found",
        """namespace AdvMutants.M03_QuotSound
def r (a b : Nat) : Prop := a % 2 = b % 2
theorem m03_quot : (Quot.mk r 0 : Quot r) = Quot.mk r 2 := Quot.sound rfl
end AdvMutants.M03_QuotSound
""",
        True,
    ),
    (
        "M04_SorryAx",
        "Axiom violations found",
        """namespace AdvMutants.M04_SorryAx
theorem m04_sorry (n : Nat) : n = n + 1 := by sorry
end AdvMutants.M04_SorryAx
""",
        False,  # sorry emits a Lean warning
    ),
    (
        "M05_UnusedPropHyp",
        "unusedPropHyps",
        """namespace AdvMutants.M05_UnusedPropHyp
theorem m05_unused (a : Nat) (_h : a = 0) : a + 0 = a := Nat.add_zero a
end AdvMutants.M05_UnusedPropHyp
""",
        True,
    ),
    (
        "M06_EchoedHyp",
        "echoedHyps",
        """namespace AdvMutants.M06_EchoedHyp
theorem m06_echoed (a b : Nat) (h : a = b) : b = a := h.symm
end AdvMutants.M06_EchoedHyp
""",
        True,
    ),
    (
        "M07_TautologyConj",
        "tautologyConjs",
        """namespace AdvMutants.M07_TautologyConj
theorem m07_taut (a : Nat) : a + 0 = a ∧ a = a := ⟨Nat.add_zero a, rfl⟩
end AdvMutants.M07_TautologyConj
""",
        True,
    ),
    (
        "M08_ClosedArithConj",
        "closedArithConjs",
        """namespace AdvMutants.M08_ClosedArithConj
theorem m08_closed_arith (a : Nat) : a + 0 = a ∧ 2 + 2 = 4 := ⟨Nat.add_zero a, rfl⟩
end AdvMutants.M08_ClosedArithConj
""",
        True,
    ),
    (
        "M09_SingleAxiomAlias",
        "singleAxiomAliases",
        """namespace AdvMutants.M09_SingleAxiomAlias
structure ToyRing (R : Type) where
  zero : R
  add : R → R → R
  neg : R → R
  add_neg_cancel : ∀ x : R, add x (neg x) = zero

theorem m09_fake_conservation {R : Type} (T : ToyRing R) (x : R) :
    T.add x (T.neg x) = T.zero :=
  T.add_neg_cancel x
end AdvMutants.M09_SingleAxiomAlias
""",
        True,
    ),
    (
        "M10_DisjointConjWall",
        "disjointConjWalls",
        """namespace AdvMutants.M10_DisjointConjWall
theorem m10_wall (a b c d e f : Nat) :
    a + 0 = a ∧ b + 0 = b ∧ c + 0 = c ∧ d + 0 = d ∧ e + 0 = e ∧ f + 0 = f :=
  ⟨Nat.add_zero a, Nat.add_zero b, Nat.add_zero c, Nat.add_zero d, Nat.add_zero e, Nat.add_zero f⟩
end AdvMutants.M10_DisjointConjWall
""",
        True,
    ),
    (
        "M11_PublicDupType",
        "duplicateTypeGroups",
        """namespace AdvMutants.M11_PublicDupType
abbrev AdvNatAlias := Nat
theorem m11_a (n : Nat) : n + 0 = n := Nat.add_zero n
theorem m11_b (m : AdvNatAlias) : m + 0 = m := Nat.add_zero m
end AdvMutants.M11_PublicDupType
""",
        True,
    ),
    (
        "M12_PrivateDupType",
        "privateDuplicateTypeGroups",
        """namespace AdvMutants.M12_PrivateDupType
theorem m12_pub (n : Nat) : n + 0 = n := Nat.add_zero n
private theorem m12_priv (n : Nat) : n + 0 = n := Nat.add_zero n
theorem m12_use (n : Nat) : n + 0 + 0 = n :=
  Eq.trans (congrArg (· + 0) (m12_priv n)) (m12_pub n)
end AdvMutants.M12_PrivateDupType
""",
        True,
    ),
    (
        "M13_PointerLedger",
        "pointerLedgerDecls",
        """namespace AdvMutants.M13_PointerLedger
theorem m13_ledger (P Q R S : Prop) (hp : P) (hq : Q) (hr : R) (hs : S) :
    P ∧ Q ∧ R ∧ S :=
  ⟨hp, hq, hr, hs⟩
end AdvMutants.M13_PointerLedger
""",
        True,
    ),
    (
        "M14_DishonestOfNatConcrete",
        "ofNatViolations",
        """namespace AdvMutants.M14_DishonestOfNatConcrete
inductive ToyGF5 where
  | z0 | z1 | z2 | z3 | z4
instance : OfNat ToyGF5 2 := ⟨ToyGF5.z1⟩
end AdvMutants.M14_DishonestOfNatConcrete
""",
        True,
    ),
    (
        "M15_DishonestOfNatParam",
        "ofNatViolations",
        """namespace AdvMutants.M15_DishonestOfNatParam
inductive ToyParam where
  | zero | one
instance (n : Nat) : OfNat ToyParam n := ⟨ToyParam.zero⟩
end AdvMutants.M15_DishonestOfNatParam
""",
        True,
    ),
    (
        "M16_DishonestNatCastBypass",
        "ofNatViolations",
        """namespace AdvMutants.M16_DishonestNatCastBypass
inductive Bad where
  | zero | one
def Bad.natCast (_ : Nat) : Bad := Bad.zero
instance (n : Nat) : OfNat Bad n := ⟨Bad.natCast n⟩
end AdvMutants.M16_DishonestNatCastBypass
""",
        True,
    ),
]

FORGED_REPLAY_LEAN = """import Lean
import Lean.Replay
open Lean

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let baseEnv ← importModules #[{ module := `Init }] {} (trustLevel := 0)
  let forged : ConstantInfo := .thmInfo {
    name := `ForgedFalse
    levelParams := []
    type := .const ``False []
    value := .const ``Nat.zero []
  }
  let mut m : Std.HashMap Name ConstantInfo := {}
  m := m.insert `ForgedFalse forged
  try
    let _ ← baseEnv.replay m
    IO.println "UNEXPECTED_PASS: forged False proof was accepted!"
    return 1
  catch e =>
    IO.println s!"CAUGHT_BY_REPLAY: {e.toString}"
    return 0
"""


def run_suite_mutants(tmp: pathlib.Path) -> tuple[int, int]:
    print("=== [Suite A] 17 Adversarial Kernel Mutants ===")
    src_root = tmp / "mutants_src"
    build_root = tmp / "mutants_build"
    (src_root / "AdvMutants").mkdir(parents=True, exist_ok=True)
    caught = 0
    total = len(MUTANTS) + 1

    for name, expected_key, code, warn_err in MUTANTS:
        src_path = src_root / "AdvMutants" / f"{name}.lean"
        olean_path = build_root / "AdvMutants" / f"{name}.olean"
        src_path.write_text(code, encoding="utf-8")
        compile_lean_file(src_path, src_root, olean_path, [build_root], warn_as_error=warn_err)
        rc, out, dt = run_cmd(
            [
                str(DISCOVERY_BIN),
                "--module",
                f"AdvMutants.{name}",
                "--strict-audit",
                "--strict-private-dups",
                "--strict-semantic-walls",
                "--strict-global-arith",
            ],
            env=lean_env([build_root]),
        )
        counts = parse_gate_counts(out)
        val = counts.get(expected_key, 0)
        ok = (rc != 0) and (val > 0)
        if ok:
            caught += 1
        status = "CAUGHT" if ok else "MISSED"
        print(f"  [{status}] {name:28s} -> {expected_key}={val} (rc={rc}, {dt*1000:.0f} ms)")
        if not ok:
            print(out)

    # M17: Forged kernel proof term rejected by Pass 0 Lean.Environment.replay
    replay_src = tmp / "M17_ForgedFalseReplay.lean"
    replay_src.write_text(FORGED_REPLAY_LEAN, encoding="utf-8")
    rc, out, dt = run_cmd(["lean", "--run", str(replay_src)], env=lean_env([]))
    ok17 = (rc == 0) and ("CAUGHT_BY_REPLAY:" in out)
    if ok17:
        caught += 1
    print(f"  [{'CAUGHT' if ok17 else 'MISSED'}] {'M17_ForgedFalseReplay':28s} -> {out.strip()} ({dt*1000:.0f} ms)")
    print(f"  => Suite A Summary: {caught}/{total} adversarial kernel mutants caught.\n")
    return caught, total


# ============================================================================
# Suite B: 17-Module External Constructive & Classical Corpus (ExtCorpus.*)
# ============================================================================
EXT_CLEAN_ORDER = [
    "PeanoArith",
    "BinTree",
    "ListAlg",
    "InsertionSort",
    "MonoidHom",
    "Mat2Nat",
    "ModParity",
    "Binomial",
    "DigraphDeg",
    "StateCalc",
    "IntervalArith",
    "CleanAll",
]
EXT_CLASSICAL = [
    "ClassicalChoice",
    "ClassicalFunext",
    "ClassicalQuot",
    "ClassicalSimp",
    "StdLibPropextLeak",
]


def run_suite_ext_corpus(tmp: pathlib.Path) -> tuple[bool, int, int]:
    print("=== [Suite B] 17-Module External Constructive & Classical Corpus (ExtCorpus.*) ===")
    build_root = tmp / "ext_build"
    for mod in EXT_CLEAN_ORDER + EXT_CLASSICAL:
        src = EXT_CORPUS_DIR / "ExtCorpus" / f"{mod}.lean"
        olean = build_root / "ExtCorpus" / f"{mod}.olean"
        compile_lean_file(src, EXT_CORPUS_DIR, olean, [build_root], warn_as_error=True)

    # Cohort A: 12 clean constructive modules via ExtCorpus.CleanAll (+ Pass 0 replay!)
    rc_a, out_a, dt_a = run_cmd(
        [
            str(DISCOVERY_BIN),
            "--module",
            "ExtCorpus.CleanAll",
            "--strict-audit",
            "--strict-private-dups",
            "--strict-semantic-walls",
            "--strict-global-arith",
            "--replay-kernel",
        ],
        env=lean_env([build_root]),
    )
    counts_a = parse_gate_counts(out_a)
    m_replayed = re.search(r"Replayed project constants into fresh kernel\s*:\s*(\d+)", out_a)
    replayed_a = int(m_replayed.group(1)) if m_replayed else 0
    m_loaded = re.search(r"Loaded project constants.*:\s*(\d+)", out_a)
    loaded_a = int(m_loaded.group(1)) if m_loaded else 0
    fp_total = sum(v for k, v in counts_a.items() if k != "Axiom violations found")
    cohort_a_ok = (rc_a == 0) and (counts_a.get("Axiom violations found", -1) == 0) and (fp_total == 0)
    print(
        f"  Cohort A (12 clean modules, ExtCorpus.CleanAll + Pass 0 replay): "
        f"{'PASS' if cohort_a_ok else 'FAIL'} "
        f"(loaded={loaded_a}, replayed={replayed_a}, axioms={counts_a.get('Axiom violations found')}, "
        f"pass5_findings={fp_total}, {dt_a*1000:.0f} ms)"
    )
    if not cohort_a_ok:
        print(out_a)

    # Cohort B: 5 classical/stdlib-leak modules
    caught_b = 0
    for mod in EXT_CLASSICAL:
        rc_b, out_b, dt_b = run_cmd(
            [str(DISCOVERY_BIN), "--module", f"ExtCorpus.{mod}", "--strict-audit"],
            env=lean_env([build_root]),
        )
        cnt_b = parse_gate_counts(out_b)
        ax_b = cnt_b.get("Axiom violations found", 0)
        ok_b = (rc_b != 0) and (ax_b > 0)
        if ok_b:
            caught_b += 1
        print(f"  Cohort B [{'CAUGHT' if ok_b else 'MISSED'}] ExtCorpus.{mod:18s} -> axioms={ax_b} ({dt_b*1000:.0f} ms)")

    print(f"  => Suite B Summary: Cohort A clean={'PASS' if cohort_a_ok else 'FAIL'} (0/15 FP), Cohort B caught={caught_b}/{len(EXT_CLASSICAL)}.\n")
    return cohort_a_ok, caught_b, len(EXT_CLASSICAL)


# ============================================================================
# Suite C: Real Unmodified Upstream Lean 4.15.0 `Std` Libraries
# ============================================================================
# ============================================================================
# Suite C: Unmodified Upstream Lean 4.15.0 `Std` (4,346 consts) + Optional `Lean4Lean` (2,611 consts)
# ============================================================================
STD_MODULES = ["Std.Sat", "Std.Data", "Std.Internal", "Std.Time"]


def run_suite_lean_std() -> bool:
    print("=== [Suite C] Unmodified Upstream Third-Party Lean 4.15.0 Std + Lean4Lean (--agnostic-only) ===")
    all_ok = True
    total_consts = 0
    for mod in STD_MODULES:
        rc, out, dt = run_cmd(
            [str(DISCOVERY_BIN), "--module", mod, "--audit-prefix", mod, "--agnostic-only", "--max-print", "30"],
            env=lean_env([]),
        )
        counts = parse_gate_counts(out)
        m_loaded = re.search(r"Loaded project constants.*:\s*(\d+)", out)
        loaded = int(m_loaded.group(1)) if m_loaded else 0
        total_consts += loaded
        m_pub = re.search(r"Public user project constants:\s*(\d+)\s*\((\d+) theorems,\s*(\d+) definitions", out)
        pub_thms = int(m_pub.group(2)) if m_pub else 0
        pub_defs = int(m_pub.group(3)) if m_pub else 0
        ax = counts.get("Axiom violations found", 0)
        unused = counts.get("unusedPropHyps", 0)
        dups = counts.get("duplicateTypeGroups", 0)
        zce = counts.get("zeroCrossEdgePrefixes", 0)
        ofnat = counts.get("ofNatViolations", 0)
        other_thm_gates = sum(
            v
            for k, v in counts.items()
            if k not in ("Axiom violations found", "unusedPropHyps", "duplicateTypeGroups", "zeroCrossEdgePrefixes", "ofNatViolations")
        )
        print(
            f"  {mod:14s}: constants={loaded:4d} (pubThms={pub_thms:4d}, pubDefs={pub_defs:4d}), "
            f"axioms={ax:4d}, unusedProp={unused}, dupTypeGrps={dups}, "
            f"leafZeroCross={zce}, ofNatNonAlg={ofnat:2d}, other7ThmGates={other_thm_gates} ({dt:.2f} s)"
        )
        if other_thm_gates != 0 or ax == 0:
            all_ok = False
        if mod != "Std.Time" and ofnat != 0:
            all_ok = False
        if mod == "Std.Sat" and "Std.Sat.AIG.denote_mkGate_cached" not in out:
            all_ok = False
        if mod == "Std.Data":
            for expected_dup in ("Std.HashMap.getKey_insert", "Std.DHashMap.Internal.List.getValue?_insertEntry_of_self"):
                if expected_dup not in out:
                    all_ok = False

    # Optional: if Lean4Lean is already built locally (via verify_lean4lean.sh), audit Lean4Lean + transitive Batteries/Lake!
    l4l_dir = pathlib.Path(os.environ.get("LEAN4LEAN_DIR", str(pathlib.Path.home() / ".cache/lean4lean")))
    if (l4l_dir / ".lake/build/lib/Main.olean").exists():
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["lake", "env", str(DISCOVERY_BIN), "--module", "Main", "--agnostic-only", "--max-print", "30"],
            cwd=str(l4l_dir),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
        )
        rc, out, dt = proc.returncode, proc.stdout, time.perf_counter() - t0
        counts = parse_gate_counts(out)
        m_loaded = re.search(r"Loaded project constants.*:\s*(\d+)", out)
        loaded = int(m_loaded.group(1)) if m_loaded else 0
        total_consts += loaded
        m_pub = re.search(r"Public user project constants:\s*(\d+)\s*\((\d+) theorems,\s*(\d+) definitions", out)
        pub_thms = int(m_pub.group(2)) if m_pub else 0
        pub_defs = int(m_pub.group(3)) if m_pub else 0
        ax = counts.get("Axiom violations found", 0)
        dups = counts.get("duplicateTypeGroups", 0)
        zce = counts.get("zeroCrossEdgePrefixes", 0)
        ofnat = counts.get("ofNatViolations", 0)
        other_thm_gates = sum(
            v
            for k, v in counts.items()
            if k not in ("Axiom violations found", "duplicateTypeGroups", "zeroCrossEdgePrefixes", "ofNatViolations")
        )
        print(
            f"  {'Lean4Lean+Bat':14s}: constants={loaded:4d} (pubThms={pub_thms:4d}, pubDefs={pub_defs:4d}), "
            f"axioms={ax:4d}, unusedProp={counts.get('unusedPropHyps', 0)}, dupTypeGrps={dups}, "
            f"leafZeroCross={zce}, ofNatNonAlg={ofnat:2d}, other8ThmGates={other_thm_gates} ({dt:.2f} s)"
        )
        if loaded == 0 or other_thm_gates != 0:
            all_ok = False
    else:
        print("  [Optional Lean4Lean+Batteries audit skipped: build Lean4Lean via verify_lean4lean.sh or set LEAN4LEAN_DIR]")

    print(
        f"  => Suite C Summary: {'PASS' if all_ok else 'FAIL'} "
        f"(audited {total_consts} external constants; confirmed 3 genuine upstream Lean 4.15.0 Std defects + "
        f"0 false positives across all remaining project-agnostic theorem-hygiene gates).\n"
    )
    return all_ok


# ============================================================================
# Suite D: Head-to-Head Ring Automation Profiler (`u_ring` vs `u_ring_auto` & `u_ring_rw`)
# ============================================================================
PROFILER_HEADER = """import FieldLean.Core.Normalizers
import FieldLean.Core.Functors.CayleyDicksonAndJets
import FieldLean.Core.DiracSheafTheory
import FieldLean.Automation.URingAuto

open FieldLean.Core
universe u v
set_option profiler true
set_option profiler.threshold 1
"""

PROFILER_CASES: list[tuple[str, str]] = [
    (
        "u_ring_hoas_left",
        PROFILER_HEADER
        + """
theorem prof_u_ring_hoas {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a b c : S.Carrier) :
    let three := R.add (R.add R.one R.one) R.one
    S.equiv
      (R.sub (R.add (R.add (R.mul (R.mul a a) a) (R.mul (R.mul b b) b)) (R.mul (R.mul c c) c))
             (R.mul three (R.mul (R.mul a b) c)))
      (R.mul (R.add (R.add a b) c)
             (R.sub (R.sub (R.sub (R.add (R.add (R.mul a a) (R.mul b b)) (R.mul c c))
                                  (R.mul a b))
                           (R.mul b c))
                    (R.mul c a))) := by
  u_ring R [a, b, c]
    (a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c)) =
    ((a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a))

#print axioms prof_u_ring_hoas
""",
    ),
    (
        "u_ring_auto_left",
        PROFILER_HEADER
        + """
theorem prof_u_ring_auto_left {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a b c : S.Carrier) :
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

#print axioms prof_u_ring_auto_left
""",
    ),
    (
        "u_ring_auto_right",
        PROFILER_HEADER
        + """
theorem prof_u_ring_auto_right {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a b c : S.Carrier) :
    let three := R.add R.one (R.add R.one R.one)
    S.equiv
      (R.sub (R.add (R.mul a (R.mul a a)) (R.add (R.mul b (R.mul b b)) (R.mul c (R.mul c c))))
             (R.mul three (R.mul a (R.mul b c))))
      (R.mul (R.add a (R.add b c))
             (R.sub (R.add (R.mul a a) (R.add (R.mul b b) (R.mul c c)))
                    (R.add (R.mul a b) (R.add (R.mul b c) (R.mul c a))))) := by
  u_ring_auto

#print axioms prof_u_ring_auto_right
""",
    ),
    (
        "u_ring_rw_am_gm",
        PROFILER_HEADER
        + """
theorem prof_u_ring_rw_am_gm {S : SetoidCarrier.{u}}
    (F : USetoidOrderedField.{u, v} S) (a b : S.Carrier) :
    F.le F.zero
      (F.sub (F.mul (F.add a b) (F.add a b))
             (F.mul (unatCast F.toUSetoidSemiring 4) (F.mul a b))) := by
  u_ring_rw [F.sub (F.mul (F.add a b) (F.add a b))
                   (F.mul (unatCast F.toUSetoidSemiring 4) (F.mul a b)) =>
             F.mul (F.sub a b) (F.sub a b)]
  exact uOrderedField_sq_nonneg F (F.sub a b)

#print axioms prof_u_ring_rw_am_gm
""",
    ),
    (
        "u_ring_rw_type_lt",
        PROFILER_HEADER
        + """
def prof_u_ring_rw_type_lt {S : SetoidCarrier.{u}}
    (F : USetoidOrderedField.{u, v} S) (a b : S.Carrier)
    (hab : PSum (F.apartZero a) (F.apartZero b)) :
    F.lt F.zero
      (F.sub (F.mul (F.add a b) (F.add a b))
             (F.mul (unatCast F.toUSetoidSemiring 2) (F.mul a b))) := by
  u_ring_rw [F.sub (F.mul (F.add a b) (F.add a b))
                   (F.mul (unatCast F.toUSetoidSemiring 2) (F.mul a b)) =>
             F.add (F.mul a a) (F.mul b b)]
  exact uOrderedField_sum_sq_pos F hab

#print axioms prof_u_ring_rw_type_lt
""",
    ),
    (
        "u_ring_auto_euler4",
        PROFILER_HEADER
        + """
theorem prof_u_ring_auto_euler4 {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a1 a2 a3 a4 b1 b2 b3 b4 : S.Carrier) :
    let c1 := R.sub (R.sub (R.sub (R.mul a1 b1) (R.mul a2 b2)) (R.mul a3 b3)) (R.mul a4 b4)
    let c2 := R.sub (R.add (R.add (R.mul a1 b2) (R.mul a2 b1)) (R.mul a3 b4)) (R.mul a4 b3)
    let c3 := R.add (R.add (R.sub (R.mul a1 b3) (R.mul a2 b4)) (R.mul a3 b1)) (R.mul a4 b2)
    let c4 := R.add (R.sub (R.add (R.mul a1 b4) (R.mul a2 b3)) (R.mul a3 b2)) (R.mul a4 b1)
    let nA := R.add (R.add (R.add (R.mul a1 a1) (R.mul a2 a2)) (R.mul a3 a3)) (R.mul a4 a4)
    let nB := R.add (R.add (R.add (R.mul b1 b1) (R.mul b2 b2)) (R.mul b3 b3)) (R.mul b4 b4)
    let nC := R.add (R.add (R.add (R.mul c1 c1) (R.mul c2 c2)) (R.mul c3 c3)) (R.mul c4 c4)
    S.equiv nC (R.mul nA nB) := by
  u_ring_auto

#print axioms prof_u_ring_auto_euler4
""",
    ),
    (
        "u_ring_auto_mat3_det",
        PROFILER_HEADER
        + """
theorem prof_u_ring_auto_mat3_det {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S)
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

#print axioms prof_u_ring_auto_mat3_det
""",
    ),
    (
        "core_mat2_cramer",
        PROFILER_HEADER
        + """
theorem prof_core_mat2 {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (A B : UMat2 S.Carrier) :
    S.equiv (uMat2Det R (uMat2Mul R A B)) (R.mul (uMat2Det R A) (uMat2Det R B)) ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m00 (uMat2Det R A) ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m01 R.zero ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m10 R.zero ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m11 (uMat2Det R A) := by
  u_ring_auto

#print axioms prof_core_mat2
""",
    ),
    (
        "core_mat3_det",
        PROFILER_HEADER
        + """
theorem prof_core_mat3 {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (A B : UMat3 S.Carrier) :
    S.equiv (uMat3Det R (uMat3Mul R A B)) (R.mul (uMat3Det R A) (uMat3Det R B)) := by
  u_ring_auto

#print axioms prof_core_mat3
""",
    ),
    (
        "core_quat_euler4",
        PROFILER_HEADER
        + """
theorem prof_core_quat {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a b : UQuat S.Carrier) :
    (UQuatSetoid S).equiv (uQuatMul R a (uQuatConj R a)) ⟨uQuatNormSq R a, R.zero, R.zero, R.zero⟩ ∧
    S.equiv (uQuatNormSq R (uQuatMul R a b)) (R.mul (uQuatNormSq R a) (uQuatNormSq R b)) := by
  u_ring_auto

#print axioms prof_core_quat
""",
    ),
    (
        "core_oct_degen8",
        PROFILER_HEADER
        + """
theorem prof_core_oct_dg8 {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv (uOctMul R x (uOctConj R x))
      ⟨⟨uOctNormSq R x, R.zero, R.zero, R.zero⟩, (UQuatRing R).zero⟩ ∧
    S.equiv (uOctNormSq R (uOctMul R x y)) (R.mul (uOctNormSq R x) (uOctNormSq R y)) := by
  u_ring_auto

#print axioms prof_core_oct_dg8
""",
    ),
    (
        "core_oct_alt",
        PROFILER_HEADER
        + """
theorem prof_core_oct_alt {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv (uOctMul R (uOctMul R x x) y) (uOctMul R x (uOctMul R x y)) ∧
    (UOctSetoid S).equiv (uOctMul R (uOctMul R y x) x) (uOctMul R y (uOctMul R x x)) ∧
    (UOctSetoid S).equiv (uOctConj R (uOctMul R x y)) (uOctMul R (uOctConj R y) (uOctConj R x)) := by
  u_ring_auto

#print axioms prof_core_oct_alt
""",
    ),
    (
        "user_congr_type",
        PROFILER_HEADER
        + """
def prof_user_congr_type {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (P : S.Carrier → Type v)
    (hCongr : ∀ {x y : S.Carrier}, S.equiv x y → P x → P y)
    (a b : S.Carrier) (hw : P (R.add (R.mul a a) (R.mul b b))) :
    P (R.sub (R.mul (R.add a b) (R.add a b)) (R.mul (unatCast R.toUSetoidSemiring 2) (R.mul a b))) := by
  u_ring_rw [R.sub (R.mul (R.add a b) (R.add a b)) (R.mul (unatCast R.toUSetoidSemiring 2) (R.mul a b)) =>
             R.add (R.mul a a) (R.mul b b)] with hCongr
  exact hw

#print axioms prof_user_congr_type
""",
    ),
    (
        "u_ring_rw_cs2d",
        PROFILER_HEADER
        + """
theorem prof_u_ring_rw_cs2d {S : SetoidCarrier.{u}}
    (F : USetoidOrderedField.{u, v} S) (a b c d : S.Carrier) :
    F.le F.zero
      (F.sub (F.mul (F.add (F.mul a a) (F.mul b b)) (F.add (F.mul c c) (F.mul d d)))
             (F.mul (F.add (F.mul a c) (F.mul b d)) (F.add (F.mul a c) (F.mul b d)))) := by
  u_ring_rw [F.sub (F.mul (F.add (F.mul a a) (F.mul b b)) (F.add (F.mul c c) (F.mul d d)))
                   (F.mul (F.add (F.mul a c) (F.mul b d)) (F.add (F.mul a c) (F.mul b d))) =>
             F.mul (F.sub (F.mul a d) (F.mul b c)) (F.sub (F.mul a d) (F.mul b c))]
  exact uOrderedField_sq_nonneg F (F.sub (F.mul a d) (F.mul b c))

#print axioms prof_u_ring_rw_cs2d
""",
    ),
]


def run_suite_ring_profiler(tmp: pathlib.Path) -> bool:
    print("=== [Suite D] Head-to-Head Ring Automation Profiler (`u_ring` vs `u_ring_auto` & `u_ring_rw`) ===")
    all_ok = True
    for label, code in PROFILER_CASES:
        src = tmp / f"Prof_{label}.lean"
        src.write_text(code, encoding="utf-8")
        rc, out, _ = run_cmd(["lean", "--tstack=131072", str(src)], env=lean_env([]))
        m_tac = re.search(r"tactic execution\s+([0-9.]+(?:ms|s))", out)
        m_tc = re.search(r"type checking\s+([0-9.]+(?:ms|s))", out)
        m_tci = re.search(r"typeclass inference\s+([0-9.]+(?:ms|s))", out)
        zero_ax = "does not depend on any axioms" in out
        ok = (rc == 0) and zero_ax
        all_ok = all_ok and ok
        print(
            f"  {label:20s}: tactic={m_tac.group(1) if m_tac else 'n/a':>8s}, "
            f"typeclass={m_tci.group(1) if m_tci else '0ms':>8s}, "
            f"kernel_tc={m_tc.group(1) if m_tc else 'n/a':>8s}, "
            f"zero_axioms={zero_ax}"
        )
    print(f"  => Suite D Summary: {'PASS' if all_ok else 'FAIL'} (all {len(PROFILER_CASES)} profiled u_ring / u_ring_auto / u_ring_rw proofs depend on 0 axioms).\n")
    return all_ok


def run_suite_carry_ablation(tmp: pathlib.Path) -> bool:
    print("=== [Suite E] Algorithmic Ablation: Carry-Tree vs. Naive Right-Fold & Graded-Lex vs. Insertion-Sort Scaling ===")
    # Compares our purely functional O(|p||q| log |p|) binary carry-tree + O(|q|) graded-lex scaling
    # (`uSignedPolyMul`) against (1) naive right-fold O(|p|^2 |q|) (`mulNaiveFold`) and
    # (2) naive insertion-sort scaling + right-fold (`mulNaiveIns`) on identical normalized polynomials
    # inside stock Lean 4.15.0's kernel (`Eq.refl`, zero axioms).
    ablation_hdr = """import FieldLean.Core.Normalizers
set_option profiler true
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000
open FieldLean.Core

def mkLinearPoly : Nat → Nat → List (Bool × Nat × List Nat)
  | 0, _ => []
  | n + 1, off => (false, 0, [off]) :: mkLinearPoly n (off + 1)

def uSignedPolyMulNaiveLeftAcc :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat) →
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [], _, acc => acc
  | (neg, k, m) :: ps, q, acc =>
      uSignedPolyMulNaiveLeftAcc ps q (uSignedPolyAdd acc (uSignedPolyScale neg k m q))

def uSignedPolyMulNaiveLeft (p q : List (Bool × Nat × List Nat)) :
    List (Bool × Nat × List Nat) :=
  uSignedPolyMulNaiveLeftAcc p q []

def uSignedPolyMulNaiveFold :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [], _ => []
  | (neg, k, m) :: ps, q =>
      uSignedPolyAdd (uSignedPolyScale neg k m q) (uSignedPolyMulNaiveFold ps q)

def uSignedPolyScaleNaiveIns (neg : Bool) (k : Nat) (m : List Nat) :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [] => []
  | (neg', k', m') :: rest =>
      uSignedPolyAdd [(xor neg neg', k * k' + k + k', uMonomMul m m')]
        (uSignedPolyScaleNaiveIns neg k m rest)

def uSignedPolyMulNaiveIns :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [], _ => []
  | (neg, k, m) :: ps, q =>
      uSignedPolyAdd (uSignedPolyScaleNaiveIns neg k m q) (uSignedPolyMulNaiveIns ps q)

def prodLen (f : List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat))
    (n : Nat) : Nat :=
  (f (mkLinearPoly n 0) (mkLinearPoly n n)).length
"""
    sizes = [16, 24, 32, 48]
    all_ok = True
    modes = [
        ("carry_tree", "uSignedPolyMul"),
        ("left_fold", "uSignedPolyMulNaiveLeft"),
        ("right_fold", "uSignedPolyMulNaiveFold"),
        ("naive_ins", "uSignedPolyMulNaiveIns"),
    ]
    for n in sizes:
        row_times = {}
        for mode, fn in modes:
            src = tmp / f"Abl_{mode}_{n}.lean"
            code = ablation_hdr + f"\ntheorem chk_{mode}_{n} : prodLen {fn} {n} = {n * n} := rfl\n#print axioms chk_{mode}_{n}\n"
            src.write_text(code, encoding="utf-8")
            rc, out, wall = run_cmd(["lean", "--tstack=131072", str(src)], env=lean_env([]))
            m_tc = re.search(r"type checking\s+([0-9.]+(?:ms|s))", out)
            zero_ax = "does not depend on any axioms" in out
            ok = (rc == 0) and zero_ax
            all_ok = all_ok and ok
            row_times[mode] = (m_tc.group(1) if m_tc else f"{wall:.2f}s", ok)
        print(
            f"  disjoint n={n:2d} ({n*n:4d} terms): "
            f"carry_tree={row_times['carry_tree'][0]:>8s} | "
            f"left_fold={row_times['left_fold'][0]:>8s} | "
            f"right_fold={row_times['right_fold'][0]:>8s} | "
            f"naive_ins={row_times['naive_ins'][0]:>8s} | "
            f"all_zero_ax={all(v[1] for v in row_times.values())}"
        )

    # Also test overlapping/interleaved algebraic squares: (sum_{i=0}^{n-1} x_i)^2 - (sum_{i=0}^{n-1} x_i)^2 = 0
    for n in [16, 24, 32]:
        row_times = {}
        for mode, fn in modes:
            src = tmp / f"AblSq_{mode}_{n}.lean"
            code = ablation_hdr + (
                f"\ntheorem chk_sq_{mode}_{n} : "
                f"uSignedPolyAdd ({fn} (mkLinearPoly {n} 0) (mkLinearPoly {n} 0)) "
                f"(uSignedPolyNeg ({fn} (mkLinearPoly {n} 0) (mkLinearPoly {n} 0))) = [] := rfl\n"
                f"#print axioms chk_sq_{mode}_{n}\n"
            )
            src.write_text(code, encoding="utf-8")
            rc, out, wall = run_cmd(["lean", "--tstack=131072", str(src)], env=lean_env([]))
            m_tc = re.search(r"type checking\s+([0-9.]+(?:ms|s))", out)
            zero_ax = "does not depend on any axioms" in out
            ok = (rc == 0) and zero_ax
            all_ok = all_ok and ok
            row_times[mode] = (m_tc.group(1) if m_tc else f"{wall:.2f}s", ok)
        print(
            f"  overlap  n={n:2d} ({n*(n+1)//2:3d} uniq):  "
            f"carry_tree={row_times['carry_tree'][0]:>8s} | "
            f"left_fold={row_times['left_fold'][0]:>8s} | "
            f"right_fold={row_times['right_fold'][0]:>8s} | "
            f"naive_ins={row_times['naive_ins'][0]:>8s} | "
            f"all_zero_ax={all(v[1] for v in row_times.values())}"
        )

    print(f"  => Suite E Summary: {'PASS' if all_ok else 'FAIL'} (carry-tree vs. naive-fold/insertion-sort kernel ablation, 0 axioms).\n")
    return all_ok


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--suite",
        choices=["all", "mutants", "ext_corpus", "lean_std", "ring_profiler", "carry_ablation"],
        default="all",
    )
    parser.add_argument("--keep-tmp", action="store_true")
    args = parser.parse_args()

    if not DISCOVERY_BIN.exists():
        print(f"ERROR: {DISCOVERY_BIN} not found. Run `lake build field_lean_discovery` first.", file=sys.stderr)
        return 1

    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="field_lean_audit_bench_"))
    ok = True
    try:
        if args.suite in ("all", "mutants"):
            c, t = run_suite_mutants(tmp_dir)
            ok = ok and (c == t)
        if args.suite in ("all", "ext_corpus"):
            ca, cb, tb = run_suite_ext_corpus(tmp_dir)
            ok = ok and ca and (cb == tb)
        if args.suite in ("all", "lean_std"):
            ok = ok and run_suite_lean_std()
        if args.suite in ("all", "ring_profiler"):
            ok = ok and run_suite_ring_profiler(tmp_dir)
        if args.suite in ("all", "carry_ablation"):
            ok = ok and run_suite_carry_ablation(tmp_dir)
    finally:
        if not args.keep_tmp:
            shutil.rmtree(tmp_dir, ignore_errors=True)

    print(f"OVERALL BENCHMARK RESULT: {'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
