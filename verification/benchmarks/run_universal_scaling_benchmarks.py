#!/usr/bin/env python3
"""Reproducible Universal Scaling, Real-Board BSP DRC, & Check-Only SA Benchmarks for Paper #3.

All heartbeat counts are reported in standard Lean 4.15.0 `maxHeartbeats` units
(`(hb1 - hb0) / 1000`, directly comparable to Lean's default `200,000` `maxHeartbeats` limit
and identical to `run_turnkey_pcba_benchmarks.py` Table III!):
  1. Grid O(M) zero-sort `KdDrcWitness` vs. O(M log M) Sweep-Line vs. O(M^2) Pairwise (M = 16..512).
  2. Real irregular routed PCB Integer Cut-Splitting `BspDrcTree` vs. Sweep-Line vs. Pairwise
     (`ldo_3v3`, `buck_5v`, 41-comp `complex_dual_rail_daq`), confirming naive unsplit `KdDrcWitness`
     returns `none` on routed traces while `BspDrcTree` achieves 2.23x-2.91x speedup over Sweep-Line
     and 3.99x-13.26x over Pairwise!
  3. Constant-time O(1) BGA Lattice Quotient (`bga_lattice_quotient_o1_drc`) from 4x4 (16 balls)
     through 128x128 (16,384 balls / 134,209,536 pairs).
  4. Full 8-layer BGA-1024 master certificate `bga1024_8layer_1025comp_universal_certified`.
  5. Oracle-independent zero-axiom check-only certification of externally SA-optimized compact
     `buck_5v` (`saCompactBuck5vBoard`: 35.5x28.5 mm = 10.12 cm^2, 78.85 mm WL, 2.67 mOhm GND)
     and 41-component `dual_daq` (`saCompactDualDaqBoard`: 48.5x55.0 mm = 26.68 cm^2,
     334.52 mm WL, 1 B_Cu jumper, 4.04 mOhm GND).
  6. Native `field_lean_pcba_fab` CLI + independent `pygerber 2.4.3` validation for 8L & 16L CAM.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import statistics
import subprocess
import tempfile
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
CLI_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "field_lean_pcba_fab"

LEAN_BENCH_SRC = r"""
import Lean
import FieldLean.Hardware.TurnkeyPcbaUniversalBoardEngine
import FieldLean.Hardware.TurnkeyPcbaSweepLineDrc
import FieldLean.Hardware.TurnkeyPcbaBaseSystemSignoff
import FieldLean.Hardware.TurnkeyPcbaDaqSystemSignoff

open Lean
open AxiomaticCircuits.TurnkeyPcba

def makeGridItems (rows cols : Nat) : List (Nat × Box2DUm) :=
  bgaGridPads rows cols 800 400

partial def buildBalancedKd (items : List (Nat × Box2DUm)) : KdDrcWitness :=
  match items with
  | [] => .empty
  | [x] => .single x
  | _ => (buildKdDrcWitness items).getD .empty

partial def buildBspTree (fuel : Nat) (xs : List (Nat × Box2DUm)) : Option BspDrcTree :=
  match xs with
  | [] => some .empty
  | [_] => some .single
  | p0 :: _ =>
    if xs.all (fun p => p.1 == p0.1) then some (.sameNet p0.1)
    else if fuel == 0 then none
    else
      let xCands := (xs.map (fun p => p.2.x2)).toArray.qsort (· < ·)
      let yCands := (xs.map (fun p => p.2.y2)).toArray.qsort (· < ·)
      let sample (arr : Array Int) : List Int :=
        if arr.size ≤ 20 then arr.toList
        else
          let step := arr.size / 16
          (List.range 16).map (fun i => arr[(i * step + step / 2).min (arr.size - 1)]!)
      let evalX (c : Int) : Option (Nat × Int × List (Nat × Box2DUm) × List (Nat × Box2DUm)) :=
        let (ls, rs) := partitionAndSplitX c xs
        if ls.isEmpty || rs.isEmpty || ls.length ≥ xs.length || rs.length ≥ xs.length then none
        else
          let splits := ls.length + rs.length - xs.length
          some ((max ls.length rs.length) * 4 + splits * 3, c, ls, rs)
      let evalY (c : Int) : Option (Nat × Int × List (Nat × Box2DUm) × List (Nat × Box2DUm)) :=
        let (ls, rs) := partitionAndSplitY c xs
        if ls.isEmpty || rs.isEmpty || ls.length ≥ xs.length || rs.length ≥ xs.length then none
        else
          let splits := ls.length + rs.length - xs.length
          some ((max ls.length rs.length) * 4 + splits * 3, c, ls, rs)
      let pick (bx by_ : Option (Nat × Int × List (Nat × Box2DUm) × List (Nat × Box2DUm))) :=
        match bx, by_ with
        | some x, some y => if x.1 ≤ y.1 then some (true, x) else some (false, y)
        | some x, none => some (true, x)
        | none, some y => some (false, y)
        | none, none => none
      let bestOf (f : Int → Option (Nat × Int × List (Nat × Box2DUm) × List (Nat × Box2DUm))) (cs : List Int) :=
        cs.foldl (fun best c =>
          match f c, best with
          | some cur, none => some cur
          | some cur, some b => if cur.1 < b.1 then some cur else some b
          | none, b => b) none
      let chosen := match pick (bestOf evalX (sample xCands)) (bestOf evalY (sample yCands)) with
        | some r => some r
        | none => pick (bestOf evalX xCands.toList) (bestOf evalY yCands.toList)
      match chosen with
      | none => none
      | some (isX, (_, c, ls, rs)) =>
        match buildBspTree (fuel - 1) ls, buildBspTree (fuel - 1) rs with
        | some tl, some tr => some (if isX then .cutX c tl tr else .cutY c tl tr)
        | _, _ => none

def extractTopItems (b : RoutedPcbaBoard) : List (Nat × Box2DUm) :=
  ((b.worldPads.filter (fun p => (p.layerKind == .topSmd) || (p.layerKind == .thtPlated))).map
    fun p => (p.netId, worldPadBox p 75)) ++
  ((b.traces.filter (fun t => t.layer == .topCu)).map fun t => (t.netId, traceSegBox t 75)) ++
  (b.vias.map fun v => (v.netId, viaPadBox v 75))

def extractBotItems (b : RoutedPcbaBoard) : List (Nat × Box2DUm) :=
  ((b.worldPads.filter (fun p => (p.layerKind == .botSmd) || (p.layerKind == .thtPlated))).map
    fun p => (p.netId, worldPadBox p 75)) ++
  ((b.traces.filter (fun t => t.layer == .botCu)).map fun t => (t.netId, traceSegBox t 75)) ++
  (b.vias.map fun v => (v.netId, viaPadBox v 75))

-- Normalized Lean maxHeartbeats units: (hb1 - hb0) / 1000!
def benchKernelEqTrue (name : Name) (lhs : Expr) : CoreM (Nat × Float) := do
  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl { name := name, levelParams := [], type := ty, value := pf }
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  Lean.addDecl decl
  let t1 ← IO.monoNanosNow
  let hb1 ← IO.getNumHeartbeats
  return ((hb1 - hb0) / 1000, (t1 - t0).toFloat / 1e6)

def natExpr (n : Nat) : Expr := mkRawNatLit n
def intExpr (z : Int) : Expr :=
  match z with
  | Int.ofNat n => mkApp (mkConst ``Int.ofNat) (natExpr n)
  | Int.negSucc n => mkApp (mkConst ``Int.negSucc) (natExpr n)
def boxExpr (b : Box2DUm) : Expr :=
  mkApp4 (mkConst ``Box2DUm.mk) (intExpr b.x1) (intExpr b.y1) (intExpr b.x2) (intExpr b.y2)
def pairExpr (p : Nat × Box2DUm) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Box2DUm) (natExpr p.1) (boxExpr p.2)
def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)
def kdExpr : KdDrcWitness → Expr
  | .empty => mkConst ``KdDrcWitness.empty
  | .single p => mkApp (mkConst ``KdDrcWitness.single) (pairExpr p)
  | .sameNet nid bs =>
    mkApp2 (mkConst ``KdDrcWitness.sameNet) (natExpr nid) (listExpr (mkConst ``Box2DUm) (bs.map boxExpr))
  | .splitX cx l r => mkApp3 (mkConst ``KdDrcWitness.splitX) (intExpr cx) (kdExpr l) (kdExpr r)
  | .splitY cy l r => mkApp3 (mkConst ``KdDrcWitness.splitY) (intExpr cy) (kdExpr l) (kdExpr r)
def bspExpr : BspDrcTree → Expr
  | .empty => mkConst ``BspDrcTree.empty
  | .single => mkConst ``BspDrcTree.single
  | .sameNet nid => mkApp (mkConst ``BspDrcTree.sameNet) (natExpr nid)
  | .cutX c l r => mkApp3 (mkConst ``BspDrcTree.cutX) (intExpr c) (bspExpr l) (bspExpr r)
  | .cutY c l r => mkApp3 (mkConst ``BspDrcTree.cutY) (intExpr c) (bspExpr l) (bspExpr r)

def runAll : CoreM Unit := do
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Box2DUm)
  -- 1. Grid KdDrcWitness vs Sweep-Line vs Pairwise
  for (r, c) in ([(4, 4), (4, 8), (8, 8), (8, 16), (16, 16), (16, 32)] : List (Nat × Nat)) do
    let M := r * c
    let items := makeGridItems r c
    let itemsE := listExpr pairTy (items.map pairExpr)
    let w := buildBalancedKd items
    let wE := kdExpr w
    let (hbKd, msKd) ← benchKernelEqTrue (Name.mkSimple s!"kd_{M}") (mkApp (mkConst ``verifyKdDrcWitnessBool) wE)
    let (hbSw, msSw) ← benchKernelEqTrue (Name.mkSimple s!"sw_{M}") (mkApp (mkConst ``checkTaggedLayerDisjoint) itemsE)
    if M ≤ 128 then
      let (hbPw, msPw) ← benchKernelEqTrue (Name.mkSimple s!"pw_{M}") (mkApp (mkConst ``checkPairwiseDiffNetDisjoint) itemsE)
      IO.println s!"KD_ROW|{M}|{r}x{c}|{kdWitnessStepCount w}|{hbKd}|{msKd}|{hbSw}|{msSw}|{hbPw}|{msPw}"
    else
      IO.println s!"KD_ROW|{M}|{r}x{c}|{kdWitnessStepCount w}|{hbKd}|{msKd}|{hbSw}|{msSw}|NA|NA"
  -- 2. Real Irregular Routed PCBs: Integer Cut-Splitting BspDrcTree vs Sweep-Line vs Pairwise
  let realBoards : List (String × SystemGraphSpec) :=
    match allBaseCanonicalBoardSystems with
    | s0 :: s1 :: _ => [("ldo_3v3", s0), ("buck_5v", s1), ("dual_daq_41", sysDualRailMixedSignalDaq)]
    | _ => [("dual_daq_41", sysDualRailMixedSignalDaq)]
  for (lbl, sys) in realBoards do
    match compileComplexSystemWithCatalog verifiedJlcpcbCatalog sys with
    | none => pure ()
    | some bundle =>
      let b := bundle.routedBoard
      let top := extractTopItems b
      let bot := extractBotItems b
      let unsplitTop := (buildKdDrcWitness top).isSome
      let topE := listExpr pairTy (top.map pairExpr)
      let botE := listExpr pairTy (bot.map pairExpr)
      match buildBspTree 200 top, buildBspTree 200 bot with
      | some tt, some tb =>
        let (hbBT, msBT) ← benchKernelEqTrue (Name.mkSimple s!"bsp_t_{lbl}") (mkApp2 (mkConst ``checkBspDrcTreeBool) (bspExpr tt) topE)
        let (hbBB, msBB) ← benchKernelEqTrue (Name.mkSimple s!"bsp_b_{lbl}") (mkApp2 (mkConst ``checkBspDrcTreeBool) (bspExpr tb) botE)
        let (hbST, msST) ← benchKernelEqTrue (Name.mkSimple s!"sw_t_{lbl}") (mkApp (mkConst ``checkTaggedLayerDisjoint) topE)
        let (hbSB, msSB) ← benchKernelEqTrue (Name.mkSimple s!"sw_b_{lbl}") (mkApp (mkConst ``checkTaggedLayerDisjoint) botE)
        let (hbPT, msPT) ← benchKernelEqTrue (Name.mkSimple s!"pw_t_{lbl}") (mkApp (mkConst ``checkPairwiseDiffNetDisjoint) topE)
        let (hbPB, msPB) ← benchKernelEqTrue (Name.mkSimple s!"pw_b_{lbl}") (mkApp (mkConst ``checkPairwiseDiffNetDisjoint) botE)
        let totM := top.length + bot.length
        let totP := bspDrcTreeLeafPieces tt top + bspDrcTreeLeafPieces tb bot
        IO.println s!"BSP_REAL_ROW|{lbl}|{totM}|{unsplitTop}|{totP}|{hbBT + hbBB}|{msBT + msBB}|{hbST + hbSB}|{msST + msSB}|{hbPT + hbPB}|{msPT + msPB}"
      | _, _ => pure ()
  -- 3. O(1) BGA Lattice Quotient (normalized Lean maxHeartbeats!)
  for (r, c) in ([(4, 4), (8, 8), (16, 16), (32, 32), (64, 64), (128, 128)] : List (Nat × Nat)) do
    let balls := r * c
    let pairs := balls * (balls - 1) / 2
    let pf := mkAppN (mkConst ``bga_lattice_quotient_o1_drc) #[
      natExpr r, natExpr c, intExpr 800, intExpr 400, intExpr 150,
      mkApp (mkConst ``Int.NonNeg.mk) (natExpr 399),
      mkApp (mkConst ``Int.NonNeg.mk) (natExpr 150),
      mkApp (mkConst ``Int.NonNeg.mk) (natExpr 250)
    ]
    let ty ← Meta.MetaM.run' (Meta.inferType pf)
    let decl := Declaration.thmDecl { name := Name.mkSimple s!"bga_{r}x{c}", levelParams := [], type := ty, value := pf }
    let hb0 ← IO.getNumHeartbeats
    let t0 ← IO.monoNanosNow
    Lean.addDecl decl
    let t1 ← IO.monoNanosNow
    let hb1 ← IO.getNumHeartbeats
    IO.println s!"BGA_ROW|{r}x{c}|{balls}|{pairs}|{(hb1 - hb0) / 1000}|{(t1 - t0).toFloat / 1e6}"
  -- 4. Full 8L BGA-1024 Master Certificate (normalized Lean maxHeartbeats!)
  let env ← getEnv
  match env.find? ``bga1024_8layer_1025comp_universal_certified with
  | some (ConstantInfo.thmInfo info) =>
    let decl := Declaration.thmDecl {
      name := `replay_bga1024_master, levelParams := info.levelParams, type := info.type, value := info.value
    }
    let hb0 ← IO.getNumHeartbeats
    let t0 ← IO.monoNanosNow
    Lean.addDecl decl
    let t1 ← IO.monoNanosNow
    let hb1 ← IO.getNumHeartbeats
    IO.println s!"MASTER_ROW|{(hb1 - hb0) / 1000}|{(t1 - t0).toFloat / 1e6}"
  | _ => IO.println "MASTER_ROW|ERR|ERR"
  -- 5. Check-Only Certified Externally SA-Optimized Compact buck_5v & 41-comp dual_daq (4 gates, normalized Lean maxHeartbeats!)
  let bExpr := mkConst ``saCompactBuck5vBoard
  let (hbDrc, msDrc) ← benchKernelEqTrue `sa_drc (mkApp (mkConst ``checkBoardOnlyDrcBool) bExpr)
  let (hbCol, msCol) ← benchKernelEqTrue `sa_col (mkApp (mkConst ``checkBoardOnlyLvsColoringBool) bExpr)
  let (hbSpn, msSpn) ← benchKernelEqTrue `sa_spn (mkApp (mkConst ``checkBoardOnlyLvsSpanningBool) bExpr)
  let (hbTail, msTail) ← benchKernelEqTrue `sa_tail
    (mkApp4 (mkConst ``checkBoardOnlyTailGatesBool) (mkConst ``verifiedJlcpcbCatalog) (mkConst ``saCompactBuck5vSys) (mkRawNatLit 16) bExpr)
  let bSa := saCompactBuck5vBoard
  IO.println s!"SA_ROW|{bSa.boardWUm}|{bSa.boardHUm}|{boardTotalWirelengthUm bSa}|{bSa.vias.length}|{excisedGndMaxParallelContactResUohm bSa}|{hbDrc}|{msDrc}|{hbCol}|{msCol}|{hbSpn}|{msSpn}|{hbTail}|{msTail}"
  let dExpr := mkConst ``saCompactDualDaqBoard
  let (hbDDrc, msDDrc) ← benchKernelEqTrue `sa_daq_drc (mkApp (mkConst ``checkBoardOnlyDrcBool) dExpr)
  let (hbDCol, msDCol) ← benchKernelEqTrue `sa_daq_col (mkApp (mkConst ``checkBoardOnlyLvsColoringBool) dExpr)
  let (hbDSpn, msDSpn) ← benchKernelEqTrue `sa_daq_spn (mkApp (mkConst ``checkBoardOnlyLvsSpanningBool) dExpr)
  let (hbDTail, msDTail) ← benchKernelEqTrue `sa_daq_tail
    (mkApp4 (mkConst ``checkBoardOnlyTailGatesBool) (mkConst ``verifiedJlcpcbCatalog) (mkConst ``sysDualRailMixedSignalDaq) (mkRawNatLit 41) dExpr)
  let bDaq := saCompactDualDaqBoard
  IO.println s!"SA_DAQ_ROW|{bDaq.boardWUm}|{bDaq.boardHUm}|{boardTotalWirelengthUm bDaq}|{bDaq.vias.length}|{excisedGndMaxParallelContactResUohm bDaq}|{excisedGndMaxParallelPairwiseResUohm bDaq}|{hbDDrc}|{msDDrc}|{hbDCol}|{msDCol}|{hbDSpn}|{msDSpn}|{hbDTail}|{msDTail}"
  -- Also compare BspDrcTree vs Sweep-Line vs Pairwise on saCompactDualDaqBoard!
  let saTop := extractTopItems bDaq
  let saBot := extractBotItems bDaq
  let saUnsplitTop := (buildKdDrcWitness saTop).isSome
  let saTopE := listExpr pairTy (saTop.map pairExpr)
  let saBotE := listExpr pairTy (saBot.map pairExpr)
  match buildBspTree 200 saTop, buildBspTree 200 saBot with
  | some tt, some tb =>
    let (hbBT, msBT) ← benchKernelEqTrue `bsp_t_sa_daq (mkApp2 (mkConst ``checkBspDrcTreeBool) (bspExpr tt) saTopE)
    let (hbBB, msBB) ← benchKernelEqTrue `bsp_b_sa_daq (mkApp2 (mkConst ``checkBspDrcTreeBool) (bspExpr tb) saBotE)
    let (hbST, msST) ← benchKernelEqTrue `sw_t_sa_daq (mkApp (mkConst ``checkTaggedLayerDisjoint) saTopE)
    let (hbSB, msSB) ← benchKernelEqTrue `sw_b_sa_daq (mkApp (mkConst ``checkTaggedLayerDisjoint) saBotE)
    let (hbPT, msPT) ← benchKernelEqTrue `pw_t_sa_daq (mkApp (mkConst ``checkPairwiseDiffNetDisjoint) saTopE)
    let (hbPB, msPB) ← benchKernelEqTrue `pw_b_sa_daq (mkApp (mkConst ``checkPairwiseDiffNetDisjoint) saBotE)
    let totM := saTop.length + saBot.length
    let totP := bspDrcTreeLeafPieces tt saTop + bspDrcTreeLeafPieces tb saBot
    IO.println s!"BSP_REAL_ROW|sa_dual_daq_41|{totM}|{saUnsplitTop}|{totP}|{hbBT + hbBB}|{msBT + msBB}|{hbST + hbSB}|{msST + msSB}|{hbPT + hbPB}|{msPT + msPB}"
  | _, _ => pure ()

#eval (runAll : CoreM Unit)
"""


def find_pygerber_python() -> str | None:
    for cand in ["/tmp/pygerber_venv/bin/python", shutil.which("python3")]:
        if cand and pathlib.Path(cand).exists():
            r = subprocess.run([cand, "-c", "import pygerber"], capture_output=True)
            if r.returncode == 0:
                return cand
    return None


def verify_pygerber_dir(py_exe: str | None, out_dir: pathlib.Path) -> tuple[int, int]:
    gerbers = sorted(
        p for p in out_dir.iterdir()
        if p.suffix in (".gtl", ".gbl", ".gko") or re.fullmatch(r"\.g\d+", p.suffix)
    )
    if not py_exe:
        return 0, len(gerbers)
    code = (
        "import sys; from pygerber.gerberx3.api.v2 import GerberFile\n"
        "ok = 0\n"
        "for f in sys.argv[1:]:\n"
        "    GerberFile.from_file(f).parse().get_info(); ok += 1\n"
        "print(ok)\n"
    )
    res = subprocess.run([py_exe, "-c", code] + [str(p) for p in gerbers], capture_output=True, text=True, check=True)
    return int(res.stdout.strip()), len(gerbers)


def main() -> int:
    ap = argparse.ArgumentParser(description="Run Paper #3 Universal Scaling, Real-Board BSP DRC, & SA Check-Only Benchmarks.")
    ap.add_argument("--out-json", type=pathlib.Path, default=None, help="Optional JSON output path")
    ap.add_argument("--trials", type=int, default=5, help="CLI timing trials (default: 5)")
    args = ap.parse_args()

    results: dict[str, object] = {
        "heartbeat_unit": "Lean maxHeartbeats ((IO.getNumHeartbeats delta) / 1000; default limit = 200,000)",
        "kd_grid_drc_scaling": [],
        "bsp_real_routed_boards": [],
        "bga_o1_scaling": [],
        "master_theorem": {},
        "sa_compact_checkonly_buck5v": {},
        "sa_compact_checkonly_dual_daq": {},
        "cli_multilayer": [],
    }
    with tempfile.TemporaryDirectory(prefix="tkp_universal_bench_") as tmp:
        tmp_path = pathlib.Path(tmp)
        lean_file = tmp_path / "bench_universal.lean"
        lean_file.write_text(LEAN_BENCH_SRC, encoding="utf-8")
        proc = subprocess.run(
            ["bash", "-lc", f"ulimit -s unlimited && lake env lean {lean_file}"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        for line in proc.stdout.splitlines():
            parts = line.strip().split("|")
            if parts[0] == "KD_ROW":
                results["kd_grid_drc_scaling"].append({
                    "M": int(parts[1]), "grid": parts[2], "kd_steps": int(parts[3]),
                    "kd_hb": int(parts[4]), "kd_ms": round(float(parts[5]), 2),
                    "sweep_hb": int(parts[6]), "sweep_ms": round(float(parts[7]), 2),
                    "pairwise_hb": None if parts[8] == "NA" else int(parts[8]),
                    "pairwise_ms": None if parts[9] == "NA" else round(float(parts[9]), 2),
                })
            elif parts[0] == "BSP_REAL_ROW":
                results["bsp_real_routed_boards"].append({
                    "board": parts[1], "M": int(parts[2]), "unsplit_kd_ok": parts[3] == "true",
                    "bsp_pieces": int(parts[4]),
                    "bsp_hb": int(parts[5]), "bsp_ms": round(float(parts[6]), 2),
                    "sweep_hb": int(parts[7]), "sweep_ms": round(float(parts[8]), 2),
                    "pairwise_hb": int(parts[9]), "pairwise_ms": round(float(parts[10]), 2),
                })
            elif parts[0] == "BGA_ROW":
                results["bga_o1_scaling"].append({
                    "grid": parts[1], "balls": int(parts[2]), "pairs": int(parts[3]),
                    "hb": int(parts[4]), "ms": round(float(parts[5]), 2),
                })
            elif parts[0] == "MASTER_ROW":
                results["master_theorem"] = {"hb": int(parts[1]), "ms": round(float(parts[2]), 2)}
            elif parts[0] == "SA_ROW":
                drc_hb, col_hb, spn_hb, tail_hb = int(parts[6]), int(parts[8]), int(parts[10]), int(parts[12])
                drc_ms, col_ms, spn_ms, tail_ms = float(parts[7]), float(parts[9]), float(parts[11]), float(parts[13])
                results["sa_compact_checkonly_buck5v"] = {
                    "board_w_mm": int(parts[1]) / 1000.0, "board_h_mm": int(parts[2]) / 1000.0,
                    "area_cm2": round((int(parts[1]) * int(parts[2])) / 1e8, 2),
                    "wl_mm": round(int(parts[3]) / 1000.0, 2), "vias": int(parts[4]),
                    "gnd_par_contact_mohm": round(int(parts[5]) / 1000.0, 2),
                    "drc_hb": drc_hb, "drc_ms": round(drc_ms, 1),
                    "lvs_col_hb": col_hb, "lvs_col_ms": round(col_ms, 1),
                    "lvs_spn_hb": spn_hb, "lvs_spn_ms": round(spn_ms, 1),
                    "tail_hb": tail_hb, "tail_ms": round(tail_ms, 1),
                    "total_hb": drc_hb + col_hb + spn_hb + tail_hb,
                    "total_ms": round(drc_ms + col_ms + spn_ms + tail_ms, 1),
                }
            elif parts[0] == "SA_DAQ_ROW":
                drc_hb, col_hb, spn_hb, tail_hb = int(parts[7]), int(parts[9]), int(parts[11]), int(parts[13])
                drc_ms, col_ms, spn_ms, tail_ms = float(parts[8]), float(parts[10]), float(parts[12]), float(parts[14])
                results["sa_compact_checkonly_dual_daq"] = {
                    "board_w_mm": int(parts[1]) / 1000.0, "board_h_mm": int(parts[2]) / 1000.0,
                    "area_cm2": round((int(parts[1]) * int(parts[2])) / 1e8, 2),
                    "wl_mm": round(int(parts[3]) / 1000.0, 2), "vias": int(parts[4]),
                    "gnd_par_contact_mohm": round(int(parts[5]) / 1000.0, 3),
                    "gnd_par_pairwise_mohm": round(int(parts[6]) / 1000.0, 3),
                    "drc_hb": drc_hb, "drc_ms": round(drc_ms, 1),
                    "lvs_col_hb": col_hb, "lvs_col_ms": round(col_ms, 1),
                    "lvs_spn_hb": spn_hb, "lvs_spn_ms": round(spn_ms, 1),
                    "tail_hb": tail_hb, "tail_ms": round(tail_ms, 1),
                    "total_hb": drc_hb + col_hb + spn_hb + tail_hb,
                    "total_ms": round(drc_ms + col_ms + spn_ms + tail_ms, 1),
                }

        py_pg = find_pygerber_python()
        d8 = tmp_path / "bga_8l"
        t8 = []
        for _ in range(args.trials):
            t0 = time.perf_counter()
            subprocess.run([str(CLI_BIN), "--universal-bga-8layer", "--out-dir", str(d8)], capture_output=True, check=True)
            t8.append((time.perf_counter() - t0) * 1000.0)
        pg8_ok, pg8_tot = verify_pygerber_dir(py_pg, d8)
        results["cli_multilayer"].append({
            "name": "universal_bga1024_8layer_64ch", "layers": 8, "comps": 1025, "pads": 3072,
            "files": len(list(d8.iterdir())), "median_ms": round(statistics.median(t8), 2),
            "pygerber_ok": pg8_ok, "pygerber_total": pg8_tot,
        })

        spec16 = {
            "mode": "universal", "name": "bga1024_16layer_128ch_2049comp",
            "boardTitle": "16-Layer 1024-Ball BGA + 128-Channel Universal Array (2049 Comps)",
            "numLayers": 16, "boardWidthUm": 692000, "boardHeightUm": 46000,
            "bgaRows": 32, "bgaCols": 32, "bgaPitchUm": 800, "bgaBallUm": 400, "bgaClearUm": 150,
            "bgaOriginX": 10000, "bgaOriginY": 10000,
            "channelCount": 128, "channelStrideUm": 5000, "channelProtoWidthUm": 4200,
            "channelOriginX": 45000, "channelOriginY": 10000, "channelCompsPerCopy": 16,
            "signalLayerMap": [0, 2, 4, 6, 9, 11, 13, 15], "planeLayers": [1, 3, 5, 7, 8, 10, 12, 14],
        }
        j16 = tmp_path / "spec16.json"
        j16.write_text(json.dumps(spec16, indent=2), encoding="utf-8")
        d16 = tmp_path / "bga_16l"
        t16 = []
        for _ in range(args.trials):
            t0 = time.perf_counter()
            subprocess.run([str(CLI_BIN), "--spec-json", str(j16), "--out-dir", str(d16)], capture_output=True, check=True)
            t16.append((time.perf_counter() - t0) * 1000.0)
        pg16_ok, pg16_tot = verify_pygerber_dir(py_pg, d16)
        results["cli_multilayer"].append({
            "name": "bga1024_16layer_128ch_2049comp", "layers": 16, "comps": 2049, "pads": 5120,
            "files": len(list(d16.iterdir())), "median_ms": round(statistics.median(t16), 2),
            "pygerber_ok": pg16_ok, "pygerber_total": pg16_tot,
        })

    out = json.dumps(results, indent=2)
    if args.out_json:
        args.out_json.write_text(out, encoding="utf-8")
    print(out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
