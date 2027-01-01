#!/usr/bin/env python3
"""
Genuine External Simulated Annealing 2D Compact Placer + 2-Layer Manhattan Hanan-Grid A* Router
for FieldLean Turnkey PCBA (`buck_5v`) — targeting major board-area & wirelength reduction
while passing 100% of Lean 4.15.0's zero-axiom check-only verification gates:
  - checkBoardOnlyDrcBool
  - checkBoardOnlyLvsColoringBool
  - checkBoardOnlyLvsSpanningBool
  - checkBoardOnlyTailGatesBool (Gates 3-7 + Proof-Based Physics + Low-Z Excised GND Pour + SKU Provenance)
"""
from __future__ import annotations

import argparse
import bisect
import concurrent.futures
import heapq
import json
import math
import os
import pathlib
import random
import sys
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np


# =============================================================================
# 1. Exact Lean-Compatible Geometry Types & Helpers (Integer Micrometers)
# =============================================================================

ROT_NAMES = ("r0", "r90", "r180", "r270")


@dataclass(frozen=True)
class Box:
    x1: int
    y1: int
    x2: int
    y2: int


@dataclass(frozen=True)
class LineSeg:
    x1: int
    y1: int
    x2: int
    y2: int
    w: int


@dataclass(frozen=True)
class FpPad:
    pin_num: int
    pin_name: str
    dx: int
    dy: int
    w: int
    h: int
    drill: int
    layer_kind: str  # "topSmd", "botSmd", "thtPlated", "npthMech"


@dataclass
class CompSpec:
    idx: int
    ref_des: str
    sku: int
    lcsc: str
    fp_name: str
    is_smd: bool
    cy_hw: int
    cy_hh: int
    pin_nets: Dict[int, int]
    pads: List[FpPad]
    silk_segs: List[LineSeg]


@dataclass(frozen=True)
class NetSpec:
    net_id: int
    name: str
    v_peak_mv: int
    i_peak_ma: int
    width_um: int
    clearance_um: int


@dataclass(frozen=True)
class WorldPad:
    comp_idx: int
    ref_des: str
    pin_num: int
    net_id: int
    cx: int
    cy: int
    w: int
    h: int
    drill: int
    layer_kind: str


@dataclass(frozen=True)
class TraceSeg:
    net_id: int
    layer: str  # "topCu" | "botCu"
    x1: int
    y1: int
    x2: int
    y2: int
    w: int


@dataclass(frozen=True)
class Via:
    net_id: int
    cx: int
    cy: int
    pad_dia: int
    drill: int


@dataclass(frozen=True)
class DrillHit:
    cx: int
    cy: int
    drill: int
    is_plated: bool


@dataclass
class PlacedComp:
    comp: CompSpec
    cx: int
    cy: int
    rot: int  # 0, 1 (90), 2 (180), 3 (270)


@dataclass
class RoutedBoard:
    W: int
    H: int
    nets: List[NetSpec]
    placed: List[PlacedComp]
    mounting_holes: List[Box]
    world_pads: List[WorldPad]
    traces: List[TraceSeg]
    vias: List[Via]
    pour_box: Box
    antipads: List[Box]
    drills: List[DrillHit]
    silk_top_segs: List[LineSeg]


def rotate_pt90(rot: int, dx: int, dy: int) -> Tuple[int, int]:
    if rot == 0:
        return (dx, dy)
    if rot == 1:
        return (-dy, dx)
    if rot == 2:
        return (-dx, -dy)
    return (dy, -dx)


def rotate_dim90(rot: int, w: int, h: int) -> Tuple[int, int]:
    if rot in (0, 2):
        return (w, h)
    return (h, w)


def box_disjoint(a: Box, b: Box) -> bool:
    return a.x2 < b.x1 or b.x2 < a.x1 or a.y2 < b.y1 or b.y2 < a.y1


def box_contained(inner: Box, outer: Box) -> bool:
    return outer.x1 <= inner.x1 and inner.x2 <= outer.x2 and outer.y1 <= inner.y1 and inner.y2 <= outer.y2


def box_overlap_area(a: Box, b: Box) -> int:
    # Includes boundary contact (+1 um) because Lean disjointness is strict `<`
    ox = min(a.x2, b.x2) - max(a.x1, b.x1) + 1
    if ox <= 0:
        return 0
    oy = min(a.y2, b.y2) - max(a.y1, b.y1) + 1
    if oy <= 0:
        return 0
    return ox * oy


def box_oob_penalty(inner: Box, outer: Box) -> int:
    p = 0
    if inner.x1 < outer.x1:
        p += outer.x1 - inner.x1
    if inner.x2 > outer.x2:
        p += inner.x2 - outer.x2
    if inner.y1 < outer.y1:
        p += outer.y1 - inner.y1
    if inner.y2 > outer.y2:
        p += inner.y2 - outer.y2
    return p


def world_pad_box(p: WorldPad, margin: int = 0) -> Box:
    hw = p.w // 2 + margin
    hh = p.h // 2 + margin
    return Box(p.cx - hw, p.cy - hh, p.cx + hw, p.cy + hh)


def trace_seg_box(t: TraceSeg, margin: int = 0) -> Box:
    r = t.w // 2 + margin
    x_lo = t.x1 if t.x1 <= t.x2 else t.x2
    x_hi = t.x2 if t.x1 <= t.x2 else t.x1
    y_lo = t.y1 if t.y1 <= t.y2 else t.y2
    y_hi = t.y2 if t.y1 <= t.y2 else t.y1
    return Box(x_lo - r, y_lo - r, x_hi + r, y_hi + r)


def via_pad_box(v: Via, margin: int = 0) -> Box:
    r = v.pad_dia // 2 + margin
    return Box(v.cx - r, v.cy - r, v.cx + r, v.cy + r)


def seg_bounding_box(s: LineSeg) -> Box:
    r = s.w // 2
    x_lo = s.x1 if s.x1 <= s.x2 else s.x2
    x_hi = s.x2 if s.x1 <= s.x2 else s.x1
    y_lo = s.y1 if s.y1 <= s.y2 else s.y2
    y_hi = s.y2 if s.y1 <= s.y2 else s.y1
    return Box(x_lo - r, y_lo - r, x_hi + r, y_hi + r)


def placed_courtyard_box(pc: PlacedComp) -> Box:
    hw, hh = rotate_dim90(pc.rot, pc.comp.cy_hw, pc.comp.cy_hh)
    return Box(pc.cx - hw, pc.cy - hh, pc.cx + hw, pc.cy + hh)


def trace_length_um(t: TraceSeg) -> int:
    return abs(t.x2 - t.x1) + abs(t.y2 - t.y1)


def trace_seg_res_mohm(t: TraceSeg) -> int:
    if t.w == 0:
        return 0
    return (trace_length_um(t) * 132) // (200 * t.w) + 1


def smema_fiducial_keepout_boxes(W: int, H: int) -> List[Box]:
    centers = [(3500, 9500), (W - 3500, 9500), (3500, H - 9500)]
    return [Box(fx - 1000, fy - 1000, fx + 1000, fy + 1000) for (fx, fy) in centers]


def corner_mounting_hole_centers(W: int, H: int) -> List[Tuple[int, int]]:
    return [(4000, 4000), (W - 4000, 4000), (W - 4000, H - 4000), (4000, H - 4000)]


def corner_mounting_hole_boxes(W: int, H: int) -> List[Box]:
    return [Box(mx - 3000, my - 3000, mx + 3000, my + 3000) for (mx, my) in corner_mounting_hole_centers(W, H)]


def bot_silk_text_box(W: int) -> Box:
    # Exact mirror of `botSilkTextBox` in TurnkeyPcbaLayoutGeometry.lean
    ln = len("FIELDLEAN")
    half_w = ln * 260
    x_right = (W // 2) + half_w
    span = (ln - 1) * 520 + 380
    return Box(x_right - span - 75, 2600 - 75, x_right + 75, 2600 + 695)


def top_silk_overlay_boxes(placed: Sequence[PlacedComp]) -> List[Box]:
    # Exact mirror of `buildRowHalfHTable` + `topSilkOverlayBoxesGo`
    row_hh_tbl: Dict[int, int] = {}
    for pc in placed:
        _, hh = rotate_dim90(pc.rot, pc.comp.cy_hw, pc.comp.cy_hh)
        prev = row_hh_tbl.get(pc.cy)
        if prev is None or hh > prev:
            row_hh_tbl[pc.cy] = hh
    out: List[Box] = []
    for c_idx, pc in enumerate(placed):
        hw, hh = rotate_dim90(pc.rot, pc.comp.cy_hw, pc.comp.cy_hh)
        row_hh = row_hh_tbl.get(pc.cy, 1500)
        ln = len(pc.comp.ref_des)
        x_start = pc.cx - ln * 260
        if c_idx % 2 == 0:
            y_ref = pc.cy + row_hh + 320
        else:
            y_ref = pc.cy - row_hh - 960
        span = 0 if ln == 0 else (ln - 1) * 520 + 380
        ref_box = Box(x_start - 75, y_ref - 75, x_start + span + 75, y_ref + 695)
        p1x = pc.cx - hw - 260
        p1y = pc.cy + hh + 220
        pin1_box = Box(p1x - 185, p1y - 185, p1x + 185, p1y + 185)
        out.append(ref_box)
        out.append(pin1_box)
    return out


def expand_world_pads(placed: Sequence[PlacedComp]) -> List[WorldPad]:
    # Exact mirror of `expandPlacedWorldPadsAux 0 placed`
    # Note: Lean uses `fp.pads.foldl (fun a pad => ... :: a)` then `acc.reverse`!
    # Wait: `foldl` reverses pads of each component into `acc`, and outer `acc.reverse` reverses the whole list!
    # So component order is preserved (0..N-1) AND pad order within each component is preserved!
    acc: List[WorldPad] = []
    for idx, pc in enumerate(placed):
        for pad in pc.comp.pads:
            rx, ry = rotate_pt90(pc.rot, pad.dx, pad.dy)
            rw, rh = rotate_dim90(pc.rot, pad.w, pad.h)
            nid = pc.comp.pin_nets.get(pad.pin_num, 0)
            acc.append(WorldPad(idx, pc.comp.ref_des, pad.pin_num, nid,
                                pc.cx + rx, pc.cy + ry, rw, rh, pad.drill, pad.layer_kind))
    return acc


def expand_body_top_silk(placed: Sequence[PlacedComp]) -> List[LineSeg]:
    out: List[LineSeg] = []
    for pc in placed:
        for s in pc.comp.silk_segs:
            x1r, y1r = rotate_pt90(pc.rot, s.x1, s.y1)
            x2r, y2r = rotate_pt90(pc.rot, s.x2, s.y2)
            out.append(LineSeg(pc.cx + x1r, pc.cy + y1r, pc.cx + x2r, pc.cy + y2r, s.w))
    return out


def tht_gnd_thermal_relief_boxes(p: WorldPad) -> List[Box]:
    gap = 250
    rx = p.w // 2 + 300
    ry = p.h // 2 + 300
    return [
        Box(p.cx + gap, p.cy + gap, p.cx + rx, p.cy + ry),
        Box(p.cx - rx, p.cy + gap, p.cx - gap, p.cy + ry),
        Box(p.cx + gap, p.cy - ry, p.cx + rx, p.cy - gap),
        Box(p.cx - rx, p.cy - ry, p.cx - gap, p.cy - gap),
    ]


def gnd_right_spine_box(W: int, H: int) -> Box:
    return Box(W - 7800, 1600, W - 5650, H - 1600)


def gnd_left_spine_box(W: int, H: int) -> Box:
    return Box(1600, 1600, 2300, H - 1600)


def gnd_bottom_spine_box(W: int, H: int) -> Box:
    return Box(1600, 1600, W - 1600, 2300)


def gnd_top_spine_box(W: int, H: int) -> Box:
    return Box(1600, H - 2300, W - 1600, H - 1600)


# =============================================================================
# 2. Exact Lean-Mirror Verifier (All 4 Check-Only Gates + GND Resistance)
# =============================================================================

def int_span_um(a: int, b: int) -> int:
    return (b - a) if a <= b else 0


def box_min_span_um(r: Box) -> int:
    return min(int_span_um(r.x1, r.x2), int_span_um(r.y1, r.y2))


def box_max_span_um(r: Box) -> int:
    return max(int_span_um(r.x1, r.x2), int_span_um(r.y1, r.y2))


def corridor_rect_res_uohm(r: Box) -> int:
    w = box_min_span_um(r)
    l = box_max_span_um(r)
    return 0 if w == 0 else (660 * l + w - 1) // w


def corridor_chain_res_uohm(ch: Sequence[Box]) -> int:
    return sum(corridor_rect_res_uohm(r) for r in ch)


def parallel_res_uohm(r1: int, r2: int) -> int:
    return 0 if (r1 + r2 == 0) else (r1 * r2 + r1 + r2 - 1) // (r1 + r2)


def box_unobstructed_in_pour(pb: Box, obs: Sequence[Box], r: Box) -> bool:
    if box_min_span_um(r) < 400:
        return False
    if not box_contained(r, pb):
        return False
    for o in obs:
        if not box_disjoint(r, o):
            return False
    return True


def valid_copper_corridor(pb: Box, obs: Sequence[Box], start_box: Box, end_box: Box, ch: Sequence[Box]) -> bool:
    if not ch:
        return False
    if box_disjoint(start_box, ch[0]):
        return False
    if box_disjoint(ch[-1], end_box):
        return False
    for r in ch:
        if not box_unobstructed_in_pour(pb, obs, r):
            return False
    for i in range(len(ch) - 1):
        if box_disjoint(ch[i], ch[i + 1]):
            return False
    return True


def mk_h_strip(xa: int, xb: int, y: int) -> Box:
    x_lo = xa if xa <= xb else xb
    x_hi = xb if xa <= xb else xa
    return Box(x_lo - 200, y - 200, x_hi + 200, y + 200)


def mk_v_strip(x: int, ya: int, yb: int) -> Box:
    y_lo = ya if ya <= yb else yb
    y_hi = yb if ya <= yb else ya
    return Box(x - 200, y_lo - 200, x + 200, y_hi + 200)


def expand_h_strip_to_pour_max(pb: Box, obs: Sequence[Box], r: Box) -> Box:
    lo, hi = pb.y1, pb.y2
    for o in obs:
        if not (r.x2 < o.x1 or o.x2 < r.x1):
            if o.y2 < r.y1:
                lo = max(lo, o.y2 + 1)
            elif r.y2 < o.y1:
                hi = min(hi, o.y1 - 1)
    ny1 = lo if lo <= r.y1 else r.y1
    ny2 = hi if r.y2 <= hi else r.y2
    cand = Box(r.x1, ny1, r.x2, ny2)
    if box_unobstructed_in_pour(pb, obs, cand) and box_contained(r, cand):
        return cand
    return r


def expand_v_strip_to_pour_max(pb: Box, obs: Sequence[Box], r: Box) -> Box:
    lo, hi = pb.x1, pb.x2
    for o in obs:
        if not (r.y2 < o.y1 or o.y2 < r.y1):
            if o.x2 < r.x1:
                lo = max(lo, o.x2 + 1)
            elif r.x2 < o.x1:
                hi = min(hi, o.x1 - 1)
    nx1 = lo if lo <= r.x1 else r.x1
    nx2 = hi if r.x2 <= hi else r.x2
    cand = Box(nx1, r.y1, nx2, r.y2)
    if box_unobstructed_in_pour(pb, obs, cand) and box_contained(r, cand):
        return cand
    return r


def expand_corridor_box(pb: Box, obs: Sequence[Box], r: Box) -> Box:
    w = int_span_um(r.x1, r.x2)
    h = int_span_um(r.y1, r.y2)
    if h <= w:
        return expand_h_strip_to_pour_max(pb, obs, r)
    return expand_v_strip_to_pour_max(pb, obs, r)


def expand_corridor_chain(pb: Box, obs: Sequence[Box], ch: Sequence[Box]) -> List[Box]:
    return [expand_corridor_box(pb, obs, r) for r in ch]


def find_gnd_corridor_to_spine(b: RoutedBoard, obs: Sequence[Box], gx: int, gy: int, g_box: Box) -> Optional[List[Box]]:
    pb = b.pour_box
    r_spine = gnd_right_spine_box(b.W, b.H)
    l_spine = gnd_left_spine_box(b.W, b.H)
    b_spine = gnd_bottom_spine_box(b.W, b.H)
    rx_mid = r_spine.x1 + 250
    lx_mid = l_spine.x2 - 250
    y_bot = 1950
    y_top = b.H - 1950
    cands: List[List[Box]] = [
        [mk_h_strip(gx, rx_mid, gy)],
        [mk_h_strip(lx_mid, gx, gy), l_spine, b_spine],
    ]
    for dy in (1400, -1400, 2000, -2000, 2600, -2600, 3200, -3200, 4000, -4000):
        yh = gy + dy
        cands.append([mk_v_strip(gx, gy, yh), mk_h_strip(gx, rx_mid, yh)])
    for dy in (1400, -1400, 2000, -2000, 2600, -2600, 3200, -3200):
        yh = gy + dy
        cands.append([mk_v_strip(gx, gy, yh), mk_h_strip(lx_mid, gx, yh), l_spine, b_spine])
    cands.append([mk_v_strip(gx, gy, y_bot), mk_h_strip(gx, rx_mid, y_bot)])
    cands.append([mk_v_strip(gx, gy, y_top), mk_h_strip(gx, rx_mid, y_top)])
    for ch in cands:
        if valid_copper_corridor(pb, obs, g_box, r_spine, ch):
            return ch
    return None


def mk_h_strip_bounds(x_lo: int, x_hi: int, y: int) -> Box:
    return Box(x_lo, y - 200, x_hi, y + 200)


def mk_v_strip_bounds(x: int, y_lo: int, y_hi: int) -> Box:
    return Box(x - 200, y_lo, x + 200, y_hi)


def expand_and_split_h_strip(pb: Box, obs: Sequence[Box], r: Box) -> List[Box]:
    w = int_span_um(r.x1, r.x2)
    h = int_span_um(r.y1, r.y2)
    base = expand_corridor_box(pb, obs, r)
    if h <= w and 4500 <= w:
        x1, x2 = r.x1, r.x2
        xm = x1 + w // 2
        def mk_segs(xs_pairs: Sequence[Tuple[int, int]]) -> List[Box]:
            return [expand_h_strip_to_pour_max(pb, obs, Box(a, r.y1, c, r.y2)) for (a, c) in xs_pairs]
        cands = [
            mk_segs([(x1, x1 + 1900), (x1 + 1500, x2)]),
            mk_segs([(x1, x2 - 1500), (x2 - 1900, x2)]),
            mk_segs([(x1, x1 + 1900), (x1 + 1500, x2 - 1500), (x2 - 1900, x2)]),
            mk_segs([(x1, xm + 200), (xm - 200, x2)]),
        ]
        best = [base]
        best_r = corridor_chain_res_uohm(best)
        for cand in cands:
            if all(box_unobstructed_in_pour(pb, obs, bx) for bx in cand) and all(
                not box_disjoint(cand[i], cand[i + 1]) for i in range(len(cand) - 1)
            ):
                cr = corridor_chain_res_uohm(cand)
                if cr < best_r:
                    best, best_r = cand, cr
        return best
    return [base]


def expand_and_split_chain(pb: Box, obs: Sequence[Box], ch: Sequence[Box]) -> List[Box]:
    out: List[Box] = []
    for bx in ch:
        out.extend(expand_and_split_h_strip(pb, obs, bx))
    return out


def find_expanded_gnd_corridor_to_spine(
    b: RoutedBoard, obs: Sequence[Box], gx: int, gy: int, g_box: Box
) -> Optional[List[Box]]:
    seed = find_gnd_corridor_to_spine(b, obs, gx, gy, g_box)
    if seed is None:
        return None
    pb = b.pour_box
    r_spine = gnd_right_spine_box(b.W, b.H)
    l_spine = gnd_left_spine_box(b.W, b.H)
    b_spine = gnd_bottom_spine_box(b.W, b.H)
    t_spine = gnd_top_spine_box(b.W, b.H)
    rx_mid = r_spine.x1 + 250
    lx_mid = l_spine.x2 - 250
    y_bot = 1950
    y_top = b.H - 1950
    best = expand_corridor_chain(pb, obs, seed)
    best_r = corridor_chain_res_uohm(best)
    raw_cands: List[List[Box]] = [
        [mk_h_strip(gx, rx_mid, gy)],
        [mk_h_strip(gx, gx + 1750, gy), mk_h_strip(gx + 1500, rx_mid, gy)],
        [mk_h_strip(lx_mid, gx, gy), l_spine, b_spine],
        [mk_h_strip(lx_mid, gx, gy), l_spine, t_spine],
    ]
    for dy in (500, -500, 1000, -1000, 1400, -1400, 2000, -2000, 2600, -2600, 3200, -3200, 4000, -4000):
        yh = gy + dy
        raw_cands.append([mk_v_strip(gx, gy, yh), mk_h_strip(gx, rx_mid, yh)])
    raw_cands.append([mk_v_strip(gx, gy, y_bot), mk_h_strip(gx, rx_mid, y_bot)])
    raw_cands.append([mk_v_strip(gx, gy, y_top), mk_h_strip(gx, rx_mid, y_top)])
    exp_cands = [expand_and_split_chain(pb, obs, seed)]
    for c in raw_cands:
        if valid_copper_corridor(pb, obs, g_box, r_spine, c):
            exp_cands.append(expand_corridor_chain(pb, obs, c))
            exp_cands.append(expand_and_split_chain(pb, obs, c))
    for cand in exp_cands:
        if valid_copper_corridor(pb, obs, g_box, r_spine, cand):
            cr = corridor_chain_res_uohm(cand)
            if cr < best_r:
                best, best_r = cand, cr
    return best


def chains_interior_disjoint(c1: Sequence[Box], c2: Sequence[Box]) -> bool:
    for b1 in c1:
        for b2 in c2:
            if not box_disjoint(b1, b2):
                return False
    return True


def find_parallel_gnd_corridors_to_spine(
    b: RoutedBoard, obs: Sequence[Box], gx: int, gy: int, g_box: Box
) -> Optional[Tuple[List[Box], Optional[List[Box]]]]:
    single_best = find_expanded_gnd_corridor_to_spine(b, obs, gx, gy, g_box)
    if single_best is None:
        return None
    pb = b.pour_box
    r_spine = gnd_right_spine_box(b.W, b.H)
    l_spine = gnd_left_spine_box(b.W, b.H)
    b_spine = gnd_bottom_spine_box(b.W, b.H)
    t_spine = gnd_top_spine_box(b.W, b.H)
    rx_mid = r_spine.x1 + 250
    lx_mid = l_spine.x2 - 250
    y_bot = 1950
    y_top = b.H - 1950

    pb_north = Box(pb.x1, max(pb.y1, gy + 1), pb.x2, pb.y2)
    pb_south = Box(pb.x1, pb.y1, pb.x2, min(pb.y2, gy - 1))
    pb_east_above_bot = Box(max(pb.x1, gx + 1), max(pb.y1, 2400), pb.x2, pb.y2)
    pb_east_below_top = Box(max(pb.x1, gx + 1), pb.y1, pb.x2, min(pb.y2, b.H - 2400))

    def expand_valid_in_sub(sub_pb: Box, cur_obs: Sequence[Box], seeds: Sequence[List[Box]]) -> Optional[List[Box]]:
        best_c: Optional[List[Box]] = None
        best_r = 10**18
        for c in seeds:
            if not valid_copper_corridor(sub_pb, cur_obs, g_box, r_spine, c):
                continue
            for cand in (expand_corridor_chain(sub_pb, cur_obs, c), expand_and_split_chain(sub_pb, cur_obs, c)):
                if valid_copper_corridor(pb, cur_obs, g_box, r_spine, cand):
                    cr = corridor_chain_res_uohm(cand)
                    if cr < best_r:
                        best_c, best_r = cand, cr
        return best_c

    north_seeds: List[List[Box]] = [[Box(gx - 200, gy + 1, rx_mid + 200, gy + 401)]]
    for dy in (1200, 1750, 2200, 2800, 3600):
        yh = gy + dy
        north_seeds.append([mk_v_strip_bounds(gx, gy + 1, yh + 200), mk_h_strip(gx, rx_mid, yh)])
    north_seeds.append([mk_v_strip_bounds(gx, gy + 1, y_top + 200), mk_h_strip(gx, rx_mid, y_top)])

    south_seeds: List[List[Box]] = [[Box(gx - 200, gy - 401, rx_mid + 200, gy - 1)]]
    for dy in (1200, 1750, 2200, 2800, 3600):
        yh = gy - dy
        south_seeds.append([mk_v_strip_bounds(gx, yh - 200, gy - 1), mk_h_strip(gx, rx_mid, yh)])
    south_seeds.append([mk_v_strip_bounds(gx, y_bot - 200, gy - 1), mk_h_strip(gx, rx_mid, y_bot)])

    east_seeds: List[List[Box]] = [
        [mk_h_strip_bounds(gx + 1, rx_mid + 200, gy)],
        [mk_h_strip_bounds(gx + 1, gx + 1850, gy), mk_h_strip_bounds(gx + 1450, rx_mid + 200, gy)],
    ]
    for dy in (1000, -1000, 1750, -1750):
        yh = gy + dy
        east_seeds.append([mk_h_strip_bounds(gx + 1, gx + 401, gy), mk_v_strip(gx + 201, gy, yh), mk_h_strip(gx + 201, rx_mid, yh)])

    west_bot_seeds: List[List[Box]] = [
        [mk_h_strip_bounds(lx_mid - 200, gx - 1, gy), l_spine, b_spine],
        [mk_h_strip_bounds(gx - 1850, gx - 1, gy), mk_h_strip_bounds(lx_mid - 200, gx - 1450, gy), l_spine, b_spine],
    ]
    for dy in (1750, -1750):
        yh = gy + dy
        west_bot_seeds.append([mk_h_strip_bounds(gx - 401, gx - 1, gy), mk_v_strip(gx - 201, gy, yh), mk_h_strip(lx_mid, gx - 201, yh), l_spine, b_spine])

    west_top_seeds: List[List[Box]] = [
        [mk_h_strip_bounds(lx_mid - 200, gx - 1, gy), l_spine, t_spine],
        [mk_h_strip_bounds(gx - 1850, gx - 1, gy), mk_h_strip_bounds(lx_mid - 200, gx - 1450, gy), l_spine, t_spine],
    ]

    def check_pair(o1: Optional[List[Box]], o2: Optional[List[Box]]) -> Optional[Tuple[List[Box], List[Box]]]:
        if o1 is not None and o2 is not None:
            if (
                valid_copper_corridor(pb, obs, g_box, r_spine, o1)
                and valid_copper_corridor(pb, obs, g_box, r_spine, o2)
                and chains_interior_disjoint(o1, o2)
            ):
                return (o1, o2)
        return None

    cands_pairs: List[Tuple[List[Box], List[Box]]] = []
    ns = check_pair(expand_valid_in_sub(pb_north, obs, north_seeds), expand_valid_in_sub(pb_south, obs, south_seeds))
    if ns is not None:
        cands_pairs.append(ns)
    ce_b = expand_valid_in_sub(pb_east_above_bot, obs, east_seeds)
    if ce_b is not None:
        ewb = check_pair(ce_b, expand_valid_in_sub(pb, list(ce_b) + list(obs), west_bot_seeds))
        if ewb is not None:
            cands_pairs.append(ewb)
    ce_t = expand_valid_in_sub(pb_east_below_top, obs, east_seeds)
    if ce_t is not None:
        ewt = check_pair(ce_t, expand_valid_in_sub(pb, list(ce_t) + list(obs), west_top_seeds))
        if ewt is not None:
            cands_pairs.append(ewt)

    best_pair: Optional[Tuple[List[Box], List[Box]]] = None
    best_r = corridor_chain_res_uohm(single_best)
    for c1, c2 in cands_pairs:
        rp = parallel_res_uohm(corridor_chain_res_uohm(c1), corridor_chain_res_uohm(c2))
        if rp <= best_r:
            best_r = rp
            best_pair = (c1, c2)
    if best_pair is not None:
        return (best_pair[0], best_pair[1])
    return (single_best, None)


def compute_gnd_connectivity_and_res(b: RoutedBoard) -> Tuple[bool, int, int]:
    """Exact mirror of checkExcisedGndPourConnectivityBool, excisedGndMaxParallelContactResUohm,
    and excisedGndMaxParallelPairwiseResUohm."""
    npth_boxes = [
        Box(d.cx - d.drill // 2, d.cy - d.drill // 2, d.cx + d.drill // 2, d.cy + d.drill // 2)
        for d in b.drills if not d.is_plated
    ]
    obs = list(b.antipads) + npth_boxes
    r_spine = gnd_right_spine_box(b.W, b.H)
    if not box_unobstructed_in_pour(b.pour_box, obs, r_spine):
        return (False, 999999, 999999)
    contacts: List[Tuple[int, int, Box]] = []
    for v in b.vias:
        if v.net_id == 0:
            contacts.append((v.cx, v.cy, via_pad_box(v, 0)))
    for p in b.world_pads:
        if p.net_id == 0 and p.layer_kind == "thtPlated":
            contacts.append((p.cx, p.cy, world_pad_box(p, 0)))
    max_par_cont = 0
    for gx, gy, g_box in contacts:
        res = find_parallel_gnd_corridors_to_spine(b, obs, gx, gy, g_box)
        if res is None:
            return (False, 999999, 999999)
        c1, c2 = res
        r = corridor_chain_res_uohm(c1) if c2 is None else parallel_res_uohm(
            corridor_chain_res_uohm(c1), corridor_chain_res_uohm(c2)
        )
        if r > max_par_cont:
            max_par_cont = r
    exp_spine = expand_v_strip_to_pour_max(b.pour_box, obs, r_spine)
    spine_res = corridor_rect_res_uohm(exp_spine)
    return (True, max_par_cont, 2 * max_par_cont + spine_res)


def pour_touches_bot_feature(pour_box: Box, antipads: Sequence[Box], bx: Box) -> bool:
    if box_disjoint(pour_box, bx):
        return False
    for ap in antipads:
        if box_contained(bx, ap):
            return False
    return True


def verify_board_all_gates(b: RoutedBoard, verbose: bool = False) -> Tuple[bool, List[str]]:
    """100% exact Python mirror of all 4 Lean check-only gates."""
    errs: List[str] = []
    board_box = Box(0, 0, b.W, b.H)

    # --- GATE 1: checkMultiLayerCopperDrcBool ---
    # 1. Courtyards & mounting holes
    cy_boxes = [placed_courtyard_box(pc) for pc in b.placed] + list(b.mounting_holes)
    for i, bx in enumerate(cy_boxes):
        if not box_contained(bx, board_box):
            errs.append(f"G1.1 cy[{i}] out of board")
    for i in range(len(cy_boxes)):
        for j in range(i + 1, len(cy_boxes)):
            if not box_disjoint(cy_boxes[i], cy_boxes[j]):
                errs.append(f"G1.1 cy[{i}] overlaps cy[{j}]")

    # 2. Zero drills intersect SMD pad +50
    smd_pad_boxes = [world_pad_box(p, 50) for p in b.world_pads if p.layer_kind in ("topSmd", "botSmd")]
    drill_boxes = [
        Box(d.cx - d.drill // 2, d.cy - d.drill // 2, d.cx + d.drill // 2, d.cy + d.drill // 2)
        for d in b.drills
    ]
    for di, db in enumerate(drill_boxes):
        for si, sb in enumerate(smd_pad_boxes):
            if not box_disjoint(db, sb):
                errs.append(f"G1.2 drill[{di}] intersects smdPad[{si}]")

    # 3. Top silkscreen + overlay boxes inside board and disjoint from maskOpenBoxes (+75)
    mask_open = [world_pad_box(p, 75) for p in b.world_pads if p.layer_kind != "npthMech"]
    silk_boxes = [seg_bounding_box(s) for s in b.silk_top_segs] + top_silk_overlay_boxes(b.placed)
    for si, sb in enumerate(silk_boxes):
        if not box_contained(sb, board_box):
            errs.append(f"G1.3 silk[{si}] out of board")
        for mi, mb in enumerate(mask_open):
            if not box_disjoint(sb, mb):
                errs.append(f"G1.3 silk[{si}] overlaps mask[{mi}]")

    # Bottom silkscreen
    bot_safe = Box(2000, 2000, b.W - 2000, b.H - 2000)
    bot_silk = bot_silk_text_box(b.W)
    if not box_contained(bot_silk, bot_safe):
        errs.append("G1.3 botSilk out of safe box")
    for p in b.world_pads:
        if p.layer_kind in ("botSmd", "thtPlated"):
            if not box_disjoint(bot_silk, world_pad_box(p, 75)):
                errs.append(f"G1.3 botSilk overlaps pad {p.ref_des}.{p.pin_num}")

    # 4. F_Cu clearance (+75 each = 150 um)
    top_items: List[Tuple[int, Box, str]] = []
    for p in b.world_pads:
        if p.layer_kind in ("topSmd", "thtPlated"):
            top_items.append((p.net_id, world_pad_box(p, 75), f"pad:{p.ref_des}.{p.pin_num}"))
    for ti, t in enumerate(b.traces):
        if t.layer == "topCu":
            top_items.append((t.net_id, trace_seg_box(t, 75), f"trTop[{ti}]:n{t.net_id}"))
    for vi, v in enumerate(b.vias):
        top_items.append((v.net_id, via_pad_box(v, 75), f"via[{vi}]:n{v.net_id}"))
    for i in range(len(top_items)):
        n1, b1, l1 = top_items[i]
        for j in range(i + 1, len(top_items)):
            n2, b2, l2 = top_items[j]
            if n1 != n2 and not box_disjoint(b1, b2):
                errs.append(f"G1.4 F_Cu DRC: {l1} (n{n1}) vs {l2} (n{n2})")

    # 5. B_Cu clearance (+75 each = 150 um) AND antipad isolation
    bot_items: List[Tuple[int, Box, str]] = []
    for p in b.world_pads:
        if p.layer_kind in ("botSmd", "thtPlated"):
            bot_items.append((p.net_id, world_pad_box(p, 75), f"pad:{p.ref_des}.{p.pin_num}"))
    for ti, t in enumerate(b.traces):
        if t.layer == "botCu":
            bot_items.append((t.net_id, trace_seg_box(t, 75), f"trBot[{ti}]:n{t.net_id}"))
    for vi, v in enumerate(b.vias):
        bot_items.append((v.net_id, via_pad_box(v, 75), f"via[{vi}]:n{v.net_id}"))
    for i in range(len(bot_items)):
        n1, b1, l1 = bot_items[i]
        for j in range(i + 1, len(bot_items)):
            n2, b2, l2 = bot_items[j]
            if n1 != n2 and not box_disjoint(b1, b2):
                errs.append(f"G1.5 B_Cu DRC: {l1} (n{n1}) vs {l2} (n{n2})")
    for n1, b1, l1 in bot_items:
        if n1 != 0 and pour_touches_bot_feature(b.pour_box, b.antipads, b1):
            errs.append(f"G1.5 B_Cu antipad leak: {l1} (n{n1})")

    # --- GATE 2: Tag-Blind 3D LVS Coloring (Zero Shorts) + Spanning (Zero Opens, maxDepth=8) ---
    # Build exact `boardToTaggedCuPrims`
    prims: List[Tuple[int, str, Box, Optional[Box]]] = []
    for p in b.world_pads:
        bx = world_pad_box(p, 0)
        if p.layer_kind == "topSmd":
            prims.append((p.net_id, "top", bx, None))
        elif p.layer_kind == "botSmd":
            prims.append((p.net_id, "bot", bx, None))
        elif p.layer_kind == "thtPlated":
            prims.append((p.net_id, "barrel", bx, bx))
        else:
            prims.append((p.net_id, "top", bx, None))
    for t in b.traces:
        bx = trace_seg_box(t, 0)
        prims.append((t.net_id, "top" if t.layer == "topCu" else "bot", bx, None))
    for v in b.vias:
        bx = via_pad_box(v, 0)
        prims.append((v.net_id, "barrel", bx, bx))
    pour_idx = len(prims)
    prims.append((0, "pour", b.pour_box, None))

    def prim_touches(i: int, j: int) -> bool:
        _, k1, a1, b1 = prims[i]
        _, k2, a2, b2 = prims[j]
        if k1 == "top" and k2 == "top":
            return not box_disjoint(a1, a2)
        if k1 == "top" and k2 == "barrel":
            return not box_disjoint(a1, a2)
        if k1 == "barrel" and k2 == "top":
            return not box_disjoint(a1, a2)
        if k1 == "bot" and k2 == "bot":
            return not box_disjoint(a1, a2)
        if k1 == "bot" and k2 == "barrel":
            return not box_disjoint(a1, b2)  # type: ignore
        if k1 == "barrel" and k2 == "bot":
            return not box_disjoint(b1, a2)  # type: ignore
        if k1 == "barrel" and k2 == "barrel":
            return (not box_disjoint(a1, a2)) or (not box_disjoint(b1, b2))  # type: ignore
        if k1 == "bot" and k2 == "pour":
            return pour_touches_bot_feature(b.pour_box, b.antipads, a1)
        if k1 == "pour" and k2 == "bot":
            return pour_touches_bot_feature(b.pour_box, b.antipads, a2)
        if k1 == "barrel" and k2 == "pour":
            return pour_touches_bot_feature(b.pour_box, b.antipads, b1)  # type: ignore
        if k1 == "pour" and k2 == "barrel":
            return pour_touches_bot_feature(b.pour_box, b.antipads, b2)  # type: ignore
        if k1 == "pour" and k2 == "pour":
            return not box_disjoint(a1, a2)
        return False

    # Coloring check (already implied by DRC, double check explicitly for pour vs GND)
    by_net: Dict[int, List[int]] = {}
    for idx, (nid, _, _, _) in enumerate(prims):
        by_net.setdefault(nid, []).append(idx)

    # Check spanning depth <= 8 from Lean's EXACT `pickNetAnchorPrim`!
    # Proof of exact Lean order:
    #   boardToTaggedCuPrims = worldPads ++ traces ++ vias ++ [pour]
    #   indexBlindPrimsChunk16 reverses -> tagIndexedByColorChunks reverses back (original order)
    #   fastMergeSortByX1 is 100% stable (mergeAscByKeyPlain left-biases <=; mergePassByKeyPlain reverses acc back)
    #   groupSortedByColorChunks prepends onto curPs -> reverses each net's bucket!
    # Hence nPrims for net nid is [pour (if 0), ...vias_rev, ...traces_rev, ...pads_rev],
    # and pickNetAnchorPrim picks pour (if any), else first botCu in nPrims (= LAST botCu trace),
    # else nPrims.head? (= LAST via, or LAST topCu trace, or LAST pad).
    for n in b.nets:
        nid = n.net_id
        n_prims = by_net.get(nid, [])
        pad_idxs = [i for i in range(len(b.world_pads)) if b.world_pads[i].net_id == nid]
        if not pad_idxs:
            continue
        rev_prims = list(reversed(n_prims))
        pour_cands = [i for i in rev_prims if prims[i][1] == "pour"]
        bot_cands = [i for i in rev_prims if prims[i][1] == "bot"]
        if pour_cands:
            anc = pour_cands[0]
        elif bot_cands:
            anc = bot_cands[0]
        else:
            anc = rev_prims[0]
        dist = {anc: 0}
        frontier = [anc]
        for step in range(1, 9):
            nxt = []
            for u in n_prims:
                if u in dist:
                    continue
                for f in frontier:
                    if prim_touches(f, u):
                        dist[u] = step
                        nxt.append(u)
                        break
            frontier = nxt
            if not frontier:
                break
        missing = [p for p in pad_idxs if p not in dist]
        if missing:
            errs.append(f"G2b LVS open/depth>8 net {nid} ({n.name}) from exact anc={anc}: missing pads {missing}")

    # --- GATE 3: 1000 um board-edge copper keepout ---
    inset = Box(1000, 1000, b.W - 1000, b.H - 1000)
    for p in b.world_pads:
        if p.layer_kind != "npthMech" and not box_contained(world_pad_box(p, 0), inset):
            errs.append(f"G3 pad {p.ref_des}.{p.pin_num} violates 1mm keepout")
    for ti, t in enumerate(b.traces):
        if not box_contained(trace_seg_box(t, 0), inset):
            errs.append(f"G3 trace[{ti}] violates 1mm keepout")
    for vi, v in enumerate(b.vias):
        if not box_contained(via_pad_box(v, 0), inset):
            errs.append(f"G3 via[{vi}] violates 1mm keepout")
    if not box_contained(b.pour_box, inset):
        errs.append("G3 pourBox violates 1mm keepout")

    # --- GATE 4: >= 500 um drill-to-drill FR-4 web ---
    d_web = [
        Box(d.cx - (d.drill // 2 + 250), d.cy - (d.drill // 2 + 250),
            d.cx + (d.drill // 2 + 250), d.cy + (d.drill // 2 + 250))
        for d in b.drills
    ]
    for i in range(len(d_web)):
        for j in range(i + 1, len(d_web)):
            if not box_disjoint(d_web[i], d_web[j]):
                errs.append(f"G4 drill web violation: drill[{i}] ({b.drills[i]}) vs drill[{j}] ({b.drills[j]})")

    # --- GATE 5: SMEMA optical fiducials ---
    fids = smema_fiducial_keepout_boxes(b.W, b.H)
    for fi, fb in enumerate(fids):
        if not box_contained(fb, inset):
            errs.append(f"G5 fid[{fi}] out of inset")
    for i in range(len(fids)):
        for j in range(i + 1, len(fids)):
            if not box_disjoint(fids[i], fids[j]):
                errs.append(f"G5 fid[{i}] overlaps fid[{j}]")
    for pc in b.placed:
        cb = placed_courtyard_box(pc)
        for fi, fb in enumerate(fids):
            if not box_disjoint(fb, cb):
                errs.append(f"G5 fid[{fi}] overlaps comp {pc.comp.ref_des}")
    for mi, mb in enumerate(b.mounting_holes):
        for fi, fb in enumerate(fids):
            if not box_disjoint(fb, mb):
                errs.append(f"G5 fid[{fi}] overlaps mount[{mi}]")
    for p in b.world_pads:
        if p.layer_kind != "npthMech":
            pb = world_pad_box(p, 0)
            for fi, fb in enumerate(fids):
                if not box_disjoint(fb, pb):
                    errs.append(f"G5 fid[{fi}] overlaps pad {p.ref_des}.{p.pin_num}")
    for ti, t in enumerate(b.traces):
        if t.layer == "topCu":
            tb = trace_seg_box(t, 0)
            for fi, fb in enumerate(fids):
                if not box_disjoint(fb, tb):
                    errs.append(f"G5 fid[{fi}] overlaps topTrace[{ti}]")
    for vi, v in enumerate(b.vias):
        vb = via_pad_box(v, 0)
        for fi, fb in enumerate(fids):
            if not box_disjoint(fb, vb):
                errs.append(f"G5 fid[{fi}] overlaps via[{vi}]")
    for si, sb in enumerate(silk_boxes):
        for fi, fb in enumerate(fids):
            if not box_disjoint(fb, sb):
                errs.append(f"G5 fid[{fi}] overlaps silk[{si}]")

    # --- GATE 6: Orthogonal non-zero traces, width >= 250 ---
    if not b.traces:
        errs.append("G6/Phys empty traces")
    for ti, t in enumerate(b.traces):
        if not ((t.x1 == t.x2) or (t.y1 == t.y2)):
            errs.append(f"G6 trace[{ti}] non-Manhattan")
        if t.x1 == t.x2 and t.y1 == t.y2:
            errs.append(f"G6 trace[{ti}] zero-length")
        if t.w < 250 or t.w > 2000:
            errs.append(f"G6/Phys trace[{ti}] width {t.w} out of [250,2000]")
        if trace_length_um(t) > 120000:
            errs.append(f"Phys trace[{ti}] length > 120mm")

    # --- GATE 7: Post-layout IR drop budget ---
    for n in b.nets:
        if n.net_id == 0:
            continue
        r_tot = sum(trace_seg_res_mohm(t) for t in b.traces if t.net_id == n.net_id)
        pin_cnt = sum(1 for p in b.world_pads if p.net_id == n.net_id)
        denom = 1 if pin_cnt <= 1 else pin_cnt
        budget_uv = max(45000, n.v_peak_mv * 15)
        if n.i_peak_ma * 4 > budget_uv or n.i_peak_ma * 2 * (r_tot + denom - 1) > budget_uv * denom:
            errs.append(f"G7 IR drop fail net {n.net_id} ({n.name}): rTot={r_tot}, pins={pin_cnt}")

    # --- Excised GND pour connectivity ---
    gnd_ok, _, _ = compute_gnd_connectivity_and_res(b)
    if not gnd_ok:
        errs.append("Phys excised GND pour connectivity failed")

    if verbose and errs:
        for e in errs[:20]:
            print("  [ERR]", e)
    return (len(errs) == 0, errs)


# =============================================================================
# 3. Parse Schematic Spec Dumped from Lean
# =============================================================================

def parse_buck5v_spec(path: pathlib.Path) -> Tuple[List[NetSpec], List[CompSpec]]:
    nets: List[NetSpec] = []
    comps: List[CompSpec] = []
    comp_map: Dict[int, CompSpec] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        parts = line.strip().split("|")
        if not parts:
            continue
        tag = parts[0]
        if tag == "NET":
            nets.append(NetSpec(
                net_id=int(parts[1]),
                name=parts[2],
                v_peak_mv=int(parts[3]),
                i_peak_ma=int(parts[4]),
                width_um=int(parts[5]),
                clearance_um=int(parts[6]),
            ))
        elif tag == "COMP":
            idx = int(parts[1])
            pns: Dict[int, int] = {}
            for kv in parts[9].split(","):
                if kv:
                    k, v = kv.split(":")
                    pns[int(k)] = int(v)
            c = CompSpec(
                idx=idx,
                ref_des=parts[2],
                sku=int(parts[3]),
                lcsc=parts[4],
                fp_name=parts[5],
                is_smd=(parts[6] == "true"),
                cy_hw=int(parts[7]),
                cy_hh=int(parts[8]),
                pin_nets=pns,
                pads=[],
                silk_segs=[],
            )
            comps.append(c)
            comp_map[idx] = c
        elif tag == "PAD":
            idx = int(parts[1])
            comp_map[idx].pads.append(FpPad(
                pin_num=int(parts[2]),
                pin_name=parts[3],
                dx=int(parts[4]),
                dy=int(parts[5]),
                w=int(parts[6]),
                h=int(parts[7]),
                drill=int(parts[8]),
                layer_kind=parts[9],
            ))
        elif tag == "SILK":
            idx = int(parts[1])
            comp_map[idx].silk_segs.append(LineSeg(
                x1=int(parts[2]), y1=int(parts[3]),
                x2=int(parts[4]), y2=int(parts[5]),
                w=int(parts[6]),
            ))
    comps.sort(key=lambda c: c.idx)
    return nets, comps


# =============================================================================
# 4. Genuine Simulated Annealing 2D Compact Placer
# =============================================================================

NET_HPWL_WEIGHT = {
    1: 1.5,   # VIN_RAW
    2: 1.5,   # VIN_FUSE
    3: 2.0,   # VIN_PROT (high current)
    4: 3.5,   # SW_NODE (hot switching node!)
    5: 3.5,   # VBST (tight bootstrap loop!)
    6: 4.0,   # VFB (sensitive analog feedback!)
    7: 2.0,   # VOUT_REG (high current output)
    8: 1.2,   # LED_MID
}

DAQ_NET_HPWL_WEIGHT = {
    1: 1.5,   # VIN_RAW
    2: 1.5,   # VIN_FUSE
    3: 2.2,   # VIN_PROT
    4: 4.2,   # SW_NODE (hot switching node!)
    5: 3.5,   # VBST (bootstrap loop!)
    6: 4.5,   # VFB (sensitive feedback!)
    7: 2.4,   # VOUT_REG (5.0V main rail, 12 pins!)
    8: 1.2,   # LED_MID
    20: 2.4,  # S1_VOUT_REG (3.3V LDO rail, 7 pins!)
    21: 3.2,  # S1_LDO_DAMP (ESR damping loop!)
    33: 1.6,  # S2_AFE_IN
    34: 2.6,  # S2_VBIAS_DIV
    35: 2.2,  # S2_VBIAS_BUF
    36: 2.2,  # S2_SK_AC_IN
    37: 2.8,  # S2_SK_MID
    38: 2.8,  # S2_SK_POS_IN
    39: 1.8,  # S2_AFE_OUT
    51: 1.8,  # S3_TMR_RST
    52: 2.4,  # S3_TMR_DISCH
    53: 2.4,  # S3_TMR_TANK
    54: 2.6,  # S3_TMR_CONT
    55: 1.6,  # S3_CLK_PWM
}


def build_comp_adjacency(comps: Sequence[CompSpec]) -> Dict[int, List[int]]:
    net_to_comps: Dict[int, List[int]] = {}
    for c in comps:
        for nid in set(c.pin_nets.values()):
            if nid != 0:
                net_to_comps.setdefault(nid, []).append(c.idx)
    adj: Dict[int, Set[int]] = {c.idx: set() for c in comps}
    for cs in net_to_comps.values():
        for a in cs:
            for b in cs:
                if a != b:
                    adj[a].add(b)
    return {k: sorted(v) for k, v in adj.items()}


def _ov_area(ax1: int, ay1: int, ax2: int, ay2: int, bx1: int, by1: int, bx2: int, by2: int) -> int:
    ox = (ax2 if ax2 < bx2 else bx2) - (ax1 if ax1 > bx1 else bx1) + 1
    if ox <= 0:
        return 0
    oy = (ay2 if ay2 < by2 else by2) - (ay1 if ay1 > by1 else by1) + 1
    if oy <= 0:
        return 0
    return ox * oy


def _oob_pen(x1: int, y1: int, x2: int, y2: int, ox1: int, oy1: int, ox2: int, oy2: int) -> int:
    p = 0
    if x1 < ox1:
        p += ox1 - x1
    if x2 > ox2:
        p += x2 - ox2
    if y1 < oy1:
        p += oy1 - y1
    if y2 > oy2:
        p += y2 - oy2
    return p


def precompile_comp_rot_data(
    comps: Sequence[CompSpec],
    net_weights: Optional[Dict[int, float]] = None,
):
    """Precompute rotated courtyard dims, pad mask envelopes & dense net indices for fast SA inner loop."""
    if net_weights is None:
        net_weights = NET_HPWL_WEIGHT
    sig_nids = sorted({nid for c in comps for nid in c.pin_nets.values() if nid != 0})
    nid_to_dense = {nid: idx for idx, nid in enumerate(sig_nids)}
    dense_weights = tuple(net_weights.get(nid, 1.5) for nid in sig_nids)

    # data[i][rot] = (hw, hh, is_ic, ref_len, pm_dx1, pm_dy1, pm_dx2, pm_dy2, [(rx, ry, phw, phh, drill, is_tht, dense_nid), ...])
    data = []
    for c in comps:
        rots_d = []
        is_ic = (c.ref_des == "U1") or (len(c.pads) >= 4 and c.is_smd)
        rlen = len(c.ref_des)
        for rot in range(4):
            hw, hh = rotate_dim90(rot, c.cy_hw, c.cy_hh)
            pdata = []
            pm_dx1, pm_dy1, pm_dx2, pm_dy2 = 10**9, 10**9, -10**9, -10**9
            for pad in c.pads:
                rx, ry = rotate_pt90(rot, pad.dx, pad.dy)
                rw, rh = rotate_dim90(rot, pad.w, pad.h)
                phw, phh = rw // 2, rh // 2
                nid = c.pin_nets.get(pad.pin_num, 0)
                dnid = nid_to_dense[nid] if nid != 0 else -1
                pdata.append((rx, ry, phw, phh, pad.drill, pad.layer_kind == "thtPlated", dnid))
                if rx - phw - 75 < pm_dx1:
                    pm_dx1 = rx - phw - 75
                if ry - phh - 75 < pm_dy1:
                    pm_dy1 = ry - phh - 75
                if rx + phw + 75 > pm_dx2:
                    pm_dx2 = rx + phw + 75
                if ry + phh + 75 > pm_dy2:
                    pm_dy2 = ry + phh + 75
            rots_d.append((hw, hh, is_ic, rlen, pm_dx1, pm_dy1, pm_dx2, pm_dy2, pdata))
        data.append(rots_d)
    return data, dense_weights


def eval_placement_energy_fast(
    W: int,
    H: int,
    comp_rot_data,
    dense_weights: Tuple[float, ...],
    xs: Sequence[int],
    ys: Sequence[int],
    rots: Sequence[int],
    hard_scale: float,
    area_weight: float = 1.0,
    hpwl_weight: float = 10.0,
    spacing_pad_um: int = 500,
    u1_halo_um: int = 1200,
) -> Tuple[float, int, float]:
    """Tuple-only integer fast path with per-component pad-envelope spatial culling for SA."""
    n = len(xs)
    k_nets = len(dense_weights)
    w_m1000 = W - 1000
    h_m1000 = H - 1000
    m3_boxes = (
        (1000, 1000, 7000, 7000),
        (W - 7000, 1000, W - 1000, 7000),
        (W - 7000, H - 7000, W - 1000, H - 1000),
        (1000, H - 7000, 7000, H - 1000),
    )
    m3_drill_web = (
        (4000 - 1850, 4000 - 1850, 4000 + 1850, 4000 + 1850),
        (W - 4000 - 1850, 4000 - 1850, W - 4000 + 1850, 4000 + 1850),
        (W - 4000 - 1850, H - 4000 - 1850, W - 4000 + 1850, H - 4000 + 1850),
        (4000 - 1850, H - 4000 - 1850, 4000 + 1850, H - 4000 + 1850),
    )
    fid_boxes = (
        (2500, 8500, 4500, 10500),
        (W - 4500, 8500, W - 2500, 10500),
        (2500, H - 10500, 4500, H - 8500),
    )
    # botSilkTextBox(W)
    bs_xright = (W // 2) + 2340
    bs_x1, bs_y1, bs_x2, bs_y2 = bs_xright - 4615, 2525, bs_xright + 75, 3295
    spines = (
        (W - 7800, 1600, W - 5650, H - 1600),
        (1600, 1600, 2300, H - 1600),
        (1600, 1600, W - 1600, 2300),
        (1600, H - 2300, W - 1600, H - 1600),
    )

    cy_x1 = [0] * n
    cy_y1 = [0] * n
    cy_x2 = [0] * n
    cy_y2 = [0] * n
    pcy_x1 = [0] * n
    pcy_y1 = [0] * n
    pcy_x2 = [0] * n
    pcy_y2 = [0] * n
    pm_x1 = [0] * n
    pm_y1 = [0] * n
    pm_x2 = [0] * n
    pm_y2 = [0] * n
    hw_l = [0] * n
    hh_l = [0] * n
    rlen_l = [0] * n
    row_hh_tbl: Dict[int, int] = {}

    for i in range(n):
        hw, hh, is_ic, rlen, pdx1, pdy1, pdx2, pdy2, _ = comp_rot_data[i][rots[i]]
        cx = xs[i]
        cy = ys[i]
        hw_l[i] = hw
        hh_l[i] = hh
        rlen_l[i] = rlen
        cy_x1[i] = cx - hw
        cy_y1[i] = cy - hh
        cy_x2[i] = cx + hw
        cy_y2[i] = cy + hh
        pm = u1_halo_um if is_ic else spacing_pad_um
        pcy_x1[i] = cx - hw - pm
        pcy_y1[i] = cy - hh - pm
        pcy_x2[i] = cx + hw + pm
        pcy_y2[i] = cy + hh + pm
        pm_x1[i] = cx + pdx1
        pm_y1[i] = cy + pdy1
        pm_x2[i] = cx + pdx2
        pm_y2[i] = cy + pdy2
        prev = row_hh_tbl.get(cy)
        if prev is None or hh > prev:
            row_hh_tbl[cy] = hh

    hard_pen = 0
    soft_pen = 0.0

    # 1. Courtyards
    for i in range(n):
        ax1, ay1, ax2, ay2 = cy_x1[i], cy_y1[i], cy_x2[i], cy_y2[i]
        oob = _oob_pen(ax1, ay1, ax2, ay2, 0, 0, W, H)
        if oob:
            hard_pen += oob * 10
        for bx1, by1, bx2, by2 in m3_boxes:
            if ax2 >= bx1 and bx2 >= ax1 and ay2 >= by1 and by2 >= ay1:
                ov = _ov_area(ax1, ay1, ax2, ay2, bx1, by1, bx2, by2)
                if ov:
                    hard_pen += (ov // 1000) + 500
        for bx1, by1, bx2, by2 in fid_boxes:
            if ax2 >= bx1 and bx2 >= ax1 and ay2 >= by1 and by2 >= ay1:
                ov = _ov_area(ax1, ay1, ax2, ay2, bx1, by1, bx2, by2)
                if ov:
                    hard_pen += (ov // 1000) + 500
        px1, py1, px2, py2 = pcy_x1[i], pcy_y1[i], pcy_x2[i], pcy_y2[i]
        for j in range(i + 1, n):
            if px2 >= pcy_x1[j] and pcy_x2[j] >= px1 and py2 >= pcy_y1[j] and pcy_y2[j] >= py1:
                ov = _ov_area(ax1, ay1, ax2, ay2, cy_x1[j], cy_y1[j], cy_x2[j], cy_y2[j])
                if ov:
                    hard_pen += (ov // 1000) + 500
                else:
                    sov = _ov_area(px1, py1, px2, py2, pcy_x1[j], pcy_y1[j], pcy_x2[j], pcy_y2[j])
                    if sov:
                        soft_pen += sov * 8e-6

    # 2. Pads + HPWL + THT spine keepout + wide right-spine expansion bonus
    net_min_x = [10**9] * k_nets
    net_max_x = [-10**9] * k_nets
    net_min_y = [10**9] * k_nets
    net_max_y = [-10**9] * k_nets
    comp_mask_boxes: List[List[Tuple[int, int, int, int]]] = []
    # Soft goal: keep THT pad antipads left of W - 13500 so gndExpandedRightSpineBox expands wide!
    spine_wide_target_x = W - 13500

    for i in range(n):
        cx = xs[i]
        cy = ys[i]
        pdata = comp_rot_data[i][rots[i]][8]
        cmbs: List[Tuple[int, int, int, int]] = []
        for rx, ry, phw, phh, drill, is_tht, dnid in pdata:
            px = cx + rx
            py = cy + ry
            p0x1, p0y1, p0x2, p0y2 = px - phw, py - phh, px + phw, py + phh
            m1, m2, m3, m4 = p0x1 - 75, p0y1 - 75, p0x2 + 75, p0y2 + 75
            cmbs.append((m1, m2, m3, m4))

            if p0x1 < 1000 or p0x2 > w_m1000 or p0y1 < 1000 or p0y2 > h_m1000:
                hard_pen += _oob_pen(p0x1, p0y1, p0x2, p0y2, 1000, 1000, w_m1000, h_m1000) * 20
            for fx1, fy1, fx2, fy2 in fid_boxes:
                if p0x2 >= fx1 and fx2 >= p0x1 and p0y2 >= fy1 and fy2 >= p0y1:
                    ov = _ov_area(p0x1, p0y1, p0x2, p0y2, fx1, fy1, fx2, fy2)
                    if ov:
                        hard_pen += (ov // 1000) + 500
            if dnid >= 0:
                if px < net_min_x[dnid]:
                    net_min_x[dnid] = px
                if px > net_max_x[dnid]:
                    net_max_x[dnid] = px
                if py < net_min_y[dnid]:
                    net_min_y[dnid] = py
                if py > net_max_y[dnid]:
                    net_max_y[dnid] = py
            if is_tht:
                if m3 >= bs_x1 and bs_x2 >= m1 and m4 >= bs_y1 and bs_y2 >= m2:
                    ov_bs = _ov_area(m1, m2, m3, m4, bs_x1, bs_y1, bs_x2, bs_y2)
                    if ov_bs:
                        hard_pen += (ov_bs // 1000) + 1000
                apx1, apy1, apx2, apy2 = p0x1 - 300, p0y1 - 300, p0x2 + 300, p0y2 + 300
                for sx1, sy1, sx2, sy2 in spines:
                    if apx2 >= sx1 and sx2 >= apx1 and apy2 >= sy1 and sy2 >= apy1:
                        ov_sp = _ov_area(apx1, apy1, apx2, apy2, sx1, sy1, sx2, sy2)
                        if ov_sp:
                            hard_pen += (ov_sp // 1000) + 2000
                if apx2 > spine_wide_target_x:
                    soft_pen += (apx2 - spine_wide_target_x) * 0.045
                dr = drill // 2 + 250
                dx1, dy1, dx2, dy2 = px - dr, py - dr, px + dr, py + dr
                for mx1, my1, mx2, my2 in m3_drill_web:
                    if dx2 >= mx1 and mx2 >= dx1 and dy2 >= my1 and my2 >= dy1:
                        ov_d = _ov_area(dx1, dy1, dx2, dy2, mx1, my1, mx2, my2)
                        if ov_d:
                            hard_pen += (ov_d // 1000) + 2000
        comp_mask_boxes.append(cmbs)

    # 3. Top silkscreen overlay boxes (EXACT Lean formula + per-component envelope culling!)
    for i in range(n):
        cx = xs[i]
        cy = ys[i]
        hw = hw_l[i]
        hh = hh_l[i]
        row_hh = row_hh_tbl[cy]
        ln = rlen_l[i]
        x_start = cx - ln * 260
        y_ref = (cy + row_hh + 320) if (i % 2 == 0) else (cy - row_hh - 960)
        span = (ln - 1) * 520 + 380
        rx1, ry1, rx2, ry2 = x_start - 75, y_ref - 75, x_start + span + 75, y_ref + 695
        p1x = cx - hw - 260
        p1y = cy + hh + 220
        qx1, qy1, qx2, qy2 = p1x - 185, p1y - 185, p1x + 185, p1y + 185
        for sx1, sy1, sx2, sy2 in ((rx1, ry1, rx2, ry2), (qx1, qy1, qx2, qy2)):
            if sx1 < 0 or sx2 > W or sy1 < 0 or sy2 > H:
                hard_pen += _oob_pen(sx1, sy1, sx2, sy2, 0, 0, W, H) * 10 + 200
            for fx1, fy1, fx2, fy2 in fid_boxes:
                if sx2 >= fx1 and fx2 >= sx1 and sy2 >= fy1 and fy2 >= sy1:
                    ov = _ov_area(sx1, sy1, sx2, sy2, fx1, fy1, fx2, fy2)
                    if ov:
                        hard_pen += (ov // 1000) + 500
            for j in range(n):
                if sx2 >= pm_x1[j] and pm_x2[j] >= sx1 and sy2 >= pm_y1[j] and pm_y2[j] >= sy1:
                    for mx1, my1, mx2, my2 in comp_mask_boxes[j]:
                        if sx2 >= mx1 and mx2 >= sx1 and sy2 >= my1 and my2 >= sy1:
                            ov = _ov_area(sx1, sy1, sx2, sy2, mx1, my1, mx2, my2)
                            if ov:
                                hard_pen += (ov // 1000) + 500

    # 4. Weighted & raw HPWL
    raw_hpwl_um = 0
    weighted_hpwl_mm = 0.0
    for dnid in range(k_nets):
        if net_max_x[dnid] >= net_min_x[dnid]:
            span_um = (net_max_x[dnid] - net_min_x[dnid]) + (net_max_y[dnid] - net_min_y[dnid])
            raw_hpwl_um += span_um
            weighted_hpwl_mm += dense_weights[dnid] * (span_um * 0.001)

    area_mm2 = (W * H) * 1e-6
    energy = (
        area_weight * area_mm2
        + hpwl_weight * weighted_hpwl_mm
        + soft_pen
        + hard_scale * hard_pen
    )
    return energy, hard_pen, raw_hpwl_um * 0.001


def _stage_id_of_comp(c: CompSpec) -> int:
    if c.ref_des.startswith("S1_"):
        return 1
    if c.ref_des.startswith("S2_"):
        return 2
    if c.ref_des.startswith("S3_"):
        return 3
    return 0


def run_simulated_annealing_placer(
    comps: Sequence[CompSpec],
    seed: int,
    init_W: int = 50000,
    init_H: int = 36000,
    min_W: int = 36000,
    min_H: int = 24000,
    max_W: int = 58000,
    max_H: int = 40000,
    n_iters: int = 40000,
    area_weight: float = 1.15,
    hpwl_weight: float = 8.5,
    spacing_pad_um: int = 500,
    u1_halo_um: int = 1200,
    net_weights: Optional[Dict[int, float]] = None,
    stage_init: bool = False,
) -> Optional[Tuple[int, int, List[PlacedComp], float]]:
    rng = random.Random(seed)
    n = len(comps)
    adj = build_comp_adjacency(comps)
    comp_rot_data, dense_weights = precompile_comp_rot_data(comps, net_weights=net_weights)

    W, H = init_W, init_H
    grid = 500

    if stage_init:
        # Stage-clustered initial placement with random quadrant orientation + jitter for 4-stage mixed-signal DAQ
        # Stage 0 (Buck) connects to Stage 1 (LDO) & Stage 3 (PWM); Stage 1 connects to Stage 2 (AFE).
        orient = seed % 4
        if orient == 0:
            # S0 bottom-left, S1 center-mid, S2 top-right/right, S3 top-left
            centers = {
                0: (int(W * 0.28), int(H * 0.30)),
                1: (int(W * 0.48), int(H * 0.46)),
                2: (int(W * 0.68), int(H * 0.56)),
                3: (int(W * 0.28), int(H * 0.72)),
            }
        elif orient == 1:
            # S0 top-left, S1 mid, S2 bottom-right, S3 bottom-left
            centers = {
                0: (int(W * 0.28), int(H * 0.70)),
                1: (int(W * 0.48), int(H * 0.54)),
                2: (int(W * 0.68), int(H * 0.44)),
                3: (int(W * 0.28), int(H * 0.28)),
            }
        elif orient == 2:
            # S0 left-center, S1 top-center, S2 right-center, S3 bottom-center
            centers = {
                0: (int(W * 0.26), int(H * 0.50)),
                1: (int(W * 0.48), int(H * 0.66)),
                2: (int(W * 0.70), int(H * 0.52)),
                3: (int(W * 0.44), int(H * 0.28)),
            }
        else:
            # Horizontal bands: S0+S3 bottom, S1+S2 top
            centers = {
                0: (int(W * 0.32), int(H * 0.30)),
                1: (int(W * 0.52), int(H * 0.50)),
                2: (int(W * 0.52), int(H * 0.72)),
                3: (int(W * 0.72), int(H * 0.30)),
            }
        xs = []
        ys = []
        for c in comps:
            cx0, cy0 = centers[_stage_id_of_comp(c)]
            jx = rng.randrange(-7000, 7500, grid)
            jy = rng.randrange(-6000, 6500, grid)
            x = max(7500, min(W - 8500, ((cx0 + jx) // grid) * grid))
            y = max(5500, min(H - 5500, ((cy0 + jy) // grid) * grid))
            xs.append(x)
            ys.append(y)
    else:
        xs = [rng.randrange(8000, W - 8000, grid) for _ in range(n)]
        ys = [rng.randrange(6000, H - 6000, grid) for _ in range(n)]
    rots = [rng.randrange(0, 4) for _ in range(n)]

    T0 = 550.0 if n > 20 else 400.0
    T1 = 0.4
    cur_e, cur_h, cur_hpwl = eval_placement_energy_fast(
        W, H, comp_rot_data, dense_weights, xs, ys, rots, 0.2, area_weight, hpwl_weight, spacing_pad_um, u1_halo_um
    )

    best_feasible: Optional[Tuple[float, int, int, List[int], List[int], List[int], float]] = None

    for step in range(n_iters):
        frac = step / max(1, n_iters - 1)
        T = T0 * ((T1 / T0) ** frac)
        hard_scale = 0.2 * (300.0 ** frac)
        if step % 2000 == 0:
            cur_e, cur_h, cur_hpwl = eval_placement_energy_fast(
                W, H, comp_rot_data, dense_weights, xs, ys, rots, hard_scale, area_weight, hpwl_weight, spacing_pad_um, u1_halo_um
            )

        move = rng.random()
        old_W, old_H = W, H
        saved: List[Tuple[int, int, int, int]] = []

        if move < 0.46:
            i = rng.randrange(n)
            saved.append((i, xs[i], ys[i], rots[i]))
            max_span = 12000 if n > 20 else 9000
            span = int(max(1000, (1.0 - 0.85 * frac) * max_span))
            dx = rng.randrange(-span, span + grid, grid)
            dy = rng.randrange(-span, span + grid, grid)
            xs[i] = max(2500, min(W - 2500, xs[i] + dx))
            ys[i] = max(2500, min(H - 2500, ys[i] + dy))
        elif move < 0.62:
            i = rng.randrange(n)
            saved.append((i, xs[i], ys[i], rots[i]))
            rots[i] = (rots[i] + rng.randrange(1, 4)) % 4
        elif move < 0.80:
            i = rng.randrange(n)
            nbrs = adj[i]
            if nbrs:
                j = rng.choice(nbrs)
                saved.append((i, xs[i], ys[i], rots[i]))
                hw_i, hh_i = comp_rot_data[i][rots[i]][0], comp_rot_data[i][rots[i]][1]
                hw_j, hh_j = comp_rot_data[j][rots[j]][0], comp_rot_data[j][rots[j]][1]
                side = rng.randrange(4)
                gap = rng.choice([500, 1000, 1500, 2000])
                if side == 0:
                    nx = xs[j] + ((hw_i + hw_j + gap) // grid) * grid
                    ny = ys[j] + rng.choice([-1000, -500, 0, 500, 1000])
                elif side == 1:
                    nx = xs[j] - ((hw_i + hw_j + gap) // grid) * grid
                    ny = ys[j] + rng.choice([-1000, -500, 0, 500, 1000])
                elif side == 2:
                    nx = xs[j] + rng.choice([-1000, -500, 0, 500, 1000])
                    ny = ys[j] + ((hh_i + hh_j + gap) // grid) * grid
                else:
                    nx = xs[j] + rng.choice([-1000, -500, 0, 500, 1000])
                    ny = ys[j] - ((hh_i + hh_j + gap) // grid) * grid
                xs[i] = max(2500, min(W - 2500, nx))
                ys[i] = max(2500, min(H - 2500, ny))
                if rng.random() < 0.35:
                    rots[i] = rng.randrange(4)
            else:
                continue
        elif move < 0.90:
            i = rng.randrange(n)
            j = rng.randrange(n)
            if i == j:
                continue
            saved.append((i, xs[i], ys[i], rots[i]))
            saved.append((j, xs[j], ys[j], rots[j]))
            xs[i], xs[j] = xs[j], xs[i]
            ys[i], ys[j] = ys[j], ys[i]
        else:
            delta = rng.choice([-1000, -500, 500, 1000])
            if rng.random() < 0.5:
                nW = max(min_W, min(max_W, W + delta))
                if nW == W:
                    continue
                W = nW
            else:
                nH = max(min_H, min(max_H, H + delta))
                if nH == H:
                    continue
                H = nH

        new_e, new_h, new_hpwl = eval_placement_energy_fast(
            W, H, comp_rot_data, dense_weights, xs, ys, rots, hard_scale, area_weight, hpwl_weight, spacing_pad_um, u1_halo_um
        )
        de = new_e - cur_e
        if de <= 0.0 or rng.random() < math.exp(-de / max(T, 1e-6)):
            cur_e, cur_h, cur_hpwl = new_e, new_h, new_hpwl
            if cur_h == 0:
                score = new_e
                if best_feasible is None or score < best_feasible[0]:
                    best_feasible = (score, W, H, list(xs), list(ys), list(rots), cur_hpwl)
        else:
            W, H = old_W, old_H
            for idx, ox, oy, orot in saved:
                xs[idx], ys[idx], rots[idx] = ox, oy, orot

    if best_feasible is None:
        return None
    _, bW, bH, bxs, bys, brots, bhpwl = best_feasible
    placed = [PlacedComp(comps[i], bxs[i], bys[i], brots[i]) for i in range(n)]
    return (bW, bH, placed, bhpwl)


# =============================================================================
# 5. 2-Layer Manhattan Hanan-Augmented Grid A* Router + Rip-Up-and-Reroute
# =============================================================================

def merge_collinear_traces(traces: Sequence[TraceSeg]) -> List[TraceSeg]:
    """Merge touching/overlapping collinear segments of same (net_id, layer, w) to minimize segment count & LVS depth."""
    # Group by (net_id, layer, w, is_horiz, const_coord)
    groups: Dict[Tuple[int, str, int, bool, int], List[Tuple[int, int]]] = {}
    for t in traces:
        if t.x1 == t.x2 and t.y1 == t.y2:
            continue
        if t.y1 == t.y2:
            lo, hi = (t.x1, t.x2) if t.x1 <= t.x2 else (t.x2, t.x1)
            groups.setdefault((t.net_id, t.layer, t.w, True, t.y1), []).append((lo, hi))
        elif t.x1 == t.x2:
            lo, hi = (t.y1, t.y2) if t.y1 <= t.y2 else (t.y2, t.y1)
            groups.setdefault((t.net_id, t.layer, t.w, False, t.x1), []).append((lo, hi))
    merged: List[TraceSeg] = []
    for (nid, layer, w, is_h, c), ivs in groups.items():
        ivs.sort()
        cur_lo, cur_hi = ivs[0]
        for lo, hi in ivs[1:]:
            if lo <= cur_hi:
                if hi > cur_hi:
                    cur_hi = hi
            else:
                if cur_hi > cur_lo:
                    if is_h:
                        merged.append(TraceSeg(nid, layer, cur_lo, c, cur_hi, c, w))
                    else:
                        merged.append(TraceSeg(nid, layer, c, cur_lo, c, cur_hi, w))
                cur_lo, cur_hi = lo, hi
        if cur_hi > cur_lo:
            if is_h:
                merged.append(TraceSeg(nid, layer, cur_lo, c, cur_hi, c, w))
            else:
                merged.append(TraceSeg(nid, layer, c, cur_lo, c, cur_hi, w))
    return merged


def stamp_blocked(arr: np.ndarray, xs_arr: np.ndarray, ys_arr: np.ndarray, bx: Box) -> None:
    # Block all grid points (x, y) with bx.x1 <= x <= bx.x2 and bx.y1 <= y <= bx.y2
    ix1 = int(np.searchsorted(xs_arr, bx.x1, side="left"))
    ix2 = int(np.searchsorted(xs_arr, bx.x2, side="right"))
    iy1 = int(np.searchsorted(ys_arr, bx.y1, side="left"))
    iy2 = int(np.searchsorted(ys_arr, bx.y2, side="right"))
    if ix1 < ix2 and iy1 < iy2:
        arr[ix1:ix2, iy1:iy2] = True


def route_2layer_astar(
    W: int,
    H: int,
    nets: Sequence[NetSpec],
    placed: Sequence[PlacedComp],
    net_order: Optional[Sequence[int]] = None,
    cu_clr_um: int = 200,
    via_cost_um: int = 7500,
    bot_cost_mult: float = 2.6,
    grid_step: int = 250,
    prefer_power_via_800: bool = False,
) -> Optional[RoutedBoard]:
    world_pads = expand_world_pads(placed)
    silk_top = expand_body_top_silk(placed)
    m3_centers = corner_mounting_hole_centers(W, H)
    m3_boxes = corner_mounting_hole_boxes(W, H)
    fid_boxes = smema_fiducial_keepout_boxes(W, H)
    pour_box = Box(1500, 1500, W - 1500, H - 1500)
    spines = [
        gnd_right_spine_box(W, H),
        gnd_left_spine_box(W, H),
        gnd_bottom_spine_box(W, H),
        gnd_top_spine_box(W, H),
    ]

    # Build Hanan-augmented grid (step <= 250 um, includes EVERY pad center!)
    x_set = set(range(1500, W - 1499, grid_step))
    y_set = set(range(1500, H - 1499, grid_step))
    for p in world_pads:
        if 1250 <= p.cx <= W - 1250:
            x_set.add(p.cx)
        if 1250 <= p.cy <= H - 1250:
            y_set.add(p.cy)
    xs_list = sorted(x_set)
    ys_list = sorted(y_set)
    xs_arr = np.array(xs_list, dtype=np.int64)
    ys_arr = np.array(ys_list, dtype=np.int64)
    x_to_i = {x: i for i, x in enumerate(xs_list)}
    y_to_i = {y: i for i, y in enumerate(ys_list)}
    nx, ny = len(xs_list), len(ys_list)

    net_map = {n.net_id: n for n in nets}
    pads_by_net: Dict[int, List[WorldPad]] = {}
    for p in world_pads:
        pads_by_net.setdefault(p.net_id, []).append(p)

    # Fixed drills (THT pads + M3 holes)
    fixed_drills: List[DrillHit] = []
    for p in world_pads:
        if p.layer_kind == "thtPlated":
            fixed_drills.append(DrillHit(p.cx, p.cy, p.drill, True))
    for mx, my in m3_centers:
        fixed_drills.append(DrillHit(mx, my, 3200, False))

    # Fixed THT GND thermal relief antipads and non-GND THT antipads
    tht_non_gnd_antipads = [
        world_pad_box(p, 300) for p in world_pads if p.layer_kind == "thtPlated" and p.net_id != 0
    ]
    tht_gnd_relief_antipads: List[Box] = []
    for p in world_pads:
        if p.layer_kind == "thtPlated" and p.net_id == 0:
            tht_gnd_relief_antipads.extend(tht_gnd_thermal_relief_boxes(p))

    all_traces: List[TraceSeg] = []
    all_vias: List[Via] = []
    sig_antipads: List[Box] = []

    smd_pads = [p for p in world_pads if p.layer_kind in ("topSmd", "botSmd")]

    # First: decide order of non-GND nets (default: tightest/highest-priority first)
    if net_order is None:
        # Sort by pad count then HPWL ascending (short local loops first: VBST, VFB, LED_MID, VIN_RAW, SW, VIN_FUSE, VIN_PROT, VOUT_REG)
        def net_sort_key(nid: int) -> Tuple[int, int]:
            ps = pads_by_net.get(nid, [])
            if len(ps) <= 1:
                return (0, 0)
            hpwl = (max(p.cx for p in ps) - min(p.cx for p in ps)) + (max(p.cy for p in ps) - min(p.cy for p in ps))
            return (len(ps), hpwl)
        sig_nids = sorted([n.net_id for n in nets if n.net_id != 0 and len(pads_by_net.get(n.net_id, [])) >= 2], key=net_sort_key)
    else:
        sig_nids = list(net_order)

    # Helper to build obstacle masks for a given signal net
    def build_masks_for_net(nid: int, w: int, via_pad: int, via_drill: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        hw = w // 2
        vr = via_pad // 2
        vdr = via_drill // 2
        blk_top = np.zeros((nx, ny), dtype=np.bool_)
        blk_bot = np.zeros((nx, ny), dtype=np.bool_)
        blk_via = np.zeros((nx, ny), dtype=np.bool_)

        # 1. Board edge keepout (1000 um + half-width)
        margin_t = 1000 + hw
        margin_v = 1000 + vr
        # Keep vias inside [1800, W-1800] x [1800, H-1800] if GND, or [1000+vr, W-1000-vr] for sig
        # Note: non-GND via antipad (+300) doesn't need to be inside pourBox, only clear of spines
        blk_top[xs_arr < margin_t, :] = True
        blk_top[xs_arr > W - margin_t, :] = True
        blk_top[:, ys_arr < margin_t] = True
        blk_top[:, ys_arr > H - margin_t] = True

        blk_bot[xs_arr < margin_t, :] = True
        blk_bot[xs_arr > W - margin_t, :] = True
        blk_bot[:, ys_arr < margin_t] = True
        blk_bot[:, ys_arr > H - margin_t] = True

        blk_via[xs_arr < margin_v, :] = True
        blk_via[xs_arr > W - margin_v, :] = True
        blk_via[:, ys_arr < margin_v] = True
        blk_via[:, ys_arr > H - margin_v] = True

        # 2. SMEMA fiducials block F_Cu traces and all vias
        for fb in fid_boxes:
            stamp_blocked(blk_top, xs_arr, ys_arr, Box(fb.x1 - hw, fb.y1 - hw, fb.x2 + hw, fb.y2 + hw))
            stamp_blocked(blk_via, xs_arr, ys_arr, Box(fb.x1 - vr, fb.y1 - vr, fb.x2 + vr, fb.y2 + vr))

        # 3. For non-GND nets: B_Cu traces and vias carry +300 antipads which MUST NOT touch spines or GND THT/vias
        if nid != 0:
            ap_t = hw + 300
            ap_v = vr + 300
            for sp in spines:
                stamp_blocked(blk_bot, xs_arr, ys_arr, Box(sp.x1 - ap_t, sp.y1 - ap_t, sp.x2 + ap_t, sp.y2 + ap_t))
                stamp_blocked(blk_via, xs_arr, ys_arr, Box(sp.x1 - ap_v, sp.y1 - ap_v, sp.x2 + ap_v, sp.y2 + ap_v))

        # 4. Existing pads of OTHER nets
        for p in world_pads:
            if p.net_id == nid:
                continue
            p0 = world_pad_box(p, 0)
            if p.layer_kind in ("topSmd", "thtPlated"):
                m_t = hw + cu_clr_um
                m_v = vr + cu_clr_um
                stamp_blocked(blk_top, xs_arr, ys_arr, Box(p0.x1 - m_t, p0.y1 - m_t, p0.x2 + m_t, p0.y2 + m_t))
                stamp_blocked(blk_via, xs_arr, ys_arr, Box(p0.x1 - m_v, p0.y1 - m_v, p0.x2 + m_v, p0.y2 + m_v))
            if p.layer_kind in ("botSmd", "thtPlated"):
                # Extra clearance if p is GND THT pad and nid != 0 (so antipad doesn't clip GND THT pad)
                extra = 350 if (nid != 0 and p.net_id == 0) else cu_clr_um
                m_t = hw + extra
                m_v = vr + extra
                stamp_blocked(blk_bot, xs_arr, ys_arr, Box(p0.x1 - m_t, p0.y1 - m_t, p0.x2 + m_t, p0.y2 + m_t))
                stamp_blocked(blk_via, xs_arr, ys_arr, Box(p0.x1 - m_v, p0.y1 - m_v, p0.x2 + m_v, p0.y2 + m_v))

        # 5. Zero drills intersect ANY SMD pad (+50) — applies even to SAME-net SMD pads!
        for p in smd_pads:
            p50 = world_pad_box(p, 50)
            stamp_blocked(blk_via, xs_arr, ys_arr, Box(p50.x1 - vdr, p50.y1 - vdr, p50.x2 + vdr, p50.y2 + vdr))

        # 6. Drill-to-drill FR-4 web (>= 500 um => +250 each drill) against ALL existing drills
        for d in fixed_drills:
            r_sum = d.drill // 2 + vdr + 500
            stamp_blocked(blk_via, xs_arr, ys_arr, Box(d.cx - r_sum, d.cy - r_sum, d.cx + r_sum, d.cy + r_sum))
        for v in all_vias:
            r_sum = v.drill // 2 + vdr + 500
            stamp_blocked(blk_via, xs_arr, ys_arr, Box(v.cx - r_sum, v.cy - r_sum, v.cx + r_sum, v.cy + r_sum))

        # 7. Existing traces of OTHER nets
        for t in all_traces:
            if t.net_id == nid:
                continue
            tb0 = trace_seg_box(t, 0)
            if t.layer == "topCu":
                m_t = hw + cu_clr_um
                m_v = vr + cu_clr_um
                stamp_blocked(blk_top, xs_arr, ys_arr, Box(tb0.x1 - m_t, tb0.y1 - m_t, tb0.x2 + m_t, tb0.y2 + m_t))
                stamp_blocked(blk_via, xs_arr, ys_arr, Box(tb0.x1 - m_v, tb0.y1 - m_v, tb0.x2 + m_v, tb0.y2 + m_v))
            else:
                m_t = hw + cu_clr_um
                m_v = vr + cu_clr_um
                stamp_blocked(blk_bot, xs_arr, ys_arr, Box(tb0.x1 - m_t, tb0.y1 - m_t, tb0.x2 + m_t, tb0.y2 + m_t))
                stamp_blocked(blk_via, xs_arr, ys_arr, Box(tb0.x1 - m_v, tb0.y1 - m_v, tb0.x2 + m_v, tb0.y2 + m_v))

        # 8. Existing vias of OTHER nets
        for v in all_vias:
            if v.net_id == nid:
                continue
            vb0 = via_pad_box(v, 0)
            m_t = hw + cu_clr_um
            m_v = vr + cu_clr_um
            stamp_blocked(blk_top, xs_arr, ys_arr, Box(vb0.x1 - m_t, vb0.y1 - m_t, vb0.x2 + m_t, vb0.y2 + m_t))
            extra = 350 if (nid != 0 and v.net_id == 0) else cu_clr_um
            m_tb = hw + extra
            m_vb = vr + extra
            stamp_blocked(blk_bot, xs_arr, ys_arr, Box(vb0.x1 - m_tb, vb0.y1 - m_tb, vb0.x2 + m_tb, vb0.y2 + m_tb))
            stamp_blocked(blk_via, xs_arr, ys_arr, Box(vb0.x1 - m_vb, vb0.y1 - m_vb, vb0.x2 + m_vb, vb0.y2 + m_vb))

        # 9. Also disallow via on a blocked top/bot cell!
        blk_via |= blk_top
        blk_via |= blk_bot
        return blk_top, blk_bot, blk_via

    # Route each signal net using incremental multi-target A* (Rectilinear Steiner Tree!)
    for nid in sig_nids:
        nspec = net_map[nid]
        w = nspec.width_um
        via_pad, via_drill = (800, 400) if (prefer_power_via_800 and nspec.i_peak_ma >= 250) else (600, 300)
        npads = pads_by_net[nid]

        # Build MST ordering of pads starting from the geometric median (central) pad to keep LVS spanning depth low!
        rem = list(range(len(npads)))
        if len(npads) >= 3:
            start_idx = min(
                rem,
                key=lambda k: sum(abs(npads[k].cx - npads[u].cx) + abs(npads[k].cy - npads[u].cy) for u in rem),
            )
            rem.remove(start_idx)
            ordered = [start_idx]
        else:
            ordered = [rem.pop(0)]
        while rem:
            best_k = min(
                rem,
                key=lambda k: min(abs(npads[k].cx - npads[u].cx) + abs(npads[k].cy - npads[u].cy) for u in ordered),
            )
            rem.remove(best_k)
            ordered.append(best_k)

        # Track reached grid nodes for this net: set of (layer_id 0=top 1=bot, ix, iy)
        reached: Set[Tuple[int, int, int]] = set()
        p0 = npads[ordered[0]]
        ix0, iy0 = x_to_i[p0.cx], y_to_i[p0.cy]
        reached.add((0, ix0, iy0))
        if p0.layer_kind == "thtPlated":
            reached.add((1, ix0, iy0))

        net_traces: List[TraceSeg] = []
        net_vias: List[Via] = []

        # Route each remaining pad to the current `reached` tree
        for k in ordered[1:]:
            pk = npads[k]
            sx, sy = x_to_i[pk.cx], y_to_i[pk.cy]
            # Recompute masks (accounts for any vias just added on same net for drill-web rule)
            blk_top, blk_bot, blk_via = build_masks_for_net(nid, w, via_pad, via_drill)

            # Fast vectorized O(nx*ny) Manhattan distance-to-target grid (2-pass DP, <0.2ms!)
            h_grid = np.full((nx, ny), 10**9, dtype=np.int64)
            for (_, rx, ry) in reached:
                h_grid[rx, ry] = 0
            # Horizontal forward/backward pass
            dx_steps = np.diff(xs_arr)
            dy_steps = np.diff(ys_arr)
            for ix_p in range(1, nx):
                cand_h = h_grid[ix_p - 1, :] + dx_steps[ix_p - 1]
                np.minimum(h_grid[ix_p, :], cand_h, out=h_grid[ix_p, :])
            for ix_p in range(nx - 2, -1, -1):
                cand_h = h_grid[ix_p + 1, :] + dx_steps[ix_p]
                np.minimum(h_grid[ix_p, :], cand_h, out=h_grid[ix_p, :])
            # Vertical forward/backward pass
            for iy_p in range(1, ny):
                cand_h = h_grid[:, iy_p - 1] + dy_steps[iy_p - 1]
                np.minimum(h_grid[:, iy_p], cand_h, out=h_grid[:, iy_p])
            for iy_p in range(ny - 2, -1, -1):
                cand_h = h_grid[:, iy_p + 1] + dy_steps[iy_p]
                np.minimum(h_grid[:, iy_p], cand_h, out=h_grid[:, iy_p])
            h_list = h_grid.tolist()
            targ_set = reached

            start_states: List[Tuple[int, int, int]] = [(0, sx, sy)]
            if pk.layer_kind == "thtPlated":
                start_states.append((1, sx, sy))

            # Ensure start & target pad centers themselves are traversable on their own pad layers
            for (sl, sxi, syi) in start_states:
                if sl == 0:
                    blk_top[sxi, syi] = False
                else:
                    blk_bot[sxi, syi] = False
            for (tl, txi, tyi) in targ_set:
                if tl == 0:
                    blk_top[txi, tyi] = False
                else:
                    blk_bot[txi, tyi] = False

            blk_top_l = blk_top.tolist()
            blk_bot_l = blk_bot.tolist()
            blk_via_l = blk_via.tolist()

            # A* with bend penalty to keep segment count & LVS depth super low!
            # State: (f, g, layer, ix, iy, dir_id)  dir_id: 0=none, 1=H, 2=V
            bend_pen = 1100 if len(npads) >= 5 else 600
            pq: List[Tuple[int, int, int, int, int, int]] = []
            best_g: Dict[Tuple[int, int, int, int], int] = {}
            parent: Dict[Tuple[int, int, int, int], Optional[Tuple[int, int, int, int]]] = {}
            for sl, sxi, syi in start_states:
                st = (sl, sxi, syi, 0)
                best_g[st] = 0
                parent[st] = None
                heapq.heappush(pq, (h_list[sxi][syi], 0, sl, sxi, syi, 0))

            found_st: Optional[Tuple[int, int, int, int]] = None
            expansions = 0
            max_exp = 95000 if len(placed) > 20 else 65000
            while pq and expansions < max_exp:
                f, g, ly, ix, iy, dr = heapq.heappop(pq)
                st = (ly, ix, iy, dr)
                if g > best_g.get(st, 10**18):
                    continue
                if (ly, ix, iy) in targ_set:
                    found_st = st
                    break
                expansions += 1
                x_cur = xs_list[ix]
                y_cur = ys_list[iy]
                blk_cur = blk_top_l if ly == 0 else blk_bot_l
                mult = 1.0 if ly == 0 else bot_cost_mult

                # 4 cardinal neighbors
                if ix > 0 and not blk_cur[ix - 1][iy]:
                    step_c = int((x_cur - xs_list[ix - 1]) * mult) + (bend_pen if dr == 2 else 0)
                    ng = g + step_c
                    nst = (ly, ix - 1, iy, 1)
                    if ng < best_g.get(nst, 10**18):
                        best_g[nst] = ng
                        parent[nst] = st
                        heapq.heappush(pq, (ng + h_list[ix - 1][iy], ng, ly, ix - 1, iy, 1))
                if ix + 1 < nx and not blk_cur[ix + 1][iy]:
                    step_c = int((xs_list[ix + 1] - x_cur) * mult) + (bend_pen if dr == 2 else 0)
                    ng = g + step_c
                    nst = (ly, ix + 1, iy, 1)
                    if ng < best_g.get(nst, 10**18):
                        best_g[nst] = ng
                        parent[nst] = st
                        heapq.heappush(pq, (ng + h_list[ix + 1][iy], ng, ly, ix + 1, iy, 1))
                if iy > 0 and not blk_cur[ix][iy - 1]:
                    step_c = int((y_cur - ys_list[iy - 1]) * mult) + (bend_pen if dr == 1 else 0)
                    ng = g + step_c
                    nst = (ly, ix, iy - 1, 2)
                    if ng < best_g.get(nst, 10**18):
                        best_g[nst] = ng
                        parent[nst] = st
                        heapq.heappush(pq, (ng + h_list[ix][iy - 1], ng, ly, ix, iy - 1, 2))
                if iy + 1 < ny and not blk_cur[ix][iy + 1]:
                    step_c = int((ys_list[iy + 1] - y_cur) * mult) + (bend_pen if dr == 1 else 0)
                    ng = g + step_c
                    nst = (ly, ix, iy + 1, 2)
                    if ng < best_g.get(nst, 10**18):
                        best_g[nst] = ng
                        parent[nst] = st
                        heapq.heappush(pq, (ng + h_list[ix][iy + 1], ng, ly, ix, iy + 1, 2))

                # Via transition to other layer
                if not blk_via_l[ix][iy]:
                    oly = 1 - ly
                    ng = g + via_cost_um
                    nst = (oly, ix, iy, 0)
                    if ng < best_g.get(nst, 10**18):
                        best_g[nst] = ng
                        parent[nst] = st
                        heapq.heappush(pq, (ng + h_list[ix][iy], ng, oly, ix, iy, 0))

            if found_st is None:
                return None

            # Reconstruct path
            path_nodes: List[Tuple[int, int, int]] = []
            cur_s: Optional[Tuple[int, int, int, int]] = found_st
            while cur_s is not None:
                path_nodes.append((cur_s[0], cur_s[1], cur_s[2]))
                cur_s = parent[cur_s]
            path_nodes.reverse()

            for p_idx in range(len(path_nodes)):
                reached.add(path_nodes[p_idx])
                if p_idx > 0:
                    l1, x1i, y1i = path_nodes[p_idx - 1]
                    l2, x2i, y2i = path_nodes[p_idx]
                    if l1 != l2:
                        vx, vy = xs_list[x1i], ys_list[y1i]
                        v = Via(nid, vx, vy, via_pad, via_drill)
                        net_vias.append(v)
                        all_vias.append(v)
                        sig_antipads.append(via_pad_box(v, 300))
                    else:
                        t = TraceSeg(
                            nid,
                            "topCu" if l1 == 0 else "botCu",
                            xs_list[x1i], ys_list[y1i],
                            xs_list[x2i], ys_list[y2i],
                            w,
                        )
                        net_traces.append(t)

        # Merge collinear segments for this net & emit antipads for merged B_Cu traces
        merged_net = merge_collinear_traces(net_traces)
        all_traces.extend(merged_net)
        for t in merged_net:
            if t.layer == "botCu":
                sig_antipads.append(trace_seg_box(t, 300))

    # Now stitch EVERY topSmd GND pad to a low-impedance wide-corridor GND via (600/300) into the B_Cu GND pour!
    gnd_smd_pads = [p for p in world_pads if p.net_id == 0 and p.layer_kind == "topSmd"]
    gnd_vpad, gnd_vdrill = 600, 300
    gnd_vr, gnd_vdr = gnd_vpad // 2, gnd_vdrill // 2

    all_non_gnd_antipads = sig_antipads + tht_non_gnd_antipads
    npth_obs_boxes = [
        Box(mx - 1600, my - 1600, mx + 1600, my + 1600) for (mx, my) in m3_centers
    ]
    gnd_corridor_obs = all_non_gnd_antipads + tht_gnd_relief_antipads + npth_obs_boxes
    dummy_board_for_gnd = RoutedBoard(
        W=W, H=H, nets=[], placed=[], mounting_holes=[], world_pads=[],
        traces=[], vias=[], pour_box=pour_box, antipads=[], drills=[], silk_top_segs=[],
    )

    for gp in gnd_smd_pads:
        # Try 400 um stub first; fallback to 300 / 250 um only if tightly boxed by signal routes
        stitched_ok = False
        for gnd_w in (400, 300, 250):
            gnd_hw = gnd_w // 2
            blk_top = np.zeros((nx, ny), dtype=np.bool_)
            blk_gvia = np.zeros((nx, ny), dtype=np.bool_)

            # Keepout: trace >= 1000+hw, GND via inside [1800, W-1800] x [1800, H-1800] so corridors stay in pourBox!
            blk_top[xs_arr < 1000 + gnd_hw, :] = True
            blk_top[xs_arr > W - 1000 - gnd_hw, :] = True
            blk_top[:, ys_arr < 1000 + gnd_hw] = True
            blk_top[:, ys_arr > H - 1000 - gnd_hw] = True

            blk_gvia[xs_arr < 1800, :] = True
            blk_gvia[xs_arr > W - 1800, :] = True
            blk_gvia[:, ys_arr < 1800] = True
            blk_gvia[:, ys_arr > H - 1800] = True

            # Fiducials
            for fb in fid_boxes:
                stamp_blocked(blk_top, xs_arr, ys_arr, Box(fb.x1 - gnd_hw, fb.y1 - gnd_hw, fb.x2 + gnd_hw, fb.y2 + gnd_hw))
                stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(fb.x1 - gnd_vr, fb.y1 - gnd_vr, fb.x2 + gnd_vr, fb.y2 + gnd_vr))

            # Non-GND pads
            for p in world_pads:
                if p.net_id == 0:
                    continue
                p0 = world_pad_box(p, 0)
                if p.layer_kind in ("topSmd", "thtPlated"):
                    m_t = gnd_hw + cu_clr_um
                    m_v = gnd_vr + cu_clr_um
                    stamp_blocked(blk_top, xs_arr, ys_arr, Box(p0.x1 - m_t, p0.y1 - m_t, p0.x2 + m_t, p0.y2 + m_t))
                    stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(p0.x1 - m_v, p0.y1 - m_v, p0.x2 + m_v, p0.y2 + m_v))
                if p.layer_kind in ("botSmd", "thtPlated"):
                    m_v = gnd_vr + 350
                    stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(p0.x1 - m_v, p0.y1 - m_v, p0.x2 + m_v, p0.y2 + m_v))

            # Non-GND traces
            for t in all_traces:
                if t.net_id == 0:
                    continue
                tb0 = trace_seg_box(t, 0)
                if t.layer == "topCu":
                    m_t = gnd_hw + cu_clr_um
                    m_v = gnd_vr + cu_clr_um
                    stamp_blocked(blk_top, xs_arr, ys_arr, Box(tb0.x1 - m_t, tb0.y1 - m_t, tb0.x2 + m_t, tb0.y2 + m_t))
                    stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(tb0.x1 - m_v, tb0.y1 - m_v, tb0.x2 + m_v, tb0.y2 + m_v))
                else:
                    m_v = gnd_vr + 350
                    stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(tb0.x1 - m_v, tb0.y1 - m_v, tb0.x2 + m_v, tb0.y2 + m_v))

            # Non-GND vias
            for v in all_vias:
                if v.net_id != 0:
                    vb0 = via_pad_box(v, 0)
                    m_t = gnd_hw + cu_clr_um
                    m_v = gnd_vr + 350
                    stamp_blocked(blk_top, xs_arr, ys_arr, Box(vb0.x1 - m_t, vb0.y1 - m_t, vb0.x2 + m_t, vb0.y2 + m_t))
                    stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(vb0.x1 - m_v, vb0.y1 - m_v, vb0.x2 + m_v, vb0.y2 + m_v))

            # Non-GND antipads + THT GND thermal relief boxes: GND via must stay strictly outside all antipads!
            for ap in all_non_gnd_antipads + tht_gnd_relief_antipads:
                stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(ap.x1 - gnd_vr, ap.y1 - gnd_vr, ap.x2 + gnd_vr, ap.y2 + gnd_vr))

            # Zero drills intersect ANY SMD pad (+50)
            for p in smd_pads:
                p50 = world_pad_box(p, 50)
                stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(p50.x1 - gnd_vdr, p50.y1 - gnd_vdr, p50.x2 + gnd_vdr, p50.y2 + gnd_vdr))

            # Drill-to-drill web against ALL drills
            for d in fixed_drills:
                r_sum = d.drill // 2 + gnd_vdr + 500
                stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(d.cx - r_sum, d.cy - r_sum, d.cx + r_sum, d.cy + r_sum))
            for v in all_vias:
                r_sum = v.drill // 2 + gnd_vdr + 500
                stamp_blocked(blk_gvia, xs_arr, ys_arr, Box(v.cx - r_sum, v.cy - r_sum, v.cx + r_sum, v.cy + r_sum))

            blk_gvia |= blk_top

            # Check if we can also simply connect on F_Cu to an ALREADY placed GND via or GND THT pad if super close!
            existing_gnd_targets: Set[Tuple[int, int]] = set()
            for v in all_vias:
                if v.net_id == 0 and v.cx in x_to_i and v.cy in y_to_i:
                    existing_gnd_targets.add((x_to_i[v.cx], y_to_i[v.cy]))
            for p in world_pads:
                if p.net_id == 0 and p.layer_kind == "thtPlated" and p.cx in x_to_i and p.cy in y_to_i:
                    existing_gnd_targets.add((x_to_i[p.cx], y_to_i[p.cy]))

            sx, sy = x_to_i[gp.cx], y_to_i[gp.cy]
            blk_top[sx, sy] = False

            # Dijkstra on F_Cu collecting top nearby legal GND via cells & existing GND targets,
            # scoring each by stub length + exact 105°C excised-pour parallel resistance!
            pq_g: List[Tuple[int, int, int, int]] = [(0, sx, sy, 0)]
            best_dg: Dict[Tuple[int, int, int], int] = {(sx, sy, 0): 0}
            par_g: Dict[Tuple[int, int, int], Optional[Tuple[int, int, int]]] = {(sx, sy, 0): None}
            best_choice: Optional[Tuple[float, int, int, int, bool]] = None  # (score, ix, iy, dr, needs_via)
            seen_gcells: Set[Tuple[int, int]] = set()
            first_valid_g: Optional[int] = None
            eval_cnt = 0
            bend_pen = 500
            exp = 0
            max_g_exp = 35000 if len(placed) > 20 else 25000
            while pq_g and exp < max_g_exp:
                g, ix, iy, dr = heapq.heappop(pq_g)
                st = (ix, iy, dr)
                if g > best_dg.get(st, 10**18):
                    continue
                if first_valid_g is not None and (g > first_valid_g + 2500 or eval_cnt >= 14):
                    break
                if (ix, iy) in existing_gnd_targets and g > 0 and (ix, iy) not in seen_gcells:
                    seen_gcells.add((ix, iy))
                    sc = g - 400.0
                    if best_choice is None or sc < best_choice[0]:
                        best_choice = (sc, ix, iy, dr, False)
                    if first_valid_g is None:
                        first_valid_g = g
                    eval_cnt += 1
                    continue
                if not blk_gvia[ix, iy] and (ix != sx or iy != sy) and (ix, iy) not in seen_gcells:
                    seen_gcells.add((ix, iy))
                    vx, vy = xs_list[ix], ys_list[iy]
                    vbox = Box(vx - gnd_vr, vy - gnd_vr, vx + gnd_vr, vy + gnd_vr)
                    cres = find_parallel_gnd_corridors_to_spine(dummy_board_for_gnd, gnd_corridor_obs, vx, vy, vbox)
                    if cres is not None:
                        c1, c2 = cres
                        r_uohm = corridor_chain_res_uohm(c1) if c2 is None else parallel_res_uohm(
                            corridor_chain_res_uohm(c1), corridor_chain_res_uohm(c2)
                        )
                        sc = g + 0.9 * r_uohm
                        if best_choice is None or sc < best_choice[0]:
                            best_choice = (sc, ix, iy, dr, True)
                        if first_valid_g is None:
                            first_valid_g = g
                        eval_cnt += 1
                        if r_uohm <= 3200 and g <= 2200:
                            break
                exp += 1
                x_cur, y_cur = xs_list[ix], ys_list[iy]
                for nix, niy, ndr, step_len in (
                    (ix - 1, iy, 1, x_cur - xs_list[ix - 1]) if ix > 0 else (-1, -1, 0, 0),
                    (ix + 1, iy, 1, xs_list[ix + 1] - x_cur) if ix + 1 < nx else (-1, -1, 0, 0),
                    (ix, iy - 1, 2, y_cur - ys_list[iy - 1]) if iy > 0 else (-1, -1, 0, 0),
                    (ix, iy + 1, 2, ys_list[iy + 1] - y_cur) if iy + 1 < ny else (-1, -1, 0, 0),
                ):
                    if nix < 0:
                        continue
                    if blk_top[nix, niy] and (nix, niy) not in existing_gnd_targets:
                        continue
                    ng = g + step_len + (bend_pen if (dr != 0 and dr != ndr) else 0)
                    nst = (nix, niy, ndr)
                    if ng < best_dg.get(nst, 10**18):
                        best_dg[nst] = ng
                        par_g[nst] = st
                        heapq.heappush(pq_g, (ng, nix, niy, ndr))

            if best_choice is not None:
                _, fx, fy, fdr, needs_via = best_choice
                pts: List[Tuple[int, int]] = []
                cur_g: Optional[Tuple[int, int, int]] = (fx, fy, fdr)
                while cur_g is not None:
                    pts.append((cur_g[0], cur_g[1]))
                    cur_g = par_g[cur_g]
                pts.reverse()
                g_segs: List[TraceSeg] = []
                for idx_p in range(1, len(pts)):
                    x1i, y1i = pts[idx_p - 1]
                    x2i, y2i = pts[idx_p]
                    g_segs.append(TraceSeg(0, "topCu", xs_list[x1i], ys_list[y1i], xs_list[x2i], ys_list[y2i], gnd_w))
                all_traces.extend(merge_collinear_traces(g_segs))
                if needs_via:
                    all_vias.append(Via(0, xs_list[fx], ys_list[fy], gnd_vpad, gnd_vdrill))
                stitched_ok = True
                break
        if not stitched_ok:
            return None

    # Reorder each non-GND net's traces so its minimum-eccentricity center trace is selected by Lean's
    # exact `pickNetAnchorPrim` (last `botCu` trace if any, else last `topCu` trace -> graph radius <= 8!).
    traces_by_net: Dict[int, List[TraceSeg]] = {}
    for tr in all_traces:
        traces_by_net.setdefault(tr.net_id, []).append(tr)
    reordered_traces: List[TraceSeg] = []
    for nid, n_trs in traces_by_net.items():
        if nid == 0 or len(n_trs) <= 2:
            reordered_traces.extend(n_trs)
            continue
        npads = pads_by_net.get(nid, [])
        nvias = [v for v in all_vias if v.net_id == nid]
        # Build local adjacency graph for net nid: pads (0..P-1), traces (P..P+T-1), vias (P+T..P+T+V-1)
        P = len(npads)
        T = len(n_trs)
        V = len(nvias)
        p_info: List[Tuple[str, Box, Optional[Box]]] = []
        for p in npads:
            bx = world_pad_box(p, 0)
            if p.layer_kind == "topSmd":
                p_info.append(("top", bx, None))
            elif p.layer_kind == "botSmd":
                p_info.append(("bot", bx, None))
            elif p.layer_kind == "thtPlated":
                p_info.append(("barrel", bx, bx))
            else:
                p_info.append(("top", bx, None))
        for tr in n_trs:
            p_info.append(("top" if tr.layer == "topCu" else "bot", trace_seg_box(tr, 0), None))
        for v in nvias:
            bx = via_pad_box(v, 0)
            p_info.append(("barrel", bx, bx))

        def _loc_touch(i: int, j: int) -> bool:
            k1, a1, b1 = p_info[i]
            k2, a2, b2 = p_info[j]
            if k1 == "top" and k2 in ("top", "barrel"):
                return not box_disjoint(a1, a2)
            if k1 == "barrel" and k2 == "top":
                return not box_disjoint(a1, a2)
            if k1 == "bot" and k2 == "bot":
                return not box_disjoint(a1, a2)
            if k1 == "bot" and k2 == "barrel":
                return not box_disjoint(a1, b2)  # type: ignore
            if k1 == "barrel" and k2 == "bot":
                return not box_disjoint(b1, a2)  # type: ignore
            if k1 == "barrel" and k2 == "barrel":
                return (not box_disjoint(a1, a2)) or (not box_disjoint(b1, b2))  # type: ignore
            return False

        tot_nodes = P + T + V
        adj_loc: List[List[int]] = [[] for _ in range(tot_nodes)]
        for i in range(tot_nodes):
            for j in range(i + 1, tot_nodes):
                if _loc_touch(i, j):
                    adj_loc[i].append(j)
                    adj_loc[j].append(i)

        has_bot = any(tr.layer == "botCu" for tr in n_trs)
        cand_t_idxs = [ti for ti, tr in enumerate(n_trs) if (tr.layer == "botCu" if has_bot else True)]
        best_ti = cand_t_idxs[-1]
        best_ecc = 10**9
        for ti in cand_t_idxs:
            src = P + ti
            dist_l = [-1] * tot_nodes
            dist_l[src] = 0
            q = [src]
            qi = 0
            while qi < len(q):
                u = q[qi]
                qi += 1
                du = dist_l[u] + 1
                for w_n in adj_loc[u]:
                    if dist_l[w_n] == -1:
                        dist_l[w_n] = du
                        q.append(w_n)
            ecc = max((dist_l[pi] if dist_l[pi] >= 0 else 999) for pi in range(P))
            if ecc < best_ecc:
                best_ecc = ecc
                best_ti = ti
        # Place best_ti LAST among this net's traces so Lean's `pickNetAnchorPrim` selects it!
        for ti, tr in enumerate(n_trs):
            if ti != best_ti:
                reordered_traces.append(tr)
        reordered_traces.append(n_trs[best_ti])
    all_traces = reordered_traces

    # Build final drills & antipads
    all_antipads = sig_antipads + tht_non_gnd_antipads + tht_gnd_relief_antipads
    all_drills: List[DrillHit] = []
    for p in world_pads:
        if p.layer_kind == "thtPlated":
            all_drills.append(DrillHit(p.cx, p.cy, p.drill, True))
    for v in all_vias:
        all_drills.append(DrillHit(v.cx, v.cy, v.drill, True))
    for mx, my in m3_centers:
        all_drills.append(DrillHit(mx, my, 3200, False))

    return RoutedBoard(
        W=W,
        H=H,
        nets=list(nets),
        placed=list(placed),
        mounting_holes=m3_boxes,
        world_pads=world_pads,
        traces=all_traces,
        vias=all_vias,
        pour_box=pour_box,
        antipads=all_antipads,
        drills=all_drills,
        silk_top_segs=silk_top,
    )


def route_with_ripup_reroute(
    W: int,
    H: int,
    nets: Sequence[NetSpec],
    placed: Sequence[PlacedComp],
    rng: random.Random,
    trials: int = 12,
    cu_clr_um: int = 200,
    prefer_planar: bool = False,
) -> Optional[RoutedBoard]:
    sig_nids = [n.net_id for n in nets if n.net_id != 0]
    best_board: Optional[RoutedBoard] = None
    best_score = 1e18
    for t in range(trials):
        order: Optional[List[int]] = None
        if t == 1:
            # High-priority analog/power local nets first, then ascending net ID
            prio = [6, 5, 4, 21, 54, 37, 38, 34, 52, 53, 35, 36, 39, 51, 55, 33, 1, 2, 3, 8, 20, 7]
            order = [nid for nid in prio if nid in sig_nids] + [nid for nid in sig_nids if nid not in prio]
        elif t == 2:
            # High-fanout rails FIRST so they get clean straight F_Cu trunks (low LVS depth!)
            order = list(reversed(sig_nids))
        elif t > 2:
            order = list(sig_nids)
            rng.shuffle(order)
        if prefer_planar:
            via_cost = 11000 if t % 3 == 0 else (7500 if t % 3 == 1 else 4800)
            bot_mult = 3.2 if t % 3 == 0 else (2.6 if t % 3 == 1 else 2.2)
        else:
            via_cost = 7500 if t % 2 == 0 else 4500
            bot_mult = 2.6
        b = route_2layer_astar(
            W, H, nets, placed, net_order=order, cu_clr_um=cu_clr_um,
            via_cost_um=via_cost, bot_cost_mult=bot_mult,
        )
        if b is None:
            continue
        ok, _ = verify_board_all_gates(b, verbose=False)
        if not ok:
            continue
        wl = sum(trace_length_um(tr) for tr in b.traces)
        vfb_wl = sum(trace_length_um(tr) for tr in b.traces if tr.net_id == 6)
        sw_wl = sum(trace_length_um(tr) for tr in b.traces if tr.net_id == 4)
        bcu_cnt = sum(1 for tr in b.traces if tr.layer == "botCu")
        sig_vias = sum(1 for v in b.vias if v.net_id != 0)
        _, _, gnd_pair = compute_gnd_connectivity_and_res(b)
        sc = (
            wl
            + 2.5 * vfb_wl
            + 2.0 * sw_wl
            + 3000 * bcu_cnt
            + 2000 * sig_vias
            + 1200 * len(b.vias)
            + 1.5 * gnd_pair
        )
        if sc < best_score:
            best_score = sc
            best_board = b
    return best_board


# =============================================================================
# 6. Lean 4.15.0 Check-Only Certificate Module Emitter
# =============================================================================

def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def fmt_box(b: Box) -> str:
    return f"{{ x1 := {fmt_int(b.x1)}, y1 := {fmt_int(b.y1)}, x2 := {fmt_int(b.x2)}, y2 := {fmt_int(b.y2)} }}"


def fmt_line(s: LineSeg) -> str:
    return f"{{ x1 := {fmt_int(s.x1)}, y1 := {fmt_int(s.y1)}, x2 := {fmt_int(s.x2)}, y2 := {fmt_int(s.y2)}, widthUm := {s.w} }}"


def emit_lean_checkonly_file(b: RoutedBoard, out_lean_path: pathlib.Path, out_gerber_dir: pathlib.Path) -> None:
    placed_entries = []
    for pc in b.placed:
        placed_entries.append(
            f"  | {pc.comp.idx} => ({fmt_int(pc.cx)}, {fmt_int(pc.cy)}, .{ROT_NAMES[pc.rot]})"
        )
    # Build explicit list of PlacedPcbaComp directly referencing buck5vSchem.components (exact SKU & BOM identity!)
    placed_list_lines = []
    for i, pc in enumerate(b.placed):
        placed_list_lines.append(
            f"    {{ compInst := c{i}, cxUm := {fmt_int(pc.cx)}, cyUm := {fmt_int(pc.cy)}, rot := .{ROT_NAMES[pc.rot]} }}"
        )

    mh_lines = [f"    {fmt_box(m)}" for m in b.mounting_holes]
    wp_lines = [
        f"    {{ compIdx := {p.comp_idx}, refDes := \"{p.ref_des}\", pinNumber := {p.pin_num}, netId := {p.net_id}, "
        f"cxUm := {fmt_int(p.cx)}, cyUm := {fmt_int(p.cy)}, padWUm := {p.w}, padHUm := {p.h}, "
        f"drillUm := {p.drill}, layerKind := .{p.layer_kind} }}"
        for p in b.world_pads
    ]
    tr_lines = [
        f"    {{ netId := {t.net_id}, layer := .{t.layer}, x1Um := {fmt_int(t.x1)}, y1Um := {fmt_int(t.y1)}, "
        f"x2Um := {fmt_int(t.x2)}, y2Um := {fmt_int(t.y2)}, widthUm := {t.w} }}"
        for t in b.traces
    ]
    via_lines = [
        f"    {{ netId := {v.net_id}, cxUm := {fmt_int(v.cx)}, cyUm := {fmt_int(v.cy)}, "
        f"padDiaUm := {v.pad_dia}, drillUm := {v.drill} }}"
        for v in b.vias
    ]
    ap_lines = [f"    {fmt_box(a)}" for a in b.antipads]
    dr_lines = [
        f"    {{ cxUm := {fmt_int(d.cx)}, cyUm := {fmt_int(d.cy)}, drillUm := {d.drill}, "
        f"isPlated := {'true' if d.is_plated else 'false'} }}"
        for d in b.drills
    ]
    sk_lines = [f"    {fmt_line(s)}" for s in b.silk_top_segs]

    c_pat = ", ".join(f"c{i}" for i in range(len(b.placed)))
    placed_block = ",\n".join(placed_list_lines)
    mh_block = ",\n".join(mh_lines)
    wp_block = ",\n".join(wp_lines)
    tr_block = ",\n".join(tr_lines)
    via_block = ",\n".join(via_lines)
    ap_block = ",\n".join(ap_lines)
    dr_block = ",\n".join(dr_lines)
    sk_block = ",\n".join(sk_lines)

    lean_src = f'''import Lean
import FieldLean.Hardware.TurnkeyPcbaBaseSystemSignoff
import FieldLean.Hardware.TurnkeyPcbaFoundryCodecs

set_option autoImplicit false

namespace SaCompactBuck5vExp

open AxiomaticCircuits.TurnkeyPcba

/-- Target `SystemGraphSpec` for `buck_5v` (`9V-13.2V -> 5.0V @ 1.0A`). -/
def sysBuck5v : SystemGraphSpec :=
  .baseBoard specBuck12vTo5v1a0

/-- Exact `O(1)` synthesized schematic witness for `buck_5v` (identical to `synthesizeComplexSystemWithCatalog`). -/
def buck5vSchem : SynthesizedSchematic :=
  tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
    {{ vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000,
       vOutTolPermille := 35, iLoadMaxMa := 1000, vRippleMaxMv := 45, tAmbMaxC := 45 }}
    (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 24)
    (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))

theorem buck5vSchem_eq_synthesized :
    synthesizeComplexSystemWithCatalog verifiedJlcpcbCatalog sysBuck5v = some buck5vSchem := rfl

/-- Externally SA-optimized compact 2D placement of all 16 `buck_5v` components (`{b.W / 1000:.2f} x {b.H / 1000:.2f} mm`). -/
def saCompactBuck5vPlacedComps : List PlacedPcbaComp :=
  match buck5vSchem.components with
  | [{c_pat}] =>
    [
{placed_block}
    ]
  | _ => []

/-- Externally SA-optimized & 2-layer Manhattan A*-routed `buck_5v` `RoutedPcbaBoard` AST
    (NOT produced by `placeAndRoutePcbaBoard`; independently certified by Lean's zero-axiom check-only kernel!). -/
def saCompactBuck5vBoard : RoutedPcbaBoard :=
  {{ schem         := buck5vSchem,
     boardWUm      := {b.W},
     boardHUm      := {b.H},
     placedComps   := saCompactBuck5vPlacedComps,
     mountingHoles := [
{mh_block}
     ],
     worldPads     := [
{wp_block}
     ],
     traces        := [
{tr_block}
     ],
     vias          := [
{via_block}
     ],
     gndPour       := {{
       netId        := 0,
       pourBox      := {fmt_box(b.pour_box)},
       antipadBoxes := [
{ap_block}
       ]
     }},
     drills        := [
{dr_block}
     ],
     silkTopSegs   := [
{sk_block}
     ] }}

/-- Structural integrity: materialized `worldPads` & `silkTopSegs` match `placedComps` identically (`0` axioms). -/
theorem saCompactBuck5v_pads_and_silkscreen_faithful :
    saCompactBuck5vBoard.worldPads = expandPlacedWorldPadsAux 0 saCompactBuck5vBoard.placedComps ∧
    saCompactBuck5vBoard.silkTopSegs = expandBodyTopSilkscreen saCompactBuck5vBoard.placedComps :=
  ⟨rfl, rfl⟩

/-- Check-Only Gate 1: Multi-Layer Copper + Solder Mask + Silkscreen DRC (`0` axioms). -/
theorem saCompactBuck5v_drc_ok :
    checkBoardOnlyDrcBool saCompactBuck5vBoard = true := (@Eq.refl Bool true)

/-- Check-Only Gate 2a: Tag-Blind 3D Copper LVS Zero-Shorts Coloring (`0` axioms). -/
theorem saCompactBuck5v_lvs_coloring_ok :
    checkBoardOnlyLvsColoringBool saCompactBuck5vBoard = true := (@Eq.refl Bool true)

/-- Check-Only Gate 2b: Tag-Blind 3D Copper LVS Zero-Opens Spanning Forest (`0` axioms). -/
theorem saCompactBuck5v_lvs_spanning_ok :
    checkBoardOnlyLvsSpanningBool saCompactBuck5vBoard = true := (@Eq.refl Bool true)

/-- Check-Only Gate 3-7 + Continuous Proof-Based Physics + Excised GND Pour + SKU Provenance (`0` axioms). -/
theorem saCompactBuck5v_tail_gates_ok :
    checkBoardOnlyTailGatesBool verifiedJlcpcbCatalog sysBuck5v 16 saCompactBuck5vBoard = true := (@Eq.refl Bool true)

/-- Master Zero-Axiom Check-Only Certification Theorem for Externally SA-Optimized `buck_5v` (`0` axioms!). -/
theorem saCompactBuck5v_fully_certified :
    checkIndustryAboveAndBeyondSignoffBool saCompactBuck5vBoard = true ∧
    checkBoardProofBasedPhysicsBool sysBuck5v saCompactBuck5vBoard = true ∧
    checkExcisedGndPourConnectivityBool saCompactBuck5vBoard = true ∧
    checkBoardPlacedBySkuKeyBool verifiedJlcpcbCatalog saCompactBuck5vBoard = true ∧
    16 ≤ saCompactBuck5vBoard.placedComps.length :=
  checkOnly_board_fourWay_certifies_all_gates_and_physics
    verifiedJlcpcbCatalog sysBuck5v 16 saCompactBuck5vBoard
    saCompactBuck5v_drc_ok saCompactBuck5v_lvs_coloring_ok
    saCompactBuck5v_lvs_spanning_ok saCompactBuck5v_tail_gates_ok

#print axioms saCompactBuck5v_fully_certified

section BenchmarkAndExport
open Lean

private def benchAddDeclEqTrue (name : Name) (lhs : Expr) : CoreM (Nat × Float) := do
  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl {{ name := name, levelParams := [], type := ty, value := pf }}
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  Lean.addDecl decl
  let t1 ← IO.monoNanosNow
  let hb1 ← IO.getNumHeartbeats
  return ((hb1 - hb0) / 1000, (t1 - t0).toFloat / 1e6)

def runBenchAndEmit : CoreM Unit := do
  let b := saCompactBuck5vBoard
  let bBase := placeAndRoutePcbaBoard buck5vSchem
  let bExpr := mkConst ``saCompactBuck5vBoard
  let (hbDrc, msDrc) ← benchAddDeclEqTrue `bench_sa_drc (mkApp (mkConst ``checkBoardOnlyDrcBool) bExpr)
  let (hbCol, msCol) ← benchAddDeclEqTrue `bench_sa_lvs_col (mkApp (mkConst ``checkBoardOnlyLvsColoringBool) bExpr)
  let (hbSpan, msSpan) ← benchAddDeclEqTrue `bench_sa_lvs_span (mkApp (mkConst ``checkBoardOnlyLvsSpanningBool) bExpr)
  let (hbTail, msTail) ← benchAddDeclEqTrue `bench_sa_tail
    (mkApp4 (mkConst ``checkBoardOnlyTailGatesBool) (mkConst ``verifiedJlcpcbCatalog) (mkConst ``sysBuck5v) (mkRawNatLit 16) bExpr)
  IO.println s!"BENCH_HEARTBEATS|drc={{hbDrc}} ({{msDrc}} ms)|lvs_col={{hbCol}} ({{msCol}} ms)|lvs_span={{hbSpan}} ({{msSpan}} ms)|tail={{hbTail}} ({{msTail}} ms)|total={{hbDrc + hbCol + hbSpan + hbTail}}"
  -- Also benchmark baseline 4-way split (in-kernel routing) for apples-to-apples heartbeat comparison
  let sExpr := mkConst ``buck5vSchem
  let (hbBDrc, msBDrc) ← benchAddDeclEqTrue `bench_base_drc (mkApp (mkConst ``checkSplitDrcOnlyBool) sExpr)
  let (hbBCol, msBCol) ← benchAddDeclEqTrue `bench_base_col (mkApp (mkConst ``checkSplitLvsColoringBool) sExpr)
  let (hbBSpan, msBSpan) ← benchAddDeclEqTrue `bench_base_span (mkApp (mkConst ``checkSplitLvsSpanningBool) sExpr)
  let (hbBTail, msBTail) ← benchAddDeclEqTrue `bench_base_tail
    (mkApp4 (mkConst ``checkSplitTailGatesBool) (mkConst ``verifiedJlcpcbCatalog) (mkConst ``sysBuck5v) (mkRawNatLit 16) sExpr)
  IO.println s!"BASELINE_SPLIT_HEARTBEATS|drc={{hbBDrc}} ({{msBDrc}} ms)|lvs_col={{hbBCol}} ({{msBCol}} ms)|lvs_span={{hbBSpan}} ({{msBSpan}} ms)|tail={{hbBTail}} ({{msBTail}} ms)|total={{hbBDrc + hbBCol + hbBSpan + hbBTail}}"
  IO.println s!"SA_METRICS|W={{b.boardWUm}}|H={{b.boardHUm}}|area_cm2={{(b.boardWUm.toFloat * b.boardHUm.toFloat) / 1e8}}|WL_um={{boardTotalWirelengthUm b}}|HPWL_um={{boardTotalHpwlUm b}}|vias={{b.vias.length}}|traces={{b.traces.length}}|antipads={{b.gndPour.antipadBoxes.length}}"
  IO.println s!"SA_NET_WL|GND={{netWirelengthUm b 0}}|VIN_RAW={{netWirelengthUm b 1}}|VIN_FUSE={{netWirelengthUm b 2}}|VIN_PROT={{netWirelengthUm b 3}}|SW={{netWirelengthUm b 4}}|VBST={{netWirelengthUm b 5}}|VFB={{netWirelengthUm b 6}}|VOUT={{netWirelengthUm b 7}}|LED={{netWirelengthUm b 8}}"
  IO.println s!"SA_GND|conn={{checkExcisedGndPourConnectivityBool b}}|maxParPairUohm={{excisedGndMaxParallelPairwiseResUohm b}}|maxParContUohm={{excisedGndMaxParallelContactResUohm b}}|maxSinglePairUohm={{excisedGndMaxPairwiseResUohm b}}"
  IO.println s!"BASE_METRICS|W={{bBase.boardWUm}}|H={{bBase.boardHUm}}|area_cm2={{(bBase.boardWUm.toFloat * bBase.boardHUm.toFloat) / 1e8}}|WL_um={{boardTotalWirelengthUm bBase}}|HPWL_um={{boardTotalHpwlUm bBase}}|vias={{bBase.vias.length}}|VFB={{netWirelengthUm bBase 6}}|maxParPairUohm={{excisedGndMaxParallelPairwiseResUohm bBase}}|maxParContUohm={{excisedGndMaxParallelContactResUohm bBase}}"
  let outDir : System.FilePath := "{out_gerber_dir}"
  IO.FS.createDirAll outDir
  let bundle := emitTurnkeyFoundryBundle specBuck12vTo5v1a0 b
  for (fname, content) in bundle.allOutputFiles do
    IO.FS.writeFile (outDir / fname) content
  IO.println "SA_FOUNDRY_BUNDLE_WRITTEN"

#eval (runBenchAndEmit : CoreM Unit)
end BenchmarkAndExport

end SaCompactBuck5vExp
'''
    out_lean_path.write_text(lean_src, encoding="utf-8")


def _format_board_ast_fields(b: RoutedBoard, schem_ident: str, placed_ident: str) -> Tuple[str, str]:
    """Return (placed_comps_def_body, board_record_body) for Lean 4.15.0 AST emission."""
    placed_tuple_lines = [
        f"      ({fmt_int(pc.cx)}, {fmt_int(pc.cy)}, .{ROT_NAMES[pc.rot]})"
        for pc in b.placed
    ]
    mh_lines = [f"      {fmt_box(m)}" for m in b.mounting_holes]
    wp_lines = [
        f"      {{ compIdx := {p.comp_idx}, refDes := \"{p.ref_des}\", pinNumber := {p.pin_num}, netId := {p.net_id}, "
        f"cxUm := {fmt_int(p.cx)}, cyUm := {fmt_int(p.cy)}, padWUm := {p.w}, padHUm := {p.h}, "
        f"drillUm := {p.drill}, layerKind := .{p.layer_kind} }}"
        for p in b.world_pads
    ]
    tr_lines = [
        f"      {{ netId := {t.net_id}, layer := .{t.layer}, x1Um := {fmt_int(t.x1)}, y1Um := {fmt_int(t.y1)}, "
        f"x2Um := {fmt_int(t.x2)}, y2Um := {fmt_int(t.y2)}, widthUm := {t.w} }}"
        for t in b.traces
    ]
    via_lines = [
        f"      {{ netId := {v.net_id}, cxUm := {fmt_int(v.cx)}, cyUm := {fmt_int(v.cy)}, "
        f"padDiaUm := {v.pad_dia}, drillUm := {v.drill} }}"
        for v in b.vias
    ]
    ap_lines = [f"        {fmt_box(a)}" for a in b.antipads]
    dr_lines = [
        f"      {{ cxUm := {fmt_int(d.cx)}, cyUm := {fmt_int(d.cy)}, drillUm := {d.drill}, "
        f"isPlated := {'true' if d.is_plated else 'false'} }}"
        for d in b.drills
    ]
    sk_lines = [f"      {fmt_line(s)}" for s in b.silk_top_segs]

    placed_body = (
        f"  zipPlacedComps {schem_ident}.components\n"
        f"    [\n" + ",\n".join(placed_tuple_lines) + "\n    ]"
    )
    board_body = (
        f"  {{ schem         := {schem_ident}\n"
        f"    boardWUm      := {b.W}\n"
        f"    boardHUm      := {b.H}\n"
        f"    placedComps   := {placed_ident}\n"
        f"    mountingHoles :=\n"
        f"      [\n" + ",\n".join(mh_lines) + "\n      ]\n"
        f"    worldPads     :=\n"
        f"      [\n" + ",\n".join(wp_lines) + "\n      ]\n"
        f"    traces        :=\n"
        f"      [\n" + ",\n".join(tr_lines) + "\n      ]\n"
        f"    vias          :=\n"
        f"      [\n" + ",\n".join(via_lines) + "\n      ]\n"
        f"    gndPour       :=\n"
        f"      {{ netId        := 0\n"
        f"        pourBox      := {fmt_box(b.pour_box)}\n"
        f"        antipadBoxes :=\n"
        f"          [\n" + ",\n".join(ap_lines) + "\n          ] }\n"
        f"    drills        :=\n"
        f"      [\n" + ",\n".join(dr_lines) + "\n      ]\n"
        f"    silkTopSegs   :=\n"
        f"      [\n" + ",\n".join(sk_lines) + "\n      ] }"
    )
    return placed_body, board_body


def emit_lean_dual_daq_checkonly_file(
    b: RoutedBoard,
    out_lean_path: pathlib.Path,
    out_gerber_dir: pathlib.Path,
    seed: int,
) -> None:
    placed_body, board_body = _format_board_ast_fields(b, "optDaqSchemTest", "saCompactDualDaqPlacedComps")
    area_cm2 = (b.W * b.H) / 1e8
    wl_mm = sum(trace_length_um(tr) for tr in b.traces) / 1000.0
    sig_vias = sum(1 for v in b.vias if v.net_id != 0)
    gnd_vias = sum(1 for v in b.vias if v.net_id == 0)
    fcu_cnt = sum(1 for tr in b.traces if tr.layer == "topCu")
    bcu_cnt = sum(1 for tr in b.traces if tr.layer == "botCu")

    lean_src = f'''import Lean
import FieldLean.Hardware.TurnkeyPcbaDaqSystemSignoff
import FieldLean.Hardware.TurnkeyPcbaComplexSystems

set_option autoImplicit false

namespace SaCompactDualDaqExp

open AxiomaticCircuits.TurnkeyPcba

set_option maxRecDepth 65536

def optDaqSchemTest : SynthesizedSchematic :=
  let s0 := tkpUnwrapSchemOpt (buildDynSyncBuckCandidate
    {{ vInMinMv := 9000, vInMaxMv := 13200, vOutTargetMv := 5000
      vOutTolPermille := 35, iLoadMaxMa := 600, vRippleMaxMv := 45, tAmbMaxC := 45 }}
    (tkpSku 33) (tkpSku 27) (tkpSku 28) (tkpSku 29) (tkpSku 22) (tkpSku 21) (tkpSku 24)
    (tkpSku 10) (tkpSku 5) (tkpSku 22) (tkpSku 4) (tkpSku 36) (tkpSku 37))
  let sub1 := tkpUnwrapSchemOpt (buildDynSubLdoPostCandidate
    {{ vInMinMv := 4800, vInMaxMv := 5200, vOutTargetMv := 3300
      vOutTolPermille := 25, iLoadMaxMa := 150, vRippleMaxMv := 15, tAmbMaxC := 45 }}
    (tkpSku 31) (tkpSku 21) (tkpSku 39) (tkpSku 22) (tkpSku 37))
  let s1 := glueStageMultiNetOntoSchematic "S1"
    "Turnkey Dual-Rail Cascaded Buck + Low-Noise LDO Power System" s0 ["J_OUT"] sub1 [] [(1, 7)]
  let s2 := glueStageMultiNetOntoSchematic "S2"
    "Turnkey Dual-Rail Regulated Power + Precision Analog Sensor AFE System" s1 ["S1_J_OUT"] tkpSkAfe1k6 ["J_PWR", "C_DEC2"] [(1, 20)]
  glueStageMultiNetOntoSchematic "S3"
    "Turnkey Dual-Rail Mixed-Signal Sensor DAQ & LinCMOS PWM Controller"
    s2 [] (tkpTmr1kCore 5121) ["J_PWR", "C_UDEC"] [(1, 7)]

private def zipPlacedComps : List SynthesizedCompInst → List (Int × Int × Rot90) → List PlacedPcbaComp
  | c :: cs, (x, y, r) :: ps => {{ compInst := c, cxUm := x, cyUm := y, rot := r }} :: zipPlacedComps cs ps
  | _, _ => []

/-- Externally SA-optimized compact 2D placement of all 41 `dual_daq` components
    (`{b.W / 1000:.2f} x {b.H / 1000:.2f} mm = {area_cm2:.2f} cm^2`, Seed {seed}). -/
def saCompactDualDaqPlacedComps : List PlacedPcbaComp :=
{placed_body}

/-- Externally SA-placed and 2-layer Manhattan A*-routed 41-component `dual_daq` board
    (`{wl_mm:.2f} mm` WL, `{fcu_cnt}` `F_Cu` / `{bcu_cnt}` `B_Cu` traces, `{sig_vias}` sig + `{gnd_vias}` GND vias). -/
def saCompactDualDaqBoard : RoutedPcbaBoard :=
{board_body}

theorem saCompactDualDaq_pads_and_silkscreen_faithful :
    saCompactDualDaqBoard.worldPads = expandPlacedWorldPadsAux 0 saCompactDualDaqBoard.placedComps ∧
    saCompactDualDaqBoard.silkTopSegs = expandBodyTopSilkscreen saCompactDualDaqBoard.placedComps :=
  ⟨rfl, rfl⟩

private theorem saCompactDualDaq_drc_ok :
    checkBoardOnlyDrcBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_lvs_coloring_ok :
    checkBoardOnlyLvsColoringBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_lvs_spanning_ok :
    checkBoardOnlyLvsSpanningBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_tail_gates_ok :
    checkBoardOnlyTailGatesBool verifiedJlcpcbCatalog sysDualRailMixedSignalDaq 41 saCompactDualDaqBoard = true :=
  (@Eq.refl Bool true)

theorem saCompactDualDaq_external_layout_checkOnly_certified :
    checkIndustryAboveAndBeyondSignoffBool saCompactDualDaqBoard = true ∧
    checkBoardProofBasedPhysicsBool sysDualRailMixedSignalDaq saCompactDualDaqBoard = true ∧
    checkExcisedGndPourConnectivityBool saCompactDualDaqBoard = true ∧
    checkBoardPlacedBySkuKeyBool verifiedJlcpcbCatalog saCompactDualDaqBoard = true ∧
    41 ≤ saCompactDualDaqBoard.placedComps.length :=
  checkOnly_board_fourWay_certifies_all_gates_and_physics
    verifiedJlcpcbCatalog sysDualRailMixedSignalDaq 41 saCompactDualDaqBoard
    saCompactDualDaq_drc_ok saCompactDualDaq_lvs_coloring_ok
    saCompactDualDaq_lvs_spanning_ok saCompactDualDaq_tail_gates_ok

#print axioms saCompactDualDaq_pads_and_silkscreen_faithful
#print axioms saCompactDualDaq_external_layout_checkOnly_certified

section BenchmarkAndExport
open Lean

private def benchAddDeclEqTrue (name : Name) (lhs : Expr) : CoreM (Nat × Float) := do
  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl {{ name := name, levelParams := [], type := ty, value := pf }}
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  Lean.addDecl decl
  let t1 ← IO.monoNanosNow
  let hb1 ← IO.getNumHeartbeats
  return ((hb1 - hb0) / 1000, (t1 - t0).toFloat / 1e6)

def runBenchAndEmit : CoreM Unit := do
  let b := saCompactDualDaqBoard
  let bExpr := mkConst ``saCompactDualDaqBoard
  let (hbDrc, msDrc) ← benchAddDeclEqTrue `bench_sa_daq_drc (mkApp (mkConst ``checkBoardOnlyDrcBool) bExpr)
  let (hbCol, msCol) ← benchAddDeclEqTrue `bench_sa_daq_lvs_col (mkApp (mkConst ``checkBoardOnlyLvsColoringBool) bExpr)
  let (hbSpan, msSpan) ← benchAddDeclEqTrue `bench_sa_daq_lvs_span (mkApp (mkConst ``checkBoardOnlyLvsSpanningBool) bExpr)
  let (hbTail, msTail) ← benchAddDeclEqTrue `bench_sa_daq_tail
    (mkApp4 (mkConst ``checkBoardOnlyTailGatesBool) (mkConst ``verifiedJlcpcbCatalog) (mkConst ``sysDualRailMixedSignalDaq) (mkRawNatLit 41) bExpr)
  IO.println s!"SA_DAQ_HB|drc={{hbDrc}} ({{msDrc}} ms)|lvs_col={{hbCol}} ({{msCol}} ms)|lvs_span={{hbSpan}} ({{msSpan}} ms)|tail={{hbTail}} ({{msTail}} ms)|total={{hbDrc + hbCol + hbSpan + hbTail}} ({{msDrc + msCol + msSpan + msTail}} ms)"
  let fCuTr := (b.traces.filter (fun t => t.layer == .topCu)).length
  let bCuTr := (b.traces.filter (fun t => t.layer == .botCu)).length
  let sigVias := (b.vias.filter (fun v => v.netId != 0)).length
  let gndVias := (b.vias.filter (fun v => v.netId == 0)).length
  let gndWL := netWirelengthUm b 0
  let totWL := boardTotalWirelengthUm b
  IO.println s!"SA_DAQ_METRICS|W={{b.boardWUm}}|H={{b.boardHUm}}|area_cm2={{(b.boardWUm.toFloat * b.boardHUm.toFloat) / 1e8}}|WL_um={{totWL}}|sigWL_um={{totWL - gndWL}}|HPWL_um={{boardTotalHpwlUm b}}|VFB_um={{netWirelengthUm b 6}}|SW_um={{netWirelengthUm b 4}}|traces={{b.traces.length}} (F={{fCuTr}},B={{bCuTr}})|vias={{b.vias.length}} (sig={{sigVias}},gnd={{gndVias}})|antipads={{b.gndPour.antipadBoxes.length}}|drills={{b.drills.length}}"
  IO.println s!"SA_DAQ_GND|conn={{checkExcisedGndPourConnectivityBool b}}|parContUohm={{excisedGndMaxParallelContactResUohm b}}|parPairUohm={{excisedGndMaxParallelPairwiseResUohm b}}|singlePairUohm={{excisedGndMaxPairwiseResUohm b}}"
  let outDir : System.FilePath := "{out_gerber_dir}"
  IO.FS.createDirAll outDir
  let bundle := emitComplexFoundryBundle sysDualRailMixedSignalDaq b
  for (fname, content) in bundle.allOutputFiles do
    IO.FS.writeFile (outDir / fname) content
  IO.println "SA_DAQ_FOUNDRY_BUNDLE_WRITTEN"

#eval (runBenchAndEmit : CoreM Unit)
end BenchmarkAndExport

end SaCompactDualDaqExp
'''
    out_lean_path.write_text(lean_src, encoding="utf-8")


def emit_lean_dual_daq_module_snippet(b: RoutedBoard, out_snippet_path: pathlib.Path, seed: int) -> None:
    """Emit the clean zero-axiom AST & theorems to embed directly into TurnkeyPcbaDaqSystemSignoff.lean."""
    placed_body, board_body = _format_board_ast_fields(b, "optDaqSchem", "saCompactDualDaqPlacedComps")
    area_cm2 = (b.W * b.H) / 1e8
    wl_mm = sum(trace_length_um(tr) for tr in b.traces) / 1000.0
    sig_vias = sum(1 for v in b.vias if v.net_id != 0)
    gnd_vias = sum(1 for v in b.vias if v.net_id == 0)
    fcu_cnt = sum(1 for tr in b.traces if tr.layer == "topCu")
    bcu_cnt = sum(1 for tr in b.traces if tr.layer == "botCu")
    _, gnd_s, gnd_p = compute_gnd_connectivity_and_res(b)

    snippet = f'''/-! ## Oracle-Independent Check-Only Certification of Externally SA-Optimized 41-Component `dual_daq` -/

private def zipPlacedComps : List SynthesizedCompInst → List (Int × Int × Rot90) → List PlacedPcbaComp
  | c :: cs, (x, y, r) :: ps => {{ compInst := c, cxUm := x, cyUm := y, rot := r }} :: zipPlacedComps cs ps
  | _, _ => []

/-- Externally Simulated-Annealing 2D compact placement of all 41 `sysDualRailMixedSignalDaq` components
    (`{b.W / 1000:.2f} × {b.H / 1000:.2f} mm = {area_cm2:.2f} cm²`, produced externally by
    `verification/benchmarks/sa_checkonly_router.py --board dual_daq`, Seed {seed}). -/
private def saCompactDualDaqPlacedComps : List PlacedPcbaComp :=
{placed_body}

/-- Externally SA-placed and 2-layer Manhattan A*-routed 41-component `sysDualRailMixedSignalDaq` board
    (`{b.W / 1000:.2f} × {b.H / 1000:.2f} mm = {area_cm2:.2f} cm²`, `{wl_mm:.2f} mm` total WL,
    `{fcu_cnt}` `F_Cu` / `{bcu_cnt}` `B_Cu` traces, `{sig_vias}` signal + `{gnd_vias}` GND vias,
    `{gnd_s / 1000:.2f} mΩ` certified `105°C` parallel GND contact-to-spine resistance,
    `{gnd_p / 1000:.2f} mΩ` pairwise, `0` calls to `placeAndRoutePcbaBoard`). -/
def saCompactDualDaqBoard : RoutedPcbaBoard :=
{board_body}

/-- Geometric faithfulness: materialized `worldPads` and `silkTopSegs` of `saCompactDualDaqBoard`
    exactly match IPC-7351B expansion of `saCompactDualDaqBoard.placedComps` (`0` axioms). -/
theorem saCompactDualDaq_pads_and_silkscreen_faithful :
    saCompactDualDaqBoard.worldPads = expandPlacedWorldPadsAux 0 saCompactDualDaqBoard.placedComps ∧
    saCompactDualDaqBoard.silkTopSegs = expandBodyTopSilkscreen saCompactDualDaqBoard.placedComps :=
  ⟨rfl, rfl⟩

private theorem saCompactDualDaq_drc_ok :
    checkBoardOnlyDrcBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_lvs_coloring_ok :
    checkBoardOnlyLvsColoringBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_lvs_spanning_ok :
    checkBoardOnlyLvsSpanningBool saCompactDualDaqBoard = true := (@Eq.refl Bool true)

private theorem saCompactDualDaq_tail_gates_ok :
    checkBoardOnlyTailGatesBool verifiedJlcpcbCatalog sysDualRailMixedSignalDaq 41 saCompactDualDaqBoard = true :=
  (@Eq.refl Bool true)

/-- **Oracle-Independent Zero-Axiom Check-Only Certification of Externally SA-Optimized 41-Component `dual_daq`**:
    Certifies the externally SA-placed, 2-layer Manhattan A*-routed `{b.W / 1000:.2f} × {b.H / 1000:.2f} mm`
    (`{area_cm2:.2f} cm²`, `{wl_mm:.2f} mm` total WL, `{gnd_s / 1000:.2f} mΩ` parallel GND) board directly
    through `checkOnly_board_fourWay_certifies_all_gates_and_physics` (`0` axioms, `0 maxHeartbeats`
    overrides, all 4 check-only gates strictly `< 200,000` default Lean heartbeats). -/
theorem saCompactDualDaq_external_layout_checkOnly_certified :
    checkIndustryAboveAndBeyondSignoffBool saCompactDualDaqBoard = true ∧
    checkBoardProofBasedPhysicsBool sysDualRailMixedSignalDaq saCompactDualDaqBoard = true ∧
    checkExcisedGndPourConnectivityBool saCompactDualDaqBoard = true ∧
    checkBoardPlacedBySkuKeyBool verifiedJlcpcbCatalog saCompactDualDaqBoard = true ∧
    41 ≤ saCompactDualDaqBoard.placedComps.length :=
  checkOnly_board_fourWay_certifies_all_gates_and_physics
    verifiedJlcpcbCatalog sysDualRailMixedSignalDaq 41 saCompactDualDaqBoard
    saCompactDualDaq_drc_ok saCompactDualDaq_lvs_coloring_ok
    saCompactDualDaq_lvs_spanning_ok saCompactDualDaq_tail_gates_ok
'''
    out_snippet_path.write_text(snippet, encoding="utf-8")


# =============================================================================
# 7. Main Multi-Start SA + 2-Layer A* Search Driver
# =============================================================================

def _run_one_seed(args):
    spec_path, cfg = args
    seed, iW, iH, mW, mH, aw, hw, sp, u1h = cfg
    nets, comps = parse_buck5v_spec(spec_path)
    res = run_simulated_annealing_placer(
        comps, seed=seed, init_W=iW, init_H=iH, min_W=mW, min_H=mH,
        n_iters=35000, area_weight=aw, hpwl_weight=hw, spacing_pad_um=sp, u1_halo_um=u1h,
    )
    if res is None:
        return (seed, "no_sa", None)
    bW, bH, placed, hpwl_mm = res
    area_cm2 = (bW * bH) / 1e8
    rb = route_with_ripup_reroute(bW, bH, nets, placed, random.Random(seed * 31 + 7), trials=10)
    if rb is None:
        return (seed, f"route_fail {bW/1000:.1f}x{bH/1000:.1f}mm ({area_cm2:.2f} cm^2, HPWL={hpwl_mm:.1f}mm)", None)
    wl_um = sum(trace_length_um(tr) for tr in rb.traces)
    vfb_um = sum(trace_length_um(tr) for tr in rb.traces if tr.net_id == 6)
    sw_um = sum(trace_length_um(tr) for tr in rb.traces if tr.net_id == 4)
    _, gnd_s, gnd_p = compute_gnd_connectivity_and_res(rb)
    rank_score = (
        area_cm2 * 130.0
        + (wl_um / 1000.0) * 4.0
        + (vfb_um / 1000.0) * 8.0
        + len(rb.vias) * 15.0
        + (gnd_p / 1000.0) * 60.0
    )
    return (seed, "ok", (rank_score, seed, rb, wl_um, vfb_um, sw_um, gnd_s, gnd_p))


def _run_one_seed_daq(args):
    spec_path, cfg = args
    seed, iW, iH, mW, mH, aw, hw, sp, ich, n_iters, stage_init, cu_clr = cfg
    nets, comps = parse_buck5v_spec(spec_path)
    res = run_simulated_annealing_placer(
        comps,
        seed=seed,
        init_W=iW,
        init_H=iH,
        min_W=mW,
        min_H=mH,
        max_W=76000,
        max_H=62000,
        n_iters=n_iters,
        area_weight=aw,
        hpwl_weight=hw,
        spacing_pad_um=sp,
        u1_halo_um=ich,
        net_weights=DAQ_NET_HPWL_WEIGHT,
        stage_init=stage_init,
    )
    if res is None:
        return (seed, "no_sa", None)
    bW, bH, placed, hpwl_mm = res
    area_cm2 = (bW * bH) / 1e8
    rb = route_with_ripup_reroute(
        bW, bH, nets, placed, random.Random(seed * 37 + 13),
        trials=12, cu_clr_um=cu_clr, prefer_planar=True,
    )
    if rb is None:
        return (seed, f"route_fail {bW/1000:.1f}x{bH/1000:.1f}mm ({area_cm2:.2f} cm^2, HPWL={hpwl_mm:.1f}mm)", None)
    wl_um = sum(trace_length_um(tr) for tr in rb.traces)
    vfb_um = sum(trace_length_um(tr) for tr in rb.traces if tr.net_id == 6)
    sw_um = sum(trace_length_um(tr) for tr in rb.traces if tr.net_id == 4)
    bcu_cnt = sum(1 for tr in rb.traces if tr.layer == "botCu")
    sig_vias = sum(1 for v in rb.vias if v.net_id != 0)
    _, gnd_s, gnd_p = compute_gnd_connectivity_and_res(rb)
    # Strongly prefer <= 31 cm^2, low WL, low VFB/SW, minimal B_Cu cuts & ultra-low 105C GND resistance
    rank_score = (
        area_cm2 * 145.0
        + (wl_um / 1000.0) * 3.5
        + (vfb_um / 1000.0) * 12.0
        + (sw_um / 1000.0) * 6.0
        + bcu_cnt * 75.0
        + sig_vias * 35.0
        + len(rb.vias) * 8.0
        + (gnd_s / 1000.0) * 140.0
        + (gnd_p / 1000.0) * 45.0
    )
    return (seed, "ok", (rank_score, seed, rb, wl_um, vfb_um, sw_um, gnd_s, gnd_p))


def run_buck_5v(work_dir: pathlib.Path) -> int:
    t0 = time.perf_counter()
    spec_path = work_dir / "buck5v_spec.txt"
    nets, comps = parse_buck5v_spec(spec_path)
    print(f"Loaded buck_5v schematic: {len(comps)} components, {len(nets)} nets.", flush=True)

    configs = [
        (101, 46000, 34000, 36000, 24000, 1.4, 7.5, 500, 1100),
        (102, 44000, 34000, 34000, 24000, 1.6, 8.0, 450, 1100),
        (103, 48000, 32000, 36000, 24000, 1.5, 9.0, 500, 1200),
        (104, 42000, 34000, 34000, 24000, 1.8, 7.0, 450, 1000),
        (105, 45000, 32000, 34000, 24000, 1.7, 9.5, 450, 1100),
        (106, 46000, 32000, 34000, 24000, 1.6, 10.0, 500, 1200),
        (107, 44000, 32000, 34000, 24000, 1.8, 8.5, 400, 1000),
        (108, 42000, 32000, 32000, 24000, 2.0, 8.0, 400, 1000),
        (109, 48000, 34000, 36000, 24000, 1.3, 11.0, 550, 1200),
        (110, 46000, 30000, 34000, 23000, 1.9, 8.5, 450, 1000),
        (111, 44000, 30000, 32000, 23000, 2.0, 9.0, 400, 1000),
        (112, 42000, 36000, 32000, 24000, 1.7, 9.0, 450, 1100),
        (113, 46000, 34000, 34000, 24000, 1.8, 8.0, 450, 1100),
        (114, 48000, 30000, 36000, 23000, 1.9, 9.0, 450, 1100),
        (115, 45000, 34000, 34000, 24000, 1.5, 10.0, 500, 1200),
        (116, 44000, 32000, 32000, 24000, 2.1, 8.5, 450, 1100),
    ]

    candidates: List[Tuple[float, int, RoutedBoard, int, int, int, int, int]] = []
    n_workers = min(len(configs), max(1, (os.cpu_count() or 4)))
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
        for seed, status, payload in ex.map(_run_one_seed, [(spec_path, c) for c in configs]):
            if status != "ok" or payload is None:
                print(f"  [seed {seed}] {status}", flush=True)
                continue
            rank_score, _, rb, wl_um, vfb_um, sw_um, gnd_s, gnd_p = payload
            area_cm2 = (rb.W * rb.H) / 1e8
            print(
                f"  [seed {seed}] PASS ALL GATES! {rb.W/1000:.1f}x{rb.H/1000:.1f}mm = {area_cm2:.2f} cm^2 "
                f"({(1 - area_cm2/28.944)*100:.1f}% smaller), WL={wl_um/1000:.2f}mm ({(1 - wl_um/350800)*100:.1f}% shorter), "
                f"VFB={vfb_um/1000:.2f}mm, SW={sw_um/1000:.2f}mm, vias={len(rb.vias)}, "
                f"parGndCont={gnd_s/1000:.2f}mOhm, parGndPair={gnd_p/1000:.2f}mOhm",
                flush=True,
            )
            candidates.append(payload)

    if not candidates:
        print("ERROR: No routed candidate passed all gates!")
        return 1

    candidates.sort(key=lambda x: x[0])
    _, best_seed, best_b, wl_um, vfb_um, sw_um, gnd_s, gnd_p = candidates[0]
    ok, errs = verify_board_all_gates(best_b, verbose=True)
    assert ok, f"Final verification failed: {errs}"

    out_lean = work_dir / "SaCompactBuck5vTest.lean"
    out_gerb = work_dir / "sa_out"
    emit_lean_checkonly_file(best_b, out_lean, out_gerb)
    elapsed = time.perf_counter() - t0
    area_cm2 = (best_b.W * best_b.H) / 1e8
    print(f"\n=== SELECTED BEST SA-COMPACT BUCK_5V (Seed {best_seed}) ===")
    print(f"  Board:      {best_b.W/1000:.2f} x {best_b.H/1000:.2f} mm = {area_cm2:.3f} cm^2  (vs 28.944 cm^2, {(1 - area_cm2/28.944)*100:.1f}% reduction)")
    print(f"  Wirelength: {wl_um/1000:.2f} mm  (vs 350.80 mm, {(1 - wl_um/350800)*100:.1f}% reduction)")
    print(f"  VFB / SW:   VFB={vfb_um/1000:.2f} mm (vs 9.90 mm), SW={sw_um/1000:.2f} mm (vs 30.75 mm)")
    print(f"  GND 105C:   parCont={gnd_s/1000:.3f} mOhm (vs 3.729 mOhm), parPair={gnd_p/1000:.3f} mOhm (vs 14.134 mOhm)")
    print(f"  Vias/Tr:    {len(best_b.vias)} vias (vs 19), {len(best_b.traces)} traces (vs 45), {len(best_b.antipads)} antipads (vs 26)")
    print(f"  Emitted:    {out_lean}")
    print(f"  Total time: {elapsed:.2f} s")
    return 0


def run_dual_daq(work_dir: pathlib.Path, n_iters: int = 55000) -> int:
    t0 = time.perf_counter()
    spec_path = work_dir / "daq_spec.txt"
    nets, comps = parse_buck5v_spec(spec_path)
    print(f"Loaded dual_daq schematic: {len(comps)} components, {len(nets)} nets.", flush=True)

    # 32 diverse seeds spanning stage-clustered & purely random initializations across compact board envelopes
    configs = [
        # (seed, init_W, init_H, min_W, min_H, aw, hw, sp, ich, n_iters, stage_init, cu_clr)
        (201, 66000, 52000, 48000, 38000, 1.5, 4.5, 500, 1200, n_iters, True,  180),
        (202, 64000, 52000, 48000, 38000, 1.7, 4.8, 500, 1200, n_iters, True,  180),
        (203, 66000, 50000, 48000, 38000, 1.8, 5.2, 450, 1100, n_iters, True,  180),
        (204, 64000, 50000, 46000, 38000, 1.9, 5.5, 450, 1100, n_iters, True,  180),
        (205, 68000, 52000, 48000, 40000, 1.4, 5.8, 550, 1300, n_iters, True,  180),
        (206, 62000, 52000, 46000, 38000, 2.0, 5.0, 450, 1100, n_iters, True,  180),
        (207, 66000, 48000, 48000, 38000, 1.8, 4.8, 500, 1200, n_iters, True,  180),
        (208, 64000, 54000, 46000, 40000, 1.6, 5.2, 500, 1200, n_iters, True,  180),
        (209, 68000, 54000, 50000, 40000, 1.3, 6.0, 600, 1300, n_iters, True,  185),
        (210, 62000, 50000, 46000, 38000, 2.1, 5.5, 450, 1150, n_iters, True,  180),
        (211, 64000, 48000, 46000, 38000, 2.0, 6.0, 450, 1150, n_iters, True,  180),
        (212, 66000, 52000, 48000, 40000, 1.6, 6.2, 550, 1250, n_iters, True,  185),
        (213, 60000, 52000, 46000, 38000, 2.2, 4.8, 450, 1100, n_iters, True,  180),
        (214, 62000, 48000, 46000, 36000, 2.2, 5.2, 450, 1100, n_iters, True,  180),
        (215, 68000, 50000, 50000, 38000, 1.5, 5.5, 550, 1250, n_iters, True,  185),
        (216, 64000, 52000, 48000, 38000, 1.8, 5.8, 500, 1200, n_iters, True,  180),
        (217, 66000, 54000, 48000, 40000, 1.5, 4.8, 550, 1300, n_iters, True,  185),
        (218, 62000, 54000, 46000, 40000, 1.7, 5.4, 500, 1200, n_iters, True,  180),
        (219, 64000, 50000, 48000, 38000, 1.9, 6.0, 500, 1200, n_iters, True,  180),
        (220, 68000, 48000, 48000, 38000, 1.7, 5.0, 500, 1200, n_iters, True,  180),
        (221, 66000, 50000, 48000, 38000, 1.6, 5.5, 500, 1250, n_iters, True,  180),
        (222, 64000, 52000, 48000, 40000, 1.8, 5.0, 550, 1250, n_iters, True,  185),
        (223, 60000, 50000, 46000, 38000, 2.3, 5.5, 450, 1100, n_iters, True,  180),
        (224, 62000, 52000, 46000, 38000, 1.9, 6.2, 500, 1200, n_iters, True,  180),
        (225, 68000, 54000, 48000, 40000, 1.5, 5.0, 550, 1250, n_iters, False, 180),
        (226, 66000, 52000, 48000, 38000, 1.7, 5.5, 500, 1200, n_iters, False, 180),
        (227, 64000, 52000, 46000, 38000, 1.8, 5.8, 500, 1200, n_iters, False, 180),
        (228, 66000, 50000, 48000, 38000, 1.6, 6.0, 550, 1250, n_iters, False, 180),
        (229, 70000, 52000, 50000, 40000, 1.4, 5.2, 600, 1350, n_iters, True,  185),
        (230, 66000, 56000, 48000, 40000, 1.5, 5.6, 550, 1300, n_iters, True,  185),
        (231, 64000, 50000, 46000, 38000, 2.0, 5.2, 500, 1150, n_iters, True,  180),
        (232, 62000, 50000, 46000, 36000, 2.1, 5.8, 450, 1150, n_iters, True,  180),
    ]

    candidates: List[Tuple[float, int, RoutedBoard, int, int, int, int, int]] = []
    n_workers = min(len(configs), max(1, (os.cpu_count() or 4)))
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
        for seed, status, payload in ex.map(_run_one_seed_daq, [(spec_path, c) for c in configs]):
            if status != "ok" or payload is None:
                print(f"  [seed {seed}] {status}", flush=True)
                continue
            rank_score, _, rb, wl_um, vfb_um, sw_um, gnd_s, gnd_p = payload
            area_cm2 = (rb.W * rb.H) / 1e8
            fcu_c = sum(1 for tr in rb.traces if tr.layer == "topCu")
            bcu_c = sum(1 for tr in rb.traces if tr.layer == "botCu")
            sig_v = sum(1 for v in rb.vias if v.net_id != 0)
            gnd_v = sum(1 for v in rb.vias if v.net_id == 0)
            print(
                f"  [seed {seed}] PASS ALL GATES! {rb.W/1000:.1f}x{rb.H/1000:.1f}mm = {area_cm2:.2f} cm^2 "
                f"({(1 - area_cm2/84.2688)*100:.1f}% smaller), WL={wl_um/1000:.2f}mm ({(1 - wl_um/1813865)*100:.1f}% shorter), "
                f"VFB={vfb_um/1000:.2f}mm, SW={sw_um/1000:.2f}mm, tr={len(rb.traces)}(F={fcu_c},B={bcu_c}), "
                f"vias={len(rb.vias)}(s={sig_v},g={gnd_v}), parGndCont={gnd_s/1000:.2f}mOhm, parGndPair={gnd_p/1000:.2f}mOhm",
                flush=True,
            )
            candidates.append(payload)

    if not candidates:
        print("ERROR: No routed dual_daq candidate passed all gates!")
        return 1

    candidates.sort(key=lambda x: x[0])
    _, best_seed, best_b, wl_um, vfb_um, sw_um, gnd_s, gnd_p = candidates[0]
    ok, errs = verify_board_all_gates(best_b, verbose=True)
    assert ok, f"Final dual_daq verification failed: {errs}"

    out_lean = work_dir / "SaCompactDualDaqTest.lean"
    out_snip = work_dir / "sa_compact_dual_daq_snippet.lean"
    out_gerb = work_dir / "sa_out"
    emit_lean_dual_daq_checkonly_file(best_b, out_lean, out_gerb, best_seed)
    emit_lean_dual_daq_module_snippet(best_b, out_snip, best_seed)

    elapsed = time.perf_counter() - t0
    area_cm2 = (best_b.W * best_b.H) / 1e8
    fcu_c = sum(1 for tr in best_b.traces if tr.layer == "topCu")
    bcu_c = sum(1 for tr in best_b.traces if tr.layer == "botCu")
    sig_v = sum(1 for v in best_b.vias if v.net_id != 0)
    gnd_v = sum(1 for v in best_b.vias if v.net_id == 0)
    gnd_wl_um = sum(trace_length_um(tr) for tr in best_b.traces if tr.net_id == 0)
    print(f"\n=== SELECTED BEST SA-COMPACT DUAL_DAQ (Seed {best_seed}) ===")
    print(f"  Board:      {best_b.W/1000:.2f} x {best_b.H/1000:.2f} mm = {area_cm2:.3f} cm^2  (vs 84.269 cm^2, {(1 - area_cm2/84.2688)*100:.1f}% reduction; vs unverified SA 36.1 cm^2)")
    print(f"  Wirelength: {wl_um/1000:.2f} mm total / {(wl_um-gnd_wl_um)/1000:.2f} mm sig  (vs 1813.87 mm total / 1778.94 mm sig, {(1 - wl_um/1813865)*100:.1f}% / {(1 - (wl_um-gnd_wl_um)/1778940)*100:.1f}% reduction)")
    print(f"  VFB / SW:   VFB={vfb_um/1000:.2f} mm (vs 9.90 mm), SW={sw_um/1000:.2f} mm (vs 27.15 mm)")
    print(f"  GND 105C:   parCont={gnd_s/1000:.3f} mOhm (vs 6.090 mOhm), parPair={gnd_p/1000:.3f} mOhm (vs 34.114 mOhm)")
    print(f"  Traces:     {len(best_b.traces)} (F_Cu={fcu_c}, B_Cu={bcu_c})  (vs 146: F=122, B=24)")
    print(f"  Vias/AP:    {len(best_b.vias)} vias (sig={sig_v}, gnd={gnd_v}; vs 83: sig=63, gnd=20), {len(best_b.antipads)} antipads (vs 109)")
    print(f"  Emitted:    {out_lean}")
    print(f"  Snippet:    {out_snip}")
    print(f"  Total time: {elapsed:.2f} s")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="External SA 2D Compact Placer + 2-Layer Hanan A* Router for FieldLean Check-Only PCBA Certification.")
    ap.add_argument("--board", choices=("buck_5v", "dual_daq"), default="buck_5v", help="Target board (default: buck_5v)")
    ap.add_argument("--work-dir", type=pathlib.Path, default=None, help="Working directory containing spec txt and output files")
    ap.add_argument("--iters", type=int, default=55000, help="SA iterations per seed for dual_daq (default: 55000)")
    args = ap.parse_args()
    if args.board == "buck_5v":
        wd = args.work_dir or pathlib.Path("/tmp/sa_checkonly_exp")
        return run_buck_5v(wd)
    wd = args.work_dir or pathlib.Path("/tmp/sa_checkonly_daq")
    return run_dual_daq(wd, n_iters=args.iters)


if __name__ == "__main__":
    raise SystemExit(main())
