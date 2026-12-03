"""Immortality from an invariant union of arcs (Lean: the cone lemma).

Certificate
-----------
P = a finite union of arcs of RP^1 (double cones, see `mort.rp1`) such that

  * every image direction [u_i] lies in P,
  * no kernel direction lies in P,
  * every invertible generator maps each arc of P into an arc of P.

Then the set of vectors on the lines of P contains every u_i and is mapped into itself
by every matrix (rank-1 matrices send everything to some [u_i]), but contains no
kernel vector, so no product can be 0.

Search
------
The kernel directions cut RP^1 into components (open intervals).  The forward orbit of
the image directions must avoid every kernel, so inside each component its points
accumulate somewhere; the search covers each component's orbit "tail" (points of depth
>= head) by one arc, and keeps the few early points (depth < head) that fall outside
those arcs as single lines.  Each arc end is chosen as

  widen   the extreme tail point, pushed a fraction `widen` of the way towards the
          component boundary (and rounded to a nearby small rational direction);
  snap    the nearest rational fixed point (eigendirection) of a generator or of a
          product of two generators beyond the extreme tail point;
  kernel  the component boundary itself, as an open end.

The first candidate, in (head, end modes, widening) order, that passes `check_arcs`
with at most `max_lines` single lines is returned.
"""

from __future__ import annotations

import math
from typing import NamedTuple

import numpy as np

from ..linalg import Vec
from ..rp1 import (Arc, angle, check_arcs, eigendirections, in_arc, irrational_rotation, line,
                   make_arc, rational_direction)

# (lower end mode, upper end mode), in the order they are tried
END_MODES = [("widen", "widen"), ("snap", "widen"), ("widen", "snap"), ("snap", "snap"),
             ("kernel", "widen"), ("widen", "kernel"), ("kernel", "snap"), ("snap", "kernel"),
             ("kernel", "kernel")]
WIDENINGS = (0.0, 0.02, 0.1, 0.3, 0.6, 0.9)
FLOAT_MARGIN = 1e-9  # angle offsets closer than this to a hull end are tested exactly


class Component(NamedTuple):
    """Open interval of RP^1 from kernel direction `lower_kernel` (angle `start_angle`)
    counter-clockwise to the next kernel direction `upper_kernel`, of angular `width`."""
    start_angle: float
    lower_kernel: Vec
    upper_kernel: Vec
    width: float


class OrbitPoint(NamedTuple):
    depth: int
    component: int
    offset: float  # angle from the component's lower kernel, in (0, width)
    dir: Vec


def fixed_directions(generators: np.ndarray) -> set[Vec]:
    """Rational eigendirections of the generators and of their pairwise products."""
    out: set[Vec] = set()
    for M in list(generators) + [A @ B for A in generators for B in generators]:
        out |= eigendirections(M)
    return out


def components(kernel_dirs) -> list[Component]:
    by_angle = sorted({(angle(k), k) for k in kernel_dirs})
    m = len(by_angle)
    comps = []
    for j in range(m):
        a0, k0 = by_angle[j]
        a1, k1 = by_angle[(j + 1) % m] if m > 1 else (a0 + math.pi, k0)
        comps.append(Component(a0, k0, k1, (a1 - a0) % math.pi or math.pi))
    return comps


def search_arcs(orbit, image_dirs, kernel_dirs, generators: np.ndarray,
                max_head=10, max_lines=32) -> list[Arc] | None:
    comps = components(kernel_dirs)
    single_kernel = len(comps) == 1

    def locate(v) -> tuple[int, float] | None:
        """(component index, offset) of direction v, or None if v is a kernel direction."""
        theta = angle(v)
        for j, comp in enumerate(comps):
            offset = (theta - comp.start_angle) % math.pi
            if 0 < offset < comp.width:
                return j, offset
        return None

    fixed_by_comp: dict[int, list[tuple[float, Vec]]] = {}
    for f in fixed_directions(generators):
        where = locate(f)
        if where:
            fixed_by_comp.setdefault(where[0], []).append((where[1], f))

    def arc_end(j, offset, d, mode, widen, lower) -> tuple[Vec | None, bool]:
        """(direction, is_open) of the lower or upper end of component j's arc, whose
        extreme tail point d sits at `offset`."""
        comp = comps[j]
        if mode == "kernel":
            return (comp.lower_kernel if lower else comp.upper_kernel), True
        if mode == "snap":
            beyond = [(o, f) for o, f in fixed_by_comp.get(j, []) if (o <= offset if lower else o >= offset)]
            if beyond:  # otherwise fall back to widening
                return (max(beyond) if lower else min(beyond))[1], False
        if widen == 0.0:
            return d, False
        if lower:  # target angle: `widen` of the way from d down to the lower kernel
            return rational_direction(comp.start_angle + offset * (1 - widen), offset * widen / 2), False
        room = comp.width - offset
        return rational_direction(comp.start_angle + offset + room * widen, room * widen / 2), False

    # Locate every orbit point once, in BFS order (depth is nondecreasing).
    points = [OrbitPoint(info[0], *where, d) for d, info in orbit.nodes.items() if (where := locate(d))]
    max_depth = max((p.depth for p in points), default=0)
    tried = set()
    for head in range(0, min(max_depth, max_head) + 1):
        early = [p for p in points if p.depth < head]
        # hull[j] = [lowest, highest] tail point (depth >= head) of component j, by offset
        hull: dict[int, list[OrbitPoint]] = {}
        for p in points:
            if p.depth >= head:
                h = hull.get(p.component)
                if h is None:
                    hull[p.component] = [p, p]
                elif p.offset < h[0].offset:
                    h[0] = p
                elif p.offset > h[1].offset:
                    h[1] = p
        # An early point strictly inside its component's hull lies in every arc that
        # contains both hull points and no kernel direction: such an arc is connected and
        # cannot leave the component, so it contains everything between them.  Only the
        # remaining early points need the exact test.
        outside_hull = [p.dir for p in early
                        if p.component not in hull
                        or not (hull[p.component][0].offset + FLOAT_MARGIN < p.offset
                                < hull[p.component][1].offset - FLOAT_MARGIN)]
        for lower_mode, upper_mode in END_MODES:
            for widen in WIDENINGS:
                arcs: list[Arc] | None = []
                covers_hulls = True
                for j, (low, high) in hull.items():
                    start, start_open = arc_end(j, low.offset, low.dir, lower_mode, widen, True)
                    stop, stop_open = arc_end(j, high.offset, high.dir, upper_mode, widen, False)
                    # with one kernel, two open kernel ends would describe all of RP^1 \ K
                    if start is None or stop is None or (single_kernel and start_open and stop_open):
                        arcs = None
                        break
                    arc = make_arc(start, stop, start_open, stop_open)
                    covers_hulls = covers_hulls and in_arc(low.dir, arc) and in_arc(high.dir, arc)
                    arcs.append(arc)
                if not arcs:
                    continue
                if any(in_arc(k, a) for k in kernel_dirs for a in arcs):
                    continue  # check_arcs rejects it whatever lines are added
                lines: list[Arc] = []
                for d in (outside_hull if covers_hulls else [p.dir for p in early]):
                    if not any(in_arc(d, a) for a in arcs):
                        lines.append(line(d))
                        if len(lines) > max_lines:
                            break
                if len(lines) > max_lines:  # more single lines than a Lean proof should carry
                    continue
                arcs += lines
                key = tuple(sorted(arcs))
                if key in tried:
                    continue
                tried.add(key)
                if check_arcs(arcs, image_dirs, kernel_dirs, generators):
                    return arcs
    return None


def atoms_for_arc(arc: Arc):
    """The arc as a disjunction of pieces, each a conjunction of atoms (cx, cy, rel)
    meaning  cx*x + cy*y rel 0.  A line d is  cross(d, v) = 0;  a cone is
    cross(start, v) >= 0 and cross(v, stop) >= 0  (or > for open ends), on either side."""
    if arc.is_line:
        d = arc.start
        return [[(-d[1], d[0], "=")]]
    rel_start = ">" if arc.start_open else ">="
    rel_stop = ">" if arc.stop_open else ">="
    after_start = (-arc.start[1], arc.start[0])  # cross(start, v) as a linear form in v
    before_stop = (arc.stop[1], -arc.stop[0])  # cross(v, stop)
    return [
        [(after_start[0], after_start[1], rel_start), (before_stop[0], before_stop[1], rel_stop)],
        [(-after_start[0], -after_start[1], rel_start), (-before_stop[0], -before_stop[1], rel_stop)],
    ]


def run(prob, orbit, **_) -> dict | None:
    generators = prob.generators
    if any(irrational_rotation(M) for M in generators):
        return None
    arcs = search_arcs(orbit, prob.image_dirs, prob.kernel_dirs, generators)
    if arcs is None:
        return None
    pieces = [piece for a in arcs for piece in atoms_for_arc(a)]
    return {"status": "immortal", "method": "arcs",
            "cert": {"kind": "cone", "start": prob.start, "pieces": pieces}}
