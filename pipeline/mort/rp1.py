"""Geometry of the projective line RP^1: angles, rational directions and arcs.

A point of RP^1 is a line through the origin, identified with its angle in [0, pi).

An `Arc` (start, stop, start_open, stop_open) with cross(start, stop) > 0 is the closed
or half-open angular interval from `start` counter-clockwise to `stop`, taken on both
sides of the origin: the double cone  +-{a * start + b * stop : a, b >= 0}.  An open end
leaves out its boundary line.  When start == stop the arc is that single line.

Membership tests are exact integer arithmetic.  Floats (angles) only steer the search.
"""

from __future__ import annotations

import math
from functools import lru_cache
from typing import NamedTuple

import numpy as np

from .linalg import Vec, apply, cross, direction, flat, neg, primitive


class Arc(NamedTuple):
    start: Vec
    stop: Vec
    start_open: bool = False
    stop_open: bool = False

    @property
    def is_line(self) -> bool:
        return self.start == self.stop


def line(d: Vec) -> Arc:
    return Arc(d, d)


def angle(v) -> float:
    """Angle of the line through v, in [0, pi)."""
    return math.atan2(v[1], v[0]) % math.pi


@lru_cache(maxsize=1 << 16)
def rational_direction(phi: float, tol: float) -> Vec | None:
    """A primitive integer direction within `tol` of angle `phi`: round (cos, sin) * 2^e
    for e = 0, 1, ... and return the first, i.e. smallest, that is close enough."""
    c, s = math.cos(phi), math.sin(phi)
    scale = 1
    while scale < 2**40:
        v = (round(c * scale), round(s * scale))
        if v != (0, 0):
            err = abs((angle(v) - phi + math.pi / 2) % math.pi - math.pi / 2)
            if err < tol:
                return primitive(v)
        scale *= 2
    return None


def in_arc(v: Vec, arc: Arc) -> bool:
    """v (or -v) lies between start and stop, counter-clockwise, ends as open/closed."""
    if arc.is_line:
        return cross(arc.start, v) == 0
    for s in (v, neg(v)):
        after_start, before_stop = cross(arc.start, s), cross(s, arc.stop)
        if ((after_start > 0 or (after_start == 0 and not arc.start_open))
                and (before_stop > 0 or (before_stop == 0 and not arc.stop_open))):
            return True
    return False


def _in_closed_cone(v: Vec, start: Vec, stop: Vec) -> bool:
    return cross(start, v) >= 0 and cross(v, stop) >= 0


def arc_image(M: tuple, arc: Arc) -> Arc:
    """Image of the arc under M (flat (a, b, c, d)).  M preserves orientation iff
    det M > 0; otherwise the images of the ends swap roles."""
    start, stop = apply(M, arc.start), apply(M, arc.stop)
    if arc.is_line:
        return line(start)
    a, b, c, d = M
    if a * d - b * c > 0:
        return Arc(start, stop, arc.start_open, arc.stop_open)
    return Arc(stop, start, arc.stop_open, arc.start_open)


def arc_subset(inner: Arc, outer: Arc) -> bool:
    """inner is contained in outer.  Both have cross(start, stop) > 0 (`arc_image` keeps
    that), so the cones are convex and narrower than pi: inner lies in outer iff both
    ends of inner, taken with a common sign, lie in the closed cone of outer, and no
    closed end of inner sits on an open end of outer."""
    if inner.is_line:
        return in_arc(inner.start, outer)
    if outer.is_line:
        return False
    for start, stop in ((inner.start, inner.stop), (neg(inner.start), neg(inner.stop))):
        if _in_closed_cone(start, outer.start, outer.stop) and _in_closed_cone(stop, outer.start, outer.stop):
            # a closed end of `inner` may not sit on an open end of `outer`
            if outer.start_open and cross(outer.start, start) == 0 and not inner.start_open:
                return False
            if outer.stop_open and cross(stop, outer.stop) == 0 and not inner.stop_open:
                return False
            return True
    return False


def make_arc(start: Vec, stop: Vec, start_open=False, stop_open=False) -> Arc:
    """Arc from start counter-clockwise to stop; parallel ends give a single line."""
    if cross(start, stop) == 0:
        return line(direction(start))
    if cross(start, stop) < 0:
        stop = neg(stop)
    return Arc(start, stop, start_open, stop_open)


def check_arcs(arcs: list[Arc], image_dirs, kernel_dirs, generators: np.ndarray) -> bool:
    """The union P of `arcs` is an immortality certificate: it contains every image
    direction, no kernel direction, and every generator maps each arc into a single arc
    of P (so P is invariant)."""
    if not arcs:
        return False
    if any(in_arc(k, a) for k in kernel_dirs for a in arcs):
        return False
    if not all(any(in_arc(u, a) for a in arcs) for u in image_dirs):
        return False
    for M in map(flat, generators):
        for a in arcs:
            image = arc_image(M, a)
            if not any(arc_subset(image, b) for b in arcs):
                return False
    return True


def irrational_rotation(M: np.ndarray) -> bool:
    """M acts on RP^1 like an irrational rotation: elliptic (tr^2 < 4 det) and of infinite
    projective order (finite order <=> tr^2 / det in {0, 1, 2, 3}).  Every orbit is then
    dense, so no proper closed invariant set, and no arc certificate, exists."""
    a, b, c, d = flat(M)
    trace_sq, det = (a + d) ** 2, a * d - b * c
    return trace_sq < 4 * det and trace_sq not in (0, det, 2 * det, 3 * det)


def eigendirections(M: np.ndarray) -> set[Vec]:
    """Rational eigendirections of M: the fixed points of M on RP^1.  Eigenvalues are
    (tr +- sqrt(disc)) / 2, rational iff disc = tr^2 - 4 det is a square.  Scalar matrices
    fix everything and are skipped."""
    a, b, c, d = flat(M)
    trace, disc = a + d, (a + d) ** 2 - 4 * (a * d - b * c)
    if disc < 0 or math.isqrt(disc) ** 2 != disc or (b == 0 and c == 0 and a == d):
        return set()
    root = math.isqrt(disc)
    out = set()
    for eigenvalue in {(trace + root) // 2, (trace - root) // 2}:
        # (M - lambda I) v = 0: v = (b, lambda - a) from row 1, or (lambda - d, c) from row 2
        for v in ((b, eigenvalue - a), (eigenvalue - d, c)):
            if v != (0, 0):
                out.add(direction(v))
                break
    return out
