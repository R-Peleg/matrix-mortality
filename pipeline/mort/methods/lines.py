"""The forward orbit of the image directions is finite and avoids every kernel
direction.  Certificate: P = the union of those lines (each piece: cross(d, v) = 0).
It is invariant: invertible generators permute the orbit, rank-1 matrices map
everything onto an image direction, which is in the orbit."""

from __future__ import annotations


def run(prob, orbit, **_) -> dict | None:
    if not orbit.closed:
        return None
    pieces = [[(-d[1], d[0], "=")] for d in orbit.order]
    return {"status": "immortal", "method": "lines",
            "cert": {"kind": "cone", "start": prob.start, "pieces": pieces}}
