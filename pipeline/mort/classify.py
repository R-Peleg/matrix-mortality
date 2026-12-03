"""Classify one set of 2x2 integer matrices as mortal, immortal or holdout.

The methods run in a fixed order; the first one that applies decides the set.
"""

from __future__ import annotations

from .linalg import as_mats, is_zero
from .methods import all_invertible, arcs, colines, lines, mitm, modn, orbit_bfs
from .orbit import Orbit, Problem

# After the forward BFS: cheap immortality certificates first, the bidirectional
# mortal search (expensive) last.
_AFTER_BFS = [orbit_bfs, lines, colines, arcs, modn, mitm]


def classify(mats, max_depth=40, max_nodes=4000, mitm_nodes=30000) -> dict:
    """Return a result record: status mortal / immortal / holdout plus word or cert.
    `mats` is anything `as_mats` accepts, e.g. [[a, b, c, d], ...]."""
    mats = as_mats(mats)
    for i, M in enumerate(mats):
        if is_zero(M):
            return {"status": "mortal", "method": "zero", "word": [i]}
    prob = Problem(mats)
    record = all_invertible.run(prob)
    if record:
        return record
    orbit = Orbit(prob, max_depth, max_nodes)
    for method in _AFTER_BFS:
        record = method.run(prob, orbit, mitm_nodes=mitm_nodes)
        if record:
            return record
    return {"status": "holdout", "method": "unresolved", "orbit_nodes": len(orbit.nodes)}
