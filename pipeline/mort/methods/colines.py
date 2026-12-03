"""The backward orbit F of the kernel directions is finite and contains no image
direction.  Certificate: P = all vectors off the lines of F (each atom: cross(f, v) != 0).

F is closed under every generator's inverse (adjugate), so its complement is closed
under the generators; rank-1 matrices map into image directions, which are not in F;
and the kernel directions are in F, so outside P."""

from __future__ import annotations

import numpy as np

from ..linalg import Vec, adjugate, as_array, as_tuples, image_directions


def backward_orbit(generators: np.ndarray, kernel_dirs, max_nodes=8) -> set[Vec] | None:
    """Closure of `kernel_dirs` under adj(M), M in generators; None if it has more than
    `max_nodes` directions."""
    closure = set(kernel_dirs)
    if not len(generators):
        return closure
    inverses = np.stack([adjugate(M) for M in generators])
    level = list(closure)
    while level:
        next_level = []
        for d in as_tuples(image_directions(inverses, as_array(level))):
            if d not in closure:
                closure.add(d)
                if len(closure) > max_nodes:
                    return None
                next_level.append(d)
        level = next_level
    return closure


def run(prob, orbit, **_) -> dict | None:
    closure = backward_orbit(prob.generators, prob.kernel_dirs)
    if closure is None or closure & set(prob.image_dirs):
        return None
    piece = [(-f[1], f[0], "!=") for f in sorted(closure)]
    return {"status": "immortal", "method": "colines",
            "cert": {"kind": "cone", "start": prob.start, "pieces": [piece]}}
