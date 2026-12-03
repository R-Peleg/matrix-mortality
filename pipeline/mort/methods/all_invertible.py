"""No rank-1 matrix: a product of invertible matrices is invertible, never 0.
Certificate: P = Z^2 \\ {0} (a single empty piece, i.e. "true")."""

from __future__ import annotations


def run(prob, orbit=None, **_) -> dict | None:
    if prob.rank1:
        return None
    return {"status": "immortal", "method": "all_invertible",
            "cert": {"kind": "cone", "start": [1, 0], "pieces": [[]]}}
