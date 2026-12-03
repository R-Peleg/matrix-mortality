"""Mortal word from the forward orbit BFS (`mort.orbit.Orbit`): an orbit direction
[X u_i] on the kernel line of A_j gives  A_j X A_i = 0."""

from __future__ import annotations

from ..linalg import is_zero, word_product


def run(prob, orbit, **_) -> dict | None:
    if orbit.hit is None:
        return None
    word = orbit.hit
    assert is_zero(word_product(word, prob.mats)), (prob.mats.tolist(), word)
    return {"status": "mortal", "method": "orbit_bfs", "word": word}
