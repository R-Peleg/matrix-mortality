"""Mortal word from a bidirectional ("meet in the middle") orbit search.

Forward tree:  directions [Y u_i], Y a word over the generators, rooted at the image
               direction u_i of each rank-1 matrix A_i = u_i w_i^T.
Backward tree: directions [adj(Z) k_j], Z a word over the generators, rooted at the
               kernel direction k_j of each rank-1 matrix A_j.
               adj(Z) = det(Z) Z^{-1}, so it acts on directions like Z^{-1}.

If a direction d is in both trees, then Y u_i ~ d ~ adj(Z) k_j (~: equal up to a
nonzero scalar), hence  Z Y u_i ~ Z adj(Z) k_j = det(Z) k_j  lies on the kernel line of
A_j and  A_j Z Y A_i = 0.

Each round expands the smaller frontier by one level, so for the same node budget the
search reaches about twice the word length of the one-sided BFS.
"""

from __future__ import annotations

import numpy as np

from ..linalg import Vec, adjugate, as_array, as_tuples, image_directions, is_zero, perp, word_product


def mitm_word(prob, max_nodes=30000) -> list[int] | None:
    """A left-to-right word whose product is 0, or None when a tree reaches `max_nodes`
    directions or both orbits close without meeting."""
    # tree[d] = ("root", rank-1 matrix index) or (parent direction, generator index)
    forward: dict[Vec, tuple] = {}
    backward: dict[Vec, tuple] = {}
    for i, u in zip(prob.rank1, prob.image_dirs):
        forward.setdefault(u, ("root", i))
    for j, w in zip(prob.rank1, prob.kernel_forms):
        backward.setdefault(perp(w), ("root", j))

    def path_to_root(tree, d) -> tuple[list[int], int]:
        """Generators on the way from d back to its root (nearest first), and the root."""
        gens_used = []
        while tree[d][0] != "root":
            d, gen = tree[d]
            gens_used.append(gen)
        return gens_used, tree[d][1]

    def word_through(d) -> list[int]:
        # forward:  d = [Y u_i] with Y = f[0] f[1] ... f[-1]
        # backward: d = [adj(Z) k_j] with adj(Z) = adj(b[0]) adj(b[1]) ..., so
        #           Z = b[-1] ... b[1] b[0];  the word is  A_j Z Y A_i.
        f, i = path_to_root(forward, d)
        b, j = path_to_root(backward, d)
        return [j] + b[::-1] + f + [i]

    for d in forward:
        if d in backward:
            return word_through(d)
    gen_index = prob.invertible
    num_gens = len(gen_index)
    if not num_gens:
        return None
    action = {"forward": prob.generators,
              "backward": np.stack([adjugate(M) for M in prob.generators])}
    trees = {"forward": (forward, backward), "backward": (backward, forward)}
    frontier = {"forward": list(forward), "backward": list(backward)}
    while frontier["forward"] or frontier["backward"]:
        fwd, bwd = frontier["forward"], frontier["backward"]
        side = "forward" if fwd and (len(fwd) <= len(bwd) or not bwd) else "backward"
        own, other = trees[side]
        level = frontier[side]
        children = as_tuples(image_directions(action[side], as_array(level)))
        next_level = []
        # admit children in the order of a one-node-at-a-time search (budget cut-off)
        for a, d in enumerate(level):
            for k in range(num_gens):
                child = children[a * num_gens + k]
                if child in own:
                    continue
                own[child] = (d, gen_index[k])
                if child in other:
                    return word_through(child)
                if len(own) >= max_nodes:
                    return None
                next_level.append(child)
        frontier[side] = next_level  # an empty side is a closed orbit; the other keeps probing
    return None


def run(prob, orbit, mitm_nodes=30000, **_) -> dict | None:
    if not mitm_nodes:
        return None
    word = mitm_word(prob, mitm_nodes)
    if word is None:
        return None
    assert is_zero(word_product(word, prob.mats)), (prob.mats.tolist(), word)
    return {"status": "mortal", "method": "mitm", "word": word}
