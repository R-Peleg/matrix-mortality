"""The reduction to the projective line, and the forward orbit BFS.

Reduction
---------
A rank-1 matrix factors as A = u w^T with u primitive, so A v = (w . v) u: its image is
the line [u] and its kernel is the line w^perp.  A product of invertible matrices is
never 0.  So a product is 0 exactly when it contains a factor  A_j X A_i  with A_i, A_j
rank 1 and X a (possibly empty) product of invertible matrices such that

    A_j X A_i = u_j (w_j . X u_i) w_i^T = 0   <=>   X u_i  lies on the kernel line of A_j.

Hence, writing G for the invertible matrices of the set (the zero matrix aside),

    mortal  <=>  the G-orbit of some image direction [u_i] meets some kernel direction.

Everything happens on RP^1: the forward orbit of the image directions under G versus
the finite set of kernel directions.
"""

from __future__ import annotations

import numpy as np

from .linalg import (Vec, as_array, as_mats, as_tuples, det, direction, image_directions, perp,
                     rank1_factors, safe_dtype)


class Problem:
    """A set of matrices with its projective data.

    mats            (K, 2, 2) int64 array
    rank1           indices of the rank-1 (singular, nonzero) matrices
    invertible      indices of the invertible matrices
    image_dirs      direction(u_i) for each rank-1 matrix A_i = u_i w_i^T, in `rank1` order
    kernel_forms    w_i for each rank-1 matrix, in `rank1` order (A_i v = 0 <=> w_i . v = 0)
    kernel_dirs     the distinct kernel directions perp(w_i), sorted
    """

    def __init__(self, mats):
        self.mats = as_mats(mats)
        n = len(self.mats)
        self.rank1 = [i for i in range(n) if det(self.mats[i]) == 0]
        self.invertible = [i for i in range(n) if det(self.mats[i]) != 0]
        factors = [rank1_factors(self.mats[i]) for i in self.rank1]
        self.image_dirs: list[Vec] = [direction(u) for u, _ in factors]
        self.kernel_forms: list[Vec] = [w for _, w in factors]
        self.kernel_dirs: list[Vec] = sorted({perp(w) for w in self.kernel_forms})

    @property
    def generators(self) -> np.ndarray:
        """The invertible matrices, shape (G, 2, 2)."""
        return self.mats[self.invertible]

    @property
    def start(self) -> list[int]:
        """Start vector of the cone / mod certificates: u of the first rank-1 matrix."""
        return list(rank1_factors(self.mats[self.rank1[0]])[0])


class Orbit:
    """Breadth-first search over the directions [X u_i], X a word over the generators.

    nodes[d] = (depth, parent direction, generator index, rank-1 index), where a root
               (depth 0) is an image direction [u_i]: (0, None, None, i); any other node
               is d = [g parent]: (depth, parent, g, -1).
    order    directions in the order they were dequeued
    hit      a word [j, g_m, ..., g_1, i] with product 0, if a kernel was reached
    closed   True when the whole orbit was explored (finite, no hit, within max_depth)

    Each BFS level is expanded with one numpy product per generator.  The new
    directions are then admitted in exactly the order of a one-node-at-a-time FIFO
    search, so the results (including where the `max_nodes` budget cuts off) do not
    depend on the batching.
    """

    def __init__(self, prob: Problem, max_depth: int, max_nodes: int):
        self.nodes: dict[Vec, tuple[int, Vec | None, int | None, int]] = {}
        self.order: list[Vec] = []
        self.hit: list[int] | None = None
        self.closed = False

        level: list[Vec] = []
        for i, u in zip(prob.rank1, prob.image_dirs):
            if u not in self.nodes:
                self.nodes[u] = (0, None, None, i)
                level.append(u)
        level_array = as_array(level)
        generators, gen_index = prob.generators, prob.invertible
        num_gens = len(gen_index)
        kernel_forms = np.array(prob.kernel_forms, dtype=np.int64)

        depth = 0
        while level:
            # on_kernel[a, r]: w_r . level[a] == 0, i.e. A_r kills that direction
            dtype = safe_dtype(level_array, kernel_forms)
            on_kernel = (level_array.astype(dtype) @ kernel_forms.astype(dtype).T) == 0
            hit_any = on_kernel.any(axis=1).tolist()
            expand = depth < max_depth and num_gens > 0
            if expand:
                child_array = image_directions(generators, level_array)
                children = as_tuples(child_array)
            admitted: list[int] = []  # rows of child_array that became new nodes
            for a, d in enumerate(level):
                self.order.append(d)
                if hit_any[a]:
                    r = int(np.argmax(on_kernel[a]))  # first rank-1 matrix killing d
                    self.hit = [prob.rank1[r]] + self.path(d)
                    return
                if not expand:
                    continue
                for k in range(num_gens):
                    row = a * num_gens + k
                    child = children[row]
                    if child not in self.nodes:
                        if len(self.nodes) >= max_nodes:
                            return
                        self.nodes[child] = (depth + 1, d, gen_index[k], -1)
                        admitted.append(row)
            if not expand:
                break
            level = [children[row] for row in admitted]
            level_array = child_array[admitted]
            depth += 1
        self.closed = all(self.nodes[d][0] < max_depth for d in self.order)

    def path(self, d: Vec) -> list[int]:
        """Word [g_m, ..., g_1, i] with d = [g_m ... g_1 u_i] (left-to-right product)."""
        word = []
        while True:
            _, parent, gen, root = self.nodes[d]
            if parent is None:
                return word + [root]
            word.append(gen)
            d = parent
