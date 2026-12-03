"""Exact 2x2 integer linear algebra.

Representation
--------------
* A matrix [[a, b], [c, d]] is a numpy array of shape (2, 2); a set of K matrices is
  a (K, 2, 2) array.  Dtype int64; matrices act on column vectors.
* A single vector or direction is a tuple (x, y) of Python ints, so it can be a dict
  key.  A batch of vectors is an (n, 2) array, one vector per row.

Exactness
---------
All arithmetic is exact.  Batch products switch from int64 to dtype=object (numpy
arrays of Python ints, unbounded) whenever an entry might leave the int64 range, and
words of matrices are always multiplied with Python ints.

Directions
----------
A direction is a line through the origin, i.e. a point of the projective line RP^1.
`direction(v)` is its normal form: the primitive vector (gcd of the entries 1) on the
line, pointing into the upper half-plane (y > 0, or y == 0 and x > 0).
"""

from __future__ import annotations

from math import gcd

import numpy as np

Vec = tuple[int, int]

IDENTITY = np.eye(2, dtype=np.int64)
_INT64_HEADROOM = 1 << 62


# --------------------------------------------------------------------------- matrices


def as_mats(mats) -> np.ndarray:
    """A set of matrices, given as [[a, b, c, d], ...], [[[a, b], [c, d]], ...] or an
    array, as a (K, 2, 2) int64 array."""
    return np.asarray(mats, dtype=np.int64).reshape(-1, 2, 2)


def flat(M: np.ndarray) -> tuple[int, int, int, int]:
    """(a, b, c, d) as Python ints: the representation used in JSON and Lean."""
    return tuple(int(x) for x in np.asarray(M).ravel())


def det(M: np.ndarray) -> int:
    a, b, c, d = flat(M)
    return a * d - b * c


def adjugate(M: np.ndarray) -> np.ndarray:
    """adj(M) = [[d, -b], [-c, a]] = det(M) * M^{-1}.  It acts on directions like M^{-1}."""
    (a, b), (c, d) = M
    return np.array([[d, -b], [-c, a]], dtype=M.dtype)


def word_product(word, mats: np.ndarray) -> np.ndarray:
    """mats[word[0]] @ mats[word[1]] @ ... with unbounded (Python int) entries."""
    product = IDENTITY.astype(object)
    for i in word:
        product = product @ mats[i].astype(object)
    return product


def is_zero(M: np.ndarray) -> bool:
    return not np.any(M)


def content(M: np.ndarray) -> int:
    """gcd of the entries (1 for the zero matrix)."""
    return gcd(*flat(M)) or 1


def primitive_part(M: np.ndarray) -> np.ndarray:
    """M / content(M)."""
    return np.asarray(M) // content(M)


def rank1_factors(M: np.ndarray) -> tuple[Vec, Vec]:
    """For a rank-1 matrix return (u, w) with M = u w^T and u primitive.

    Every nonzero column of M is a multiple of u: column k = w_k * u."""
    a, b, c, d = flat(M)
    col0, col1 = (a, c), (b, d)
    u = primitive(col0 if col0 != (0, 0) else col1)

    def multiple_of_u(col: Vec) -> int:
        return col[0] // u[0] if u[0] else col[1] // u[1]

    return u, (multiple_of_u(col0), multiple_of_u(col1))


# --------------------------------------------------------------------------- vectors


def apply(M, v: Vec) -> Vec:
    """M v for M given flat as (a, b, c, d) Python ints."""
    a, b, c, d = M
    return (a * v[0] + b * v[1], c * v[0] + d * v[1])


def cross(p: Vec, q: Vec) -> int:
    """det[p q]: > 0 iff q is counter-clockwise from p (by less than pi)."""
    return p[0] * q[1] - p[1] * q[0]


def neg(v: Vec) -> Vec:
    return (-v[0], -v[1])


def primitive(v: Vec) -> Vec:
    g = gcd(v[0], v[1])
    return (v[0] // g, v[1] // g)


def direction(v: Vec) -> Vec:
    """Normal form of the line through v != 0: primitive, in the upper half-plane."""
    v = primitive(v)
    return v if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else neg(v)


def perp(w: Vec) -> Vec:
    """Direction of the line w^perp = {v : w . v = 0}."""
    return direction((-w[1], w[0]))


# --------------------------------------------------------------------------- batches


def _max_abs(X: np.ndarray) -> int:
    return int(np.max(np.abs(X))) if X.size else 0


def safe_dtype(vectors: np.ndarray, matrices: np.ndarray):
    """int64 if every entry of M @ v (M in matrices, v in vectors) fits, else object.
    |(M v)_k| <= 2 * max|M| * max|v|."""
    return np.int64 if 2 * _max_abs(vectors) * _max_abs(matrices) < _INT64_HEADROOM else object


def image_directions(matrices: np.ndarray, vectors: np.ndarray) -> np.ndarray:
    """direction(M v) for every row v and every invertible M in `matrices` (shape
    (G, 2, 2)), as an (n * G, 2) array ordered vector-major: row i * G + k is
    direction(matrices[k] v_i).  The rows of `vectors` must be primitive.

    Then gcd(M v) divides det M, because adj(M) (M v) = det(M) v and v is primitive.
    So gcd(M v) = gcd(gcd(x, det M), y), which runs Euclid on small numbers only; a
    plain gcd(x, y) of large orbit coordinates is the slowest step of the search."""
    dtype = safe_dtype(vectors, matrices)
    images = vectors.astype(dtype) @ matrices.astype(dtype).transpose(0, 2, 1)  # (G, n, 2)
    images = images.transpose(1, 0, 2).reshape(-1, 2)
    dets = np.array([abs(det(M)) for M in matrices], dtype=dtype)
    x, y = images[:, 0], images[:, 1]
    g = np.gcd(np.gcd(x, np.tile(dets, len(vectors))), y)
    downward = (y < 0) | ((y == 0) & (x < 0))
    return images // np.where(downward, -g, g)[:, None]


def as_tuples(vectors: np.ndarray) -> list[Vec]:
    """Rows as tuples of Python ints."""
    return list(map(tuple, vectors.tolist()))


def as_array(vecs: list[Vec]) -> np.ndarray:
    """List of tuples -> (n, 2) array (object dtype if an entry exceeds int64)."""
    try:
        return np.array(vecs, dtype=np.int64).reshape(-1, 2)
    except OverflowError:
        return np.array(vecs, dtype=object).reshape(-1, 2)
