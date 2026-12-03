"""Symmetries that preserve mortality and the entry bound.

A -> -A per matrix, simultaneous conjugation by a signed permutation matrix (mod +-I)
and transposition (which reverses words).  The conjugations and transpose form a group
of order 8; `TRANSFORMS` lists its elements as functions on (..., 2, 2) arrays.
"""

from __future__ import annotations

import numpy as np

_P = [
    np.array([[1, 0], [0, 1]]),
    np.array([[1, 0], [0, -1]]),  # diag(1, -1)
    np.array([[0, 1], [1, 0]]),  # swap
    np.array([[0, -1], [1, 0]]),  # rotation by 90 degrees
]


def _conj(P):
    return lambda A: P @ A @ P.T  # P orthogonal: P^{-1} = P^T


def _transpose(A):
    return np.swapaxes(A, -1, -2)


TRANSFORMS = [
    (lambda A, f=_conj(P), t=t: f(_transpose(A) if t else A)) for P in _P for t in (False, True)
]


def sign_norm(A: np.ndarray) -> np.ndarray:
    """Representative of {A, -A} whose first nonzero entry (row-major) is positive.
    Works on one (2, 2) matrix or a stack (..., 2, 2)."""
    A = np.asarray(A)
    flatA = A.reshape(-1, 4)
    first = np.argmax(flatA != 0, axis=1)
    s = np.sign(flatA[np.arange(len(flatA)), first])
    s[s == 0] = 1
    return (flatA * s[:, None]).reshape(A.shape)


def sign_classes(bound: int) -> list[tuple[int, int, int, int]]:
    """Nonzero matrices with entries in [-bound, bound], one per pair {A, -A}, sorted,
    as flat tuples."""
    r = np.arange(-bound, bound + 1)
    allm = np.stack(np.meshgrid(r, r, r, r, indexing="ij"), axis=-1).reshape(-1, 4)
    allm = allm[np.any(allm != 0, axis=1)]
    reps = np.unique(sign_norm(allm.reshape(-1, 2, 2)).reshape(-1, 4), axis=0)
    return [tuple(int(x) for x in row) for row in reps]


def transform_table(classes) -> list[list[int]]:
    """table[t][i] = index of sign_norm(TRANSFORMS[t](classes[i]))."""
    index = {A: i for i, A in enumerate(classes)}
    M = np.array(classes, dtype=np.int64).reshape(-1, 2, 2)
    return [[index[tuple(int(x) for x in row)] for row in sign_norm(f(M)).reshape(-1, 4)]
            for f in TRANSFORMS]
