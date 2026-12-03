"""Immortality from a set of residues mod n (Lean: `immortal_of_mod`).

The certificate is a modulus n and a set `residues` of nonzero vectors in (Z/n)^2.
It describes the integer vectors P = {v : v mod n in residues}.  Lean's
`immortal_of_proj_invariant` only needs P to be invariant *up to a nonzero scalar*:
every matrix M must send each v in P to c * v' with c != 0 and v' in P.  Starting from
a vector in P, no product of the matrices can then reach 0, since 0 mod n is not
in `residues`.

Each matrix is seen as one of two kinds of "step":

* invertible  M = c * M'  (c = content of M, M' primitive).  The scalar c is absorbed
  by "up to scalar", so `residues` must be closed under v -> M' v (mod n).
* rank 1      M = u w^T, so M v = (w . v) * u.  The image is always a multiple of u,
  so u mod n must be in `residues`, and the scalar w . v must be nonzero; this holds
  if  w . r != 0 (mod n)  for every residue r.

The search tries n = 2, 3, ... and takes the closure of the seed residues (the start
vector and every u) under the invertible steps.
"""

from __future__ import annotations

from collections import deque

from ..linalg import content, det, flat, primitive_part, rank1_factors


def mod_steps(mats) -> list:
    """Each matrix as ("lin", c, M') with M = c * M', M' primitive (flat tuple), or
    ("rank1", u, w) with M = u w^T.  This is the `Step` list that Lean checks."""
    steps = []
    for M in mats:
        if det(M) == 0:
            u, w = rank1_factors(M)
            steps.append(("rank1", u, w))
        else:
            steps.append(("lin", content(M), flat(primitive_part(M))))
    return steps


def mod_cert(mats, start, max_modulus=32, max_residues=150):
    """Smallest n <= max_modulus with a valid residue set of size <= max_residues.
    Returns (n, sorted residues, steps) or None."""
    steps = mod_steps(mats)
    images = [step[1] for step in steps if step[0] == "rank1"]  # the u's
    kernel_forms = [step[2] for step in steps if step[0] == "rank1"]  # the w's
    primitive_parts = [step[2] for step in steps if step[0] == "lin"]  # the M''s, flat
    for n in range(2, max_modulus + 1):
        seeds = [(start[0] % n, start[1] % n)] + [(u[0] % n, u[1] % n) for u in images]
        if (0, 0) in seeds:
            continue
        residues = set(seeds)
        queue = deque(residues)
        valid = True
        while queue and valid:
            x, y = queue.popleft()
            # rank-1 steps: the scalar w . v must be nonzero, ensured by w . r != 0 mod n
            if any((w[0] * x + w[1] * y) % n == 0 for w in kernel_forms):
                valid = False
                break
            # invertible steps: residues must be closed under M' and avoid 0
            for a, b, c, d in primitive_parts:
                image = ((a * x + b * y) % n, (c * x + d * y) % n)
                if image == (0, 0):
                    valid = False
                    break
                if image not in residues:
                    residues.add(image)
                    queue.append(image)
            if len(residues) > max_residues:
                valid = False
        if valid:
            return n, sorted(residues), steps
    return None


def run(prob, orbit, **_) -> dict | None:
    found = mod_cert(prob.mats, tuple(prob.start))
    if found is None:
        return None
    modulus, residues, steps = found
    return {"status": "immortal", "method": "mod",
            "cert": {"kind": "mod", "n": modulus, "start": prob.start, "residues": residues,
                     "steps": steps}}
