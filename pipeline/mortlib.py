"""Exact algebra + certificate search for mortality of small sets of 2x2 integer matrices.

Matrices are tuples (a, b, c, d) meaning [[a, b], [c, d]] acting on column vectors.

Key reduction (2x2 only)
------------------------
A rank-1 matrix factors as A = u w^T (u primitive), so A v = (w . v) u.  Invertible
matrices never create a zero product by themselves, and a product containing two
rank-1 factors A_j ... X ... A_i (X a product of invertibles) is zero iff
w_j . (X u_i) = 0.  Hence, with R = rank-1 matrices and G = invertible ones:

    mortal  <=>  0 in S,  or  some direction in the G-orbit of {[u_i]} lies in some
                 kernel line ker A_j = w_j^perp.

So the whole problem lives on the projective line RP^1: forward orbit of the image
directions U under G versus the finite set K of kernel directions.

Immortality certificates are sets P of nonzero integer vectors, invariant under
every matrix (see `immortal_of_invariant` in Lean).  We produce:

* ``all_invertible`` : no singular matrix, P = Z^2 \\ {0}.
* ``lines``          : the forward orbit of U is finite and avoids K; P = union of lines.
* ``colines``        : the backward orbit F of K under G is finite and misses U;
                       P = Z^2 minus the lines of F.
* ``arcs``           : P = finitely many orbit lines + double cones (arcs of RP^1)
                       absorbing the orbit tail, found by hull + widening.
* ``mod``            : a set O of residue vectors mod n, closed under S, without 0.

Mortal words come from the forward BFS (``orbit_bfs``) or, when its node budget runs
out, from a bidirectional search (``mitm``): forward from U under G, backward from K
under adj(G), meeting in the middle.  It reaches about twice the word length for the
same number of nodes.

Cone-type certificates are emitted as a disjunction of "pieces", each a conjunction
of linear atoms  cx*x + cy*y  REL  0  with REL in {>=, >, =, !=}.
"""

from __future__ import annotations

import math
import random
from collections import deque
from functools import lru_cache
from math import gcd

Mat = tuple[int, int, int, int]
Vec = tuple[int, int]

# --------------------------------------------------------------------------- basics


def mul(A: Mat, B: Mat) -> Mat:
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def prod(word: list[int], mats: list[Mat]) -> Mat:
    P: Mat = (1, 0, 0, 1)
    for i in word:
        P = mul(P, mats[i])
    return P


def det(A: Mat) -> int:
    return A[0] * A[3] - A[1] * A[2]


def act(A: Mat, v: Vec) -> Vec:
    return (A[0] * v[0] + A[1] * v[1], A[2] * v[0] + A[3] * v[1])


def adj(A: Mat) -> Mat:
    """Adjugate: A^{-1} up to the scalar det A (same projective action)."""
    return (A[3], -A[1], -A[2], A[0])


def cross(p: Vec, q: Vec) -> int:
    return p[0] * q[1] - p[1] * q[0]


def dot(p: Vec, q: Vec) -> int:
    return p[0] * q[0] + p[1] * q[1]


def neg(v: Vec) -> Vec:
    return (-v[0], -v[1])


def prim(v: Vec) -> Vec:
    g = gcd(abs(v[0]), abs(v[1]))
    return (v[0] // g, v[1] // g)


def dnorm(v: Vec) -> Vec:
    """Normal form of the line through v (primitive, upper half-plane)."""
    v = prim(v)
    return v if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else neg(v)


def sign_norm(A: Mat) -> Mat:
    """Mortality is unchanged by A -> -A; pick the representative with first nonzero > 0."""
    for x in A:
        if x:
            return A if x > 0 else (-A[0], -A[1], -A[2], -A[3])
    return A


def rank1(A: Mat) -> tuple[Vec, Vec]:
    """For rank-1 A return (u, w) with A = u w^T, u primitive."""
    cols = [(A[0], A[2]), (A[1], A[3])]
    nz = cols[0] if cols[0] != (0, 0) else cols[1]
    u = prim(nz)

    def lam(c: Vec) -> int:
        return c[0] // u[0] if u[0] else c[1] // u[1]

    return u, (lam(cols[0]), lam(cols[1]))


# --------------------------------------------------------------------------- symmetry

# Simultaneous conjugation by the signed permutation matrices (mod +-I) and the
# transpose (reverses words) both preserve mortality and the entry bound.
_CONJ = [
    lambda A: A,
    lambda A: (A[0], -A[1], -A[2], A[3]),  # diag(1,-1)
    lambda A: (A[3], A[2], A[1], A[0]),  # swap
    lambda A: (A[3], -A[2], -A[1], A[0]),  # rotation by 90 degrees
]
TRANSFORMS = [
    (lambda A, f=f, t=t: f((A[0], A[2], A[1], A[3]) if t else A)) for f in _CONJ for t in (False, True)
]


# --------------------------------------------------------------------------- orbit search


class Orbit:
    """BFS over directions [X u_i], X a word over the invertible matrices."""

    def __init__(self, mats, sing, inv, max_depth, max_nodes):
        self.nodes: dict[Vec, tuple[int, Vec | None, int | None, int]] = {}
        self.hit: list[int] | None = None
        self.closed = False
        order: deque[Vec] = deque()
        for i in sing:
            u, _ = rank1(mats[i])
            d = dnorm(u)
            if d not in self.nodes:
                self.nodes[d] = (0, None, None, i)
                order.append(d)
        kers = [(j, rank1(mats[j])[1]) for j in sing]
        self.order: list[Vec] = []
        while order:
            d = order.popleft()
            self.order.append(d)
            for j, w in kers:
                if dot(w, d) == 0:
                    self.hit = [j] + self.path(d)
                    return
            depth = self.nodes[d][0]
            if depth >= max_depth:
                continue
            for gi in inv:
                e = dnorm(act(mats[gi], d))
                if e not in self.nodes:
                    if len(self.nodes) >= max_nodes:
                        return
                    self.nodes[e] = (depth + 1, d, gi, -1)
                    order.append(e)
        self.closed = all(self.nodes[d][0] < max_depth for d in self.order)

    def path(self, d: Vec) -> list[int]:
        """Word [g_m, ..., g_1, i] with d = [g_m ... g_1 u_i] (left-to-right product)."""
        word = []
        while True:
            depth, parent, gi, origin = self.nodes[d]
            if parent is None:
                return word + [origin]
            word.append(gi)
            d = parent


def backward_orbit(mats, inv, kdirs, max_nodes=8) -> set[Vec] | None:
    F = set(kdirs)
    queue = deque(F)
    while queue:
        d = queue.popleft()
        for gi in inv:
            e = dnorm(act(adj(mats[gi]), d))
            if e not in F:
                F.add(e)
                if len(F) > max_nodes:
                    return None
                queue.append(e)
    return F


def mitm_word(mats, sing, inv, max_nodes=30000) -> list[int] | None:
    """Bidirectional orbit search.  Forward: directions [Y u_i], Y a word over G.  Backward:
    directions [adj(Z) k_j], k_j = ker A_j.  A common direction d means Z Y u_i ~ Z adj(Z) k_j
    = det(Z) k_j, so A_j Z Y A_i = 0.  Expands the smaller frontier one level at a time and
    stops at the first meeting; returns a left-to-right word, or None when a side's node
    budget runs out or both orbits close without meeting."""
    fwd: dict[Vec, tuple] = {}
    bwd: dict[Vec, tuple] = {}
    for i in sing:
        fwd.setdefault(dnorm(rank1(mats[i])[0]), ("root", i))
    for j in sing:
        w = rank1(mats[j])[1]
        bwd.setdefault(dnorm((-w[1], w[0])), ("root", j))

    def unwind(tree, d):  # [g_m, ..., g_1], root index
        out = []
        while tree[d][0] != "root":
            d, gi = tree[d]
            out.append(gi)
        return out, tree[d][1]

    def word_at(d):
        f, i = unwind(fwd, d)
        b, j = unwind(bwd, d)
        return [j] + b[::-1] + f + [i]

    for d in fwd:
        if d in bwd:
            return word_at(d)
    gens = {"f": [(g, mats[g]) for g in inv], "b": [(g, adj(mats[g])) for g in inv]}
    front = {"f": list(fwd), "b": list(bwd)}
    trees = {"f": (fwd, bwd), "b": (bwd, fwd)}
    while front["f"] or front["b"]:
        side = "f" if (front["f"] and (len(front["f"]) <= len(front["b"]) or not front["b"])) else "b"
        mine, other = trees[side]
        nxt = []
        for d in front[side]:
            for gi, g in gens[side]:
                e = dnorm(act(g, d))
                if e in mine:
                    continue
                mine[e] = (d, gi)
                if e in other:
                    return word_at(e)
                if len(mine) >= max_nodes:
                    return None
                nxt.append(e)
        front[side] = nxt  # an empty side is a closed orbit; the other keeps probing it
    return None


# --------------------------------------------------------------------------- arcs on RP^1

# Arc = (p, q, p_open, q_open): the double cone +-{a p + b q : a, b >= 0}, cross(p, q) > 0,
# or a single line when p == q.


def in_arc(v: Vec, arc) -> bool:
    p, q, po, qo = arc
    if p == q:
        return cross(p, v) == 0
    for s in (v, neg(v)):
        c1, c2 = cross(p, s), cross(s, q)
        if (c1 > 0 or (c1 == 0 and not po)) and (c2 > 0 or (c2 == 0 and not qo)):
            return True
    return False


def _in_closed(v: Vec, P: Vec, Q: Vec) -> bool:
    return cross(P, v) >= 0 and cross(v, Q) >= 0


def arc_image(g: Mat, arc):
    p, q, po, qo = arc
    gp, gq = act(g, p), act(g, q)
    if p == q:
        return (gp, gp, False, False)
    return (gp, gq, po, qo) if det(g) > 0 else (gq, gp, qo, po)


def arc_sub(A, B) -> bool:
    p, q, po, qo = A
    P, Q, Po, Qo = B
    if p == q:
        return in_arc(p, B)
    if P == Q:
        return False
    for sp, sq in ((p, q), (neg(p), neg(q))):
        if _in_closed(sp, P, Q) and _in_closed(sq, P, Q):
            if Po and cross(P, sp) == 0 and not po:
                return False
            if Qo and cross(sq, Q) == 0 and not qo:
                return False
            return True
    return False


def make_arc(p: Vec, q: Vec, po=False, qo=False):
    if cross(p, q) == 0:
        return (dnorm(p), dnorm(p), False, False)
    if cross(p, q) < 0:
        q = neg(q)
    return (p, q, po, qo)


def check_arcs(arcs, U, K, mats, inv) -> bool:
    if not arcs:
        return False
    if any(in_arc(k, a) for k in K for a in arcs):
        return False
    if not all(any(in_arc(u, a) for a in arcs) for u in U):
        return False
    for gi in inv:
        for a in arcs:
            im = arc_image(mats[gi], a)
            if not any(arc_sub(im, b) for b in arcs):
                return False
    return True


def _ang(v) -> float:
    return math.atan2(v[1], v[0]) % math.pi


def irrational_rotation(g: Mat) -> bool:
    """g acts on RP^1 like an irrational rotation: elliptic (tr^2 < 4 det) and of infinite
    projective order (finite order <=> tr^2 / det in {0, 1, 2, 3}).  Every orbit is then
    dense and no proper closed invariant set exists, so arc certificates cannot exist."""
    tr2, dt = (g[0] + g[3]) ** 2, det(g)
    return tr2 < 4 * dt and tr2 not in (0, dt, 2 * dt, 3 * dt)


@lru_cache(maxsize=1 << 16)
def _rational_dir(phi: float, tol: float) -> Vec | None:
    c, s = math.cos(phi), math.sin(phi)
    scale = 1
    while scale < 2**40:
        v = (round(c * scale), round(s * scale))
        if v != (0, 0):
            err = abs((_ang(v) - phi + math.pi / 2) % math.pi - math.pi / 2)
            if err < tol:
                return prim(v)
        scale *= 2
    return None


def fixed_dirs(mats, inv) -> set[Vec]:
    """Rational eigendirections of the invertible generators and their pairwise products."""
    gens = [mats[i] for i in inv]
    out: set[Vec] = set()
    for g in gens + [mul(a, b) for a in gens for b in gens]:
        a, b, c, d = g
        tr, disc = a + d, (a + d) ** 2 - 4 * det(g)
        if disc < 0 or math.isqrt(disc) ** 2 != disc or (b == 0 and c == 0 and a == d):
            continue
        r = math.isqrt(disc)
        for lam in {(tr + r) // 2, (tr - r) // 2}:
            for v in ((b, lam - a), (lam - d, c)):
                if v != (0, 0):
                    out.add(dnorm(v))
                    break
    return out


_MODES = [("w", "w"), ("s", "w"), ("w", "s"), ("s", "s"), ("k", "w"), ("w", "k"),
          ("k", "s"), ("s", "k"), ("k", "k")]
_WIDEN = (0.0, 0.02, 0.1, 0.3, 0.6, 0.9)


def search_arcs(orbit: Orbit, U, K, mats, inv, max_head=10, max_lines=32):
    """Invariant union of arcs: early orbit points as single lines, plus, inside each
    component of RP^1 \\ K, one arc around the orbit tail.  Each arc end is the
    extreme orbit point widened towards the component boundary (w), snapped to a
    rational fixed direction (s), or the open kernel direction itself (k)."""
    kang = sorted({(_ang(k), k) for k in K})
    m = len(kang)
    comps = []
    for j in range(m):
        k0, kv0 = kang[j]
        k1, kv1 = kang[(j + 1) % m] if m > 1 else (k0 + math.pi, kv0)
        comps.append((k0, kv0, kv1, (k1 - k0) % math.pi or math.pi))

    def locate(v):
        th = _ang(v)
        for j, (k0, _, _, L) in enumerate(comps):
            off = (th - k0) % math.pi
            if 0 < off < L:
                return j, off
        return None

    special: dict[int, list] = {}
    for f in fixed_dirs(mats, inv):
        loc = locate(f)
        if loc:
            special.setdefault(loc[0], []).append((loc[1], f))

    def end(j, off, d, mode, t, lower):
        k0, kv0, kv1, L = comps[j]
        if mode == "k":
            return (kv0 if lower else kv1), True
        if mode == "s":
            cand = [(o, f) for o, f in special.get(j, []) if (o <= off if lower else o >= off)]
            if cand:
                return (max(cand) if lower else min(cand))[1], False
        if t == 0.0:
            return d, False
        if lower:
            v = _rational_dir(k0 + off * (1 - t), off * t / 2)
        else:
            v = _rational_dir(k0 + off + (L - off) * t, (L - off) * t / 2)
        return v, False

    # locate every orbit point once: (depth, component, offset, direction)
    pts = sorted((info[0], *loc, d) for d, info in orbit.nodes.items() if (loc := locate(d)))
    maxd = pts[-1][0] if pts else 0
    tried = set()
    for head in range(0, min(maxd, max_head) + 1):
        heads = [p[3] for p in pts if p[0] < head]
        if len(heads) > 8 * max_lines:  # bound the work; few of these survive absorption
            break
        tail: dict[int, list] = {}  # component -> [(lo, dlo), (hi, dhi)] hull of the tail
        for dep, j, off, d in pts:
            if dep >= head:
                h = tail.get(j)
                if h is None:
                    tail[j] = [(off, d), (off, d)]
                elif off < h[0][0]:
                    h[0] = (off, d)
                elif off > h[1][0]:
                    h[1] = (off, d)
        for lm, um in _MODES:
            for t in _WIDEN:
                arcs = []
                for j, (lo, hi) in tail.items():
                    p, po = end(j, lo[0], lo[1], lm, t, True)
                    q, qo = end(j, hi[0], hi[1], um, t, False)
                    if p is None or q is None or (m == 1 and po and qo):
                        arcs = None
                        break
                    arcs.append(make_arc(p, q, po, qo))
                if not arcs:
                    continue
                lines = [(d, d, False, False) for d in heads if not any(in_arc(d, a) for a in arcs)]
                if len(lines) > max_lines:  # more single lines than a Lean proof should carry
                    continue
                arcs += lines
                key = tuple(sorted(arcs))
                if key in tried:
                    continue
                tried.add(key)
                if check_arcs(arcs, U, K, mats, inv):
                    return arcs
    return None


# --------------------------------------------------------------------------- certificates


def atoms_for_arc(arc):
    """Pieces (list of conjunctions of atoms (cx, cy, rel)) describing the arc's lines."""
    p, q, po, qo = arc
    if p == q:
        return [[(-p[1], p[0], "=")]]
    r1 = ">" if po else ">="
    r2 = ">" if qo else ">="
    a1 = (-p[1], p[0])  # cross(p, v)
    a2 = (q[1], -q[0])  # cross(v, q)
    return [
        [(a1[0], a1[1], r1), (a2[0], a2[1], r2)],
        [(-a1[0], -a1[1], r1), (-a2[0], -a2[1], r2)],
    ]


def content(A: Mat) -> int:
    return gcd(gcd(abs(A[0]), abs(A[1])), gcd(abs(A[2]), abs(A[3]))) or 1


def prim_part(A: Mat) -> Mat:
    c = content(A)
    return (A[0] // c, A[1] // c, A[2] // c, A[3] // c)


def mod_steps(mats) -> list:
    """Projective description used by the Lean mod lemma: each matrix is either
    ("lin", c, M') with M = c * M' (M' primitive) or ("rank1", u, w) with M = u w^T."""
    out = []
    for A in mats:
        if det(A) == 0:
            u, w = rank1(A)
            out.append(("rank1", u, w))
        else:
            out.append(("lin", content(A), prim_part(A)))
    return out


def mod_cert(mats, start: Vec, nmax=32, omax=150):
    """Residue set O mod n with 0 not in O, closed under each primitive invertible part,
    containing the image u of every rank-1 step and never hitting its kernel (w.r != 0)."""
    steps = mod_steps(mats)
    for n in range(2, nmax + 1):
        s0 = (start[0] % n, start[1] % n)
        seeds = [s0] + [(u[0] % n, u[1] % n) for kind, u, _ in steps if kind == "rank1"]
        if (0, 0) in seeds:
            continue
        O = set(seeds)
        queue = deque(O)
        ok = True
        while queue and ok:
            v = queue.popleft()
            for kind, x, A in steps:
                if kind == "rank1":
                    if (A[0] * v[0] + A[1] * v[1]) % n == 0:
                        ok = False
                        break
                    continue
                w = ((A[0] * v[0] + A[1] * v[1]) % n, (A[2] * v[0] + A[3] * v[1]) % n)
                if w == (0, 0):
                    ok = False
                    break
                if w not in O:
                    O.add(w)
                    queue.append(w)
            if len(O) > omax:
                ok = False
        if ok:
            return n, sorted(O), steps
    return None


def numeric_tag(mats, seed=0, nvec=1000, depth=40, eps=1e-3) -> tuple[str, float]:
    """Spec's floating-point semi-invariant filter (heuristic only, never a proof).

    Push random unit vectors through random words; record the smallest per-step
    contraction |M v| / (||M|| |v|).  Near-zero means some word nearly kills a vector."""
    rng = random.Random(seed)
    norms = [math.sqrt(sum(x * x for x in A)) or 1.0 for A in mats]
    worst = 1.0
    for _ in range(nvec):
        th = rng.uniform(0, math.pi)
        x, y = math.cos(th), math.sin(th)
        for _ in range(depth):
            i = rng.randrange(len(mats))
            A = mats[i]
            nx, ny = A[0] * x + A[1] * y, A[2] * x + A[3] * y
            r = math.hypot(nx, ny)
            worst = min(worst, r / norms[i])
            if r == 0:
                return "stagnant", 0.0
            x, y = nx / r, ny / r
    return ("likely_immortal" if worst > eps else "stagnant"), worst


def classify(mats: list[Mat], max_depth=40, max_nodes=4000, mitm_nodes=30000) -> dict:
    """Return a result record: status mortal / immortal / holdout plus witness."""
    n = len(mats)
    if (0, 0, 0, 0) in mats:
        return {"status": "mortal", "method": "zero", "word": [mats.index((0, 0, 0, 0))]}
    sing = [i for i in range(n) if det(mats[i]) == 0]
    inv = [i for i in range(n) if det(mats[i]) != 0]
    if not sing:
        return {"status": "immortal", "method": "all_invertible",
                "cert": {"kind": "cone", "start": [1, 0], "pieces": [[]]}}

    orbit = Orbit(mats, sing, inv, max_depth, max_nodes)
    if orbit.hit is not None:
        word = orbit.hit
        assert prod(word, mats) == (0, 0, 0, 0), (mats, word)
        return {"status": "mortal", "method": "orbit_bfs", "word": word}

    U = [dnorm(rank1(mats[i])[0]) for i in sing]
    K = sorted({dnorm((-rank1(mats[j])[1][1], rank1(mats[j])[1][0])) for j in sing})
    start = list(rank1(mats[sing[0]])[0])

    if orbit.closed:
        pieces = [[(-d[1], d[0], "=")] for d in orbit.order]
        return {"status": "immortal", "method": "lines",
                "cert": {"kind": "cone", "start": start, "pieces": pieces}}

    F = backward_orbit(mats, inv, K)
    if F is not None and not (F & set(U)):
        piece = [(-f[1], f[0], "!=") for f in sorted(F)]
        return {"status": "immortal", "method": "colines",
                "cert": {"kind": "cone", "start": start, "pieces": [piece]}}

    arcs = None if any(irrational_rotation(mats[g]) for g in inv) else search_arcs(orbit, U, K, mats, inv)
    if arcs is not None:
        pieces = [pc for a in arcs for pc in atoms_for_arc(a)]
        return {"status": "immortal", "method": "arcs",
                "cert": {"kind": "cone", "start": start, "pieces": pieces}}

    mc = mod_cert(mats, tuple(start))
    if mc is not None:
        nmod, O, steps = mc
        return {"status": "immortal", "method": "mod",
                "cert": {"kind": "mod", "n": nmod, "start": start, "residues": O, "steps": steps}}

    if mitm_nodes:
        word = mitm_word(mats, sing, inv, mitm_nodes)
        if word is not None:
            assert prod(word, mats) == (0, 0, 0, 0), (mats, word)
            return {"status": "mortal", "method": "mitm", "word": word}

    tag, worst = numeric_tag(mats)
    return {"status": "holdout", "method": "numeric", "numeric": tag, "min_ratio": worst,
            "orbit_nodes": len(orbit.nodes)}
