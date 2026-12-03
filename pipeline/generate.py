#!/usr/bin/env python3
"""Enumerate sets of K small 2x2 integer matrices and classify their mortality.

Only sets with at least one singular (rank-1) matrix are enumerated.  A set of
invertible matrices is trivially immortal: every product has det != 0.

Stages (per canonical set):
  1. mortal filter   : BFS over the projective orbit, depth <= --max-depth;
                       a hit yields an explicit word whose product is exactly 0
                       (later, before declaring a holdout, a bidirectional search with
                       --mitm-nodes per side looks for longer words)
  2. immortal certs  : finite orbit lines, finite backward orbit, invariant arcs
                       (cones), invariant residue sets mod n
  3. holdout         : whatever is left (status `holdout`, method `unresolved`)

Symmetry reduction: A -> -A per matrix, simultaneous conjugation by signed
permutation matrices, and transposition all preserve mortality and the entry bound,
so only one representative per orbit is classified.  `weight` records how many raw
sets (unordered, K distinct nonzero matrices, no pair {A, -A}) each representative
stands for.  The zero matrix is left out: any set containing it is trivially mortal,
and without it every sign class has exactly two members, so a weight is the orbit
size times 2^K.  Being singular is preserved by every symmetry, so the filter is
applied to raw sets before canonicalisation.

Usage:  python3 pipeline/generate.py --bound 2 --k 2 3 --out out
        python3 pipeline/generate.py --k 3 --rerun-holdouts   # reclassify only holdouts
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mort import classify  # noqa: E402
from mort.symmetry import sign_classes, transform_table  # noqa: E402


_CLASSES: list[tuple] = []
_TABLE: list[list[int]] = []
_SINGULAR: set[int] = set()  # indices of the rank-1 classes (det == 0)


def _init(bound: int):
    global _CLASSES, _TABLE, _SINGULAR
    _CLASSES = sign_classes(bound)
    _TABLE = transform_table(_CLASSES)
    _SINGULAR = {i for i, (a, b, c, d) in enumerate(_CLASSES) if a * d - b * c == 0}


def _canon(combo: tuple[int, ...]) -> tuple[int, ...]:
    return min(tuple(sorted(t[i] for i in combo)) for t in _TABLE)


def _count_chunk(args) -> Counter:
    first, k = args
    n = len(_CLASSES)
    cnt: Counter = Counter()
    for rest in itertools.combinations(range(first + 1, n), k - 1):
        combo = (first,) + rest
        if _SINGULAR.isdisjoint(combo):  # all invertible: immortal, not enumerated
            continue
        cnt[_canon(combo)] += 1
    return cnt


def _classify(args):
    combo, opts = args
    mats = [_CLASSES[i] for i in combo]
    t = time.perf_counter()
    rec = classify(mats, **opts)
    rec["seconds"] = round(time.perf_counter() - t, 4)
    return combo, rec


def run(bound: int, k: int, out: str, workers: int, opts: dict) -> dict:
    t0 = time.time()
    _init(bound)
    n = len(_CLASSES)
    print(f"[K={k}] {n} sign classes of nonzero matrices with entries in [-{bound},{bound}], "
          f"{len(_SINGULAR)} of them rank 1", flush=True)
    counts: Counter = Counter()
    with Pool(workers, initializer=_init, initargs=(bound,)) as pool:
        for c in pool.imap_unordered(_count_chunk, [(f, k) for f in range(n)]):
            counts.update(c)
        reps = sorted(counts)
        print(f"[K={k}] {sum(counts.values())} sets of distinct sign classes with a rank-1 matrix -> "
              f"{len(reps)} canonical representatives ({time.time() - t0:.1f}s)", flush=True)

        os.makedirs(out, exist_ok=True)
        path = os.path.join(out, f"K{k}_results.jsonl")
        stats: Counter = Counter()
        wstats: Counter = Counter()
        done = 0
        with open(path, "w") as fh:
            jobs = ((c, opts) for c in reps)
            for idx, (combo, rec) in enumerate(pool.imap(_classify, jobs, chunksize=256)):
                rec = {"id": f"K{k}_{idx:07d}", "mats": [list(_CLASSES[i]) for i in combo],
                       "weight": counts[combo] * 2**k, **rec}
                fh.write(json.dumps(rec) + "\n")
                key = rec["status"] + ":" + rec["method"]
                stats[key] += 1
                wstats[key] += rec["weight"]
                done += 1
                if done % 50000 == 0:
                    print(f"  ... {done}/{len(reps)}", flush=True)

    summary = _summary(k, bound, len(reps), stats, wstats, t0)
    print(json.dumps(summary, indent=2), flush=True)
    return summary


def _summary(k, bound, reps, stats, wstats, t0) -> dict:
    return {"k": k, "bound": bound, "representatives": reps,
               "raw_sets": sum(wstats.values()), "by_method": dict(sorted(stats.items())),
            "by_method_raw": dict(sorted(wstats.items())), "seconds": round(time.time() - t0, 1)}


def _reclassify(args):
    mats, opts = args
    t = time.perf_counter()
    rec = classify([tuple(A) for A in mats], **opts)
    rec["seconds"] = round(time.perf_counter() - t, 4)
    return rec


def rerun_holdouts(bound: int, k: int, out: str, workers: int, opts: dict) -> dict:
    """Reclassify only the holdout records of an existing K{k}_results.jsonl (same ids),
    streaming so the large file is never held in memory, and recompute its summary."""
    t0 = time.time()
    path = os.path.join(out, f"K{k}_results.jsonl")
    todo = []
    with open(path) as fh:
        for n, line in enumerate(fh):
            if '"status": "holdout"' in line:
                todo.append((n, json.loads(line)["mats"]))
    print(f"[K={k}] re-running {len(todo)} holdouts", flush=True)
    new = {}
    with Pool(workers) as pool:
        for (n, _), rec in zip(todo, pool.imap(_reclassify, ((m, opts) for _, m in todo), chunksize=16)):
            new[n] = rec
            if len(new) % 2000 == 0:
                print(f"  ... {len(new)}/{len(todo)}", flush=True)
    stats: Counter = Counter()
    wstats: Counter = Counter()
    reps = 0
    with open(path) as src, open(path + ".tmp", "w") as dst:
        for n, line in enumerate(src):
            rec = json.loads(line)
            if n in new:
                rec = {"id": rec["id"], "mats": rec["mats"], "weight": rec["weight"], **new[n]}
                line = json.dumps(rec) + "\n"
            dst.write(line)
            key = rec["status"] + ":" + rec["method"]
            stats[key] += 1
            wstats[key] += rec["weight"]
            reps += 1
    os.replace(path + ".tmp", path)
    summary = _summary(k, bound, reps, stats, wstats, t0)
    print(json.dumps(summary, indent=2), flush=True)
    return summary


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--bound", type=int, default=2, help="entries range over [-bound, bound]")
    ap.add_argument("--k", type=int, nargs="+", default=[2, 3], help="set sizes to enumerate")
    ap.add_argument("--out", default="out")
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1),
                    help="worker processes (default 4; keep low on small machines)")
    ap.add_argument("--max-depth", type=int, default=40, help="mortal BFS word-length limit")
    ap.add_argument("--max-nodes", type=int, default=4000, help="mortal BFS node budget")
    ap.add_argument("--mitm-nodes", type=int, default=30000,
                    help="bidirectional mortal search budget per side (0 disables)")
    ap.add_argument("--rerun-holdouts", action="store_true",
                    help="reclassify only the holdouts of existing results files")
    a = ap.parse_args()
    opts = {"max_depth": a.max_depth, "max_nodes": a.max_nodes, "mitm_nodes": a.mitm_nodes}
    step = rerun_holdouts if a.rerun_holdouts else run
    new = {s["k"]: s for s in (step(a.bound, k, a.out, a.workers, opts) for k in a.k)}
    spath = os.path.join(a.out, "summary.json")
    old = json.load(open(spath)) if os.path.exists(spath) else []
    merged = [new.pop(s["k"], s) for s in old] + list(new.values())
    with open(spath, "w") as fh:
        json.dump(sorted(merged, key=lambda s: s["k"]), fh, indent=2)


if __name__ == "__main__":
    main()
