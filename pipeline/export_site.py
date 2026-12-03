#!/usr/bin/env python3
"""Export a small, curated slice of the K = 3 results for the static site (site/).

Writes
  site/data/site.json      stats, worked examples per method, warm-up puzzles, mortal words
  site/data/holdouts.json  every holdout set (the "try it" puzzles), compact rows
  site/data/preamble.lean  Mortality/Basic.lean + Tactic.lean, inlined, so that a snippet plus
                           this preamble is one self-contained file for the Lean playground

Every curated record carries `lean`: its proof exactly as `emit_lean.py --prove` writes it.

The site never reads out/K3_results.jsonl itself (it is large and not committed), so run
this again whenever the results change:

  python3 pipeline/export_site.py out/K3_results.jsonl
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emit_lean import emit_object  # noqa: E402
from mort.rp1 import irrational_rotation  # noqa: E402
from mort.symmetry import sign_classes  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def det(m) -> int:
    return m[0] * m[3] - m[1] * m[2]


def is_scalar(m) -> bool:
    return m[1] == 0 and m[2] == 0 and m[0] == m[3]


def size(rec) -> int:
    """How busy a set looks: sum of |entries|."""
    return sum(abs(x) for m in rec["mats"] for x in m)


def shape_ok(rec) -> bool:
    """One rank-1 matrix and two non-scalar invertible ones: the shape every holdout has,
    and the easiest to picture (one image line, one kernel line, two motions)."""
    dets = [det(m) for m in rec["mats"]]
    return dets.count(0) == 1 and all(not is_scalar(m) for m, d in zip(rec["mats"], dets) if d)


def uses_all(rec) -> bool:
    return len(set(rec["word"])) == len(rec["mats"])


def runs(word) -> int:
    return 1 + sum(a != b for a, b in zip(word, word[1:]))


def grammar_size(word) -> int:
    """Rough size of a powers + repeated-pairs grammar (what the site's DAG view builds)."""
    seq = [(w,) for w in word]
    rules = 0
    while True:
        out = []  # run-length encode
        for s in seq:
            if out and out[-1][0] == s:
                out[-1][1] += 1
            else:
                out.append([s, 1])
        rules += sum(1 for _, k in {(s, k) for s, k in map(tuple, out) if k > 1})
        seq = [s if k == 1 else ("pow", s, k) for s, k in out]
        pairs = Counter()
        i = 0
        while i + 1 < len(seq):
            pairs[(seq[i], seq[i + 1])] += 1
            i += 1
        best = max(pairs.items(), key=lambda kv: kv[1], default=(None, 0))
        if best[1] < 2:
            return rules + len(seq)
        pair, new, i = best[0], [], 0
        while i < len(seq):
            if i + 1 < len(seq) and (seq[i], seq[i + 1]) == pair:
                new.append(("pair",) + pair)
                i += 2
            else:
                new.append(seq[i])
                i += 1
        seq = new
        rules += 1


def lean_snippet(rec) -> str:
    """The record's Lean proof, without the module header (the site adds the preamble)."""
    return emit_object(rec, prove=True).strip() + "\n"


def slim(rec, **extra) -> dict:
    out = {"id": rec["id"], "mats": rec["mats"], "weight": rec["weight"], "method": rec["method"]}
    for key in ("word", "cert"):
        if key in rec:
            out[key] = rec[key]
    out["lean"] = lean_snippet(rec)
    out.update(extra)
    return out


def preamble() -> str:
    """Mortality/Basic.lean and Mortality/Tactic.lean as one import-free block."""
    parts = []
    for name in ("Basic", "Tactic"):
        with open(os.path.join(ROOT, "Mortality", name + ".lean")) as fh:
            parts.append("".join(l for l in fh if not l.startswith("import ")).strip())
    return "\n\n".join(parts) + "\n\nopen Mortality\n"


# The determinant card's example: invertible matrices send nonzero vectors to nonzero vectors,
# which is the cone certificate with a single empty piece (P = all nonzero vectors).
DET_EXAMPLE = {"id": "Determinant_example", "mats": [[1, 1, 0, 1], [0, -1, 1, 0], [2, 1, 0, 1]],
               "status": "immortal", "method": "all_invertible",
               "cert": {"kind": "cone", "start": [1, 0], "pieces": [[]]}}

HAND_PROOF = "Scratch/K3_0300641.lean"


def hand_snippet() -> str:
    """The hand-proved holdout, renamed out of the `Mortality.` namespace."""
    with open(os.path.join(ROOT, HAND_PROOF)) as fh:
        text = "".join(l for l in fh if not l.startswith("import "))
    return text.replace("Mortality.K3_", "K3_").strip() + "\n"


def pick(cands, key, n):
    return [slim(r) for r in sorted(cands, key=key)[:n]]


def cone_atoms(rec):
    return [a for p in rec["cert"]["pieces"] for a in p]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", nargs="?", default=os.path.join(ROOT, "out", "K3_results.jsonl"))
    ap.add_argument("--out", default=os.path.join(ROOT, "site", "data"))
    ap.add_argument("--bound", type=int, default=2)
    a = ap.parse_args()

    by_method: dict[str, list] = defaultdict(list)
    holdouts = []
    reps, raw = Counter(), Counter()
    k = None
    with open(a.results) as fh:
        for line in fh:
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:  # a truncated last line of a run in progress
                continue
            k = len(rec["mats"])
            key = rec["method"]
            reps[key] += 1
            raw[key] += rec["weight"]
            if rec["status"] == "holdout":
                holdouts.append(rec)
                continue
            if key == "all_invertible":
                continue
            # keep only the candidates the curation below can use, to bound memory
            if key in ("orbit_bfs", "mitm"):
                if shape_ok(rec) and uses_all(rec) and len(rec["word"]) >= 4:
                    by_method[key].append(rec)
            elif shape_ok(rec):
                by_method[key].append(rec)

    # Sets that are all invertible are immortal by the determinant and may not be in the file.
    total_raw = math.comb(len(sign_classes(a.bound)), k) * 2**k
    if total_raw > sum(raw.values()):
        raw["all_invertible"] += total_raw - sum(raw.values())

    ex = {}
    # mortal: a short word that uses all three matrices
    bfs = by_method["orbit_bfs"]
    ex["orbit_bfs"] = pick([r for r in bfs if 5 <= len(r["word"]) <= 8], lambda r: (size(r), r["id"]), 6)
    # finite orbit: a few lines, not just one
    ex["lines"] = pick([r for r in by_method["lines"] if 2 <= len(r["cert"]["pieces"]) <= 4],
                       lambda r: (-len(r["cert"]["pieces"]), size(r), r["id"]), 6)
    ex["colines"] = pick([r for r in by_method["colines"] if 2 <= len(cone_atoms(r)) <= 4],
                         lambda r: (size(r), r["id"]), 6)

    def arc_score(r):
        atoms = cone_atoms(r)
        lines = sum(1 for p in r["cert"]["pieces"] if any(x[2] == "=" for x in p))
        return (lines, max(abs(x) for at in atoms for x in at[:2]) + len(r["cert"]["pieces"]), size(r), r["id"])

    ex["arcs"] = pick([r for r in by_method["arcs"]
                       if any(at[2] in (">=", ">") for at in cone_atoms(r)) and len(r["cert"]["pieces"]) <= 4],
                      arc_score, 6)
    ex["mod"] = pick([r for r in by_method["mod"] if 3 <= r["cert"]["n"] <= 6 and 3 <= len(r["cert"]["residues"]) <= 12],
                     lambda r: (r["cert"]["n"] != 4, len(r["cert"]["residues"]), size(r), r["id"]), 6)
    mitm = by_method["mitm"]
    ex["mitm"] = pick([r for r in mitm if 14 <= len(r["word"]) <= 20], lambda r: (size(r), r["id"]), 4)

    # warm-up puzzles: solvable sets of the holdout shape, increasingly long words
    warm, seen = [], set()
    for length in (4, 5, 6, 7, 8, 10, 12, 14, 17):
        pool = [r for r in bfs + mitm if len(r["word"]) == length and r["id"] not in seen]
        if pool:
            r = min(pool, key=lambda r: (size(r), r["id"]))
            seen.add(r["id"])
            warm.append(slim(r))

    # mortal words to look at: long ones, and ones whose words compress well
    seqs, seen = [], set()

    def add(r, why):  # one set per distinct word
        if tuple(r["word"]) not in seen:
            seen.add(tuple(r["word"]))
            seqs.append(slim(r, why=why))

    for r in sorted(mitm, key=lambda r: (-len(r["word"]), size(r)))[:4]:
        add(r, "longest")
    for r in sorted(mitm + bfs, key=lambda r: (grammar_size(r["word"]) / len(r["word"]), -len(r["word"])))[:5]:
        add(r, "repetitive")
    for length in (6, 10, 13, 20, 26):
        pool = [r for r in bfs + mitm if len(r["word"]) == length]
        if pool:
            add(min(pool, key=lambda r: (size(r), r["id"])), "typical")

    hold_rows = []
    for r in holdouts:
        rot = any(det(m) and irrational_rotation([[m[0], m[1]], [m[2], m[3]]]) for m in r["mats"])
        hold_rows.append([r["id"], r["weight"], [x for m in r["mats"] for x in m], int(rot)])

    stats = {
        "k": k, "bound": a.bound, "raw_total": sum(raw.values()),
        "raw": dict(sorted(raw.items())), "reps": dict(sorted(reps.items())),
        "holdout_reps": len(holdouts),
    }
    os.makedirs(a.out, exist_ok=True)
    lean = {"determinant": lean_snippet(DET_EXAMPLE), "hand": hand_snippet(), "hand_file": HAND_PROOF}
    site = {"stats": stats, "examples": ex, "warmups": warm, "sequences": seqs, "lean": lean}
    with open(os.path.join(a.out, "site.json"), "w") as fh:
        json.dump(site, fh, separators=(",", ":"))
    with open(os.path.join(a.out, "preamble.lean"), "w") as fh:
        fh.write(preamble())
    with open(os.path.join(a.out, "holdouts.json"), "w") as fh:
        json.dump({"fields": ["id", "weight", "mats", "rotation"], "rows": hold_rows}, fh,
                  separators=(",", ":"))
    print(f"{len(hold_rows)} holdouts, {len(warm)} warm-ups, {len(seqs)} sequences, "
          + ", ".join(f"{m}: {len(v)}" for m, v in ex.items()))


if __name__ == "__main__":
    main()
