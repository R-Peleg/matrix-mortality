#!/usr/bin/env python3
"""Pack the holdouts as a Vericoding-style Lean benchmark (one JSON task per line).

The fields follow the Lean task schema of the Vericoding benchmark
(github.com/Beneficial-AI-Foundation/vericoding, benchmarks/lean_tasks.jsonl):

    id, language, source, source-id, source-notes,
    vc-description, vc-preamble, vc-helpers, vc-definitions, vc-theorems, vc-postamble,
    qa-*            (Vericoding's QA columns; -1 / "" / null = not applicable here)
    mm-matrices, mm-weight   (extra: machine-readable matrices and raw-set multiplicity)

A task's Lean file is  preamble + helpers + definitions + theorems + postamble,  joined
by blank lines.  It needs only Lean core and compiles with two `sorry`s.  The solver:
  * replaces the `sorry` in `answer` with `true` (mortal) or `false` (immortal),
  * replaces the `sorry` in `answer_spec` with a proof,
  * may add lemmas in vc-helpers, and must leave the other fields unchanged.
`answer` is a plain (computable) `def`, so it can't be set with a classical `decide` of
`Mortal S`.  An evaluator should still check that the file has no `sorry` and that
`#print axioms answer_spec` lists only propext, Classical.choice and Quot.sound.

Usage:
  python3 pipeline/export_bench.py out/K3_results.jsonl -o benchmark/mortality_holdouts.jsonl
  python3 pipeline/export_bench.py out/K3_results.jsonl -o /dev/null --assemble DIR --limit 20
"""

from __future__ import annotations

import argparse
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mort.linalg import as_mats, det, rank1_factors  # noqa: E402
from mort.rp1 import irrational_rotation  # noqa: E402

PREAMBLE_DEFS = """namespace MatrixMortality

/-- A 2×2 integer matrix `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Mat2

def mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

instance : Mul Mat2 := ⟨mul⟩

def one : Mat2 := ⟨1, 0, 0, 1⟩
def zero : Mat2 := ⟨0, 0, 0, 0⟩

end Mat2

/-- Product of a word, left to right: `prod [A, B, C] = A * B * C`. -/
def prod : List Mat2 → Mat2
  | [] => Mat2.one
  | m :: w => m * prod w

/-- `S` is mortal: some word over `S` multiplies out to the zero matrix. -/
def Mortal (S : List Mat2) : Prop :=
  ∃ w : List Mat2, (∀ m ∈ w, m ∈ S) ∧ prod w = Mat2.zero

/-- `S` is immortal: no word over `S` is the zero matrix. -/
def Immortal (S : List Mat2) : Prop := ¬ Mortal S
"""

DEFINITIONS = """/-- `true` if `S` is mortal, `false` if `S` is immortal. -/
def answer : Bool :=
  sorry"""

THEOREMS = """theorem answer_spec : if answer then Mortal S else Immortal S := by
  sorry"""

POSTAMBLE = "end MatrixMortality"

QA = {
    "qa-issue": 0,
    "qa-issue-type": "",
    "qa-functions-with-default-values": -1,
    "qa-methods-with-bodies": -1,
    "qa-specs-with-default-values": -1,
    "qa-execs-with-bodies": -1,
    "qa-execs-with-ghost-types": -1,
    "qa-definitions-with-sorry": -1,
    "qa-near-duplicate-group": "",
    "qa-score": None,
}


def pretty(m) -> str:
    return f"[[{m[0]}, {m[1]}], [{m[2]}, {m[3]}]]"


def lean_mat(m) -> str:
    return "⟨" + ", ".join(str(x) for x in m) + "⟩"


def kind(m) -> str:
    """Short structural description used in source-notes."""
    M = as_mats(m)[0]
    d = det(M)
    if d == 0:
        u, w = rank1_factors(M)
        return f"rank 1 (image line through {u}, kernel line through {(-w[1], w[0])})"
    t = m[0] + m[3]
    disc = t * t - 4 * d
    if disc > 0:
        return f"det {d}, hyperbolic"
    if disc == 0:
        return f"det {d}, parabolic"
    return f"det {d}, elliptic ({'irrational rotation' if irrational_rotation(M) else 'finite order'})"


def task(rec, n: int, source: str) -> dict:
    mats = rec["mats"]
    names = [f"M{i}" for i in range(len(mats))]
    listing = "; ".join(f"{nm} = {pretty(m)}" for nm, m in zip(names, mats))
    description = (
        f"Matrix mortality. Let S = {{{', '.join(names)}}} with {listing} "
        "(integer 2×2 matrices, acting on column vectors). S is mortal if some finite product "
        "of matrices from S, in any order and with repetition, equals the zero matrix; "
        "otherwise S is immortal. Set `answer` to `true` if S is mortal and to `false` if "
        "it is immortal, and prove `answer_spec`. A mortal proof can give the word "
        "explicitly. An immortal proof needs an argument that covers words of every length, "
        "for example a set of nonzero vectors that every matrix maps into nonzero multiples "
        "of itself."
    )
    notes = (
        f"Pipeline holdout {rec['id']}, representing {rec['weight']} raw sets that are equivalent up to symmetry. "
        + " ".join(f"{nm}: {kind(m)}." for nm, m in zip(names, mats))
        + " The automatic search found no zero product (forward BFS, 4,000 directions; "
        "bidirectional search, 30,000 directions per side) and no invariant lines, cones or "
        "residue set mod n ≤ 32."
    )
    preamble = (PREAMBLE_DEFS + "\n"
                + "\n".join(f"def {nm} : Mat2 := {lean_mat(m)}" for nm, m in zip(names, mats))
                + f"\n\ndef S : List Mat2 := [{', '.join(names)}]")
    return {
        "id": f"MM{n:05d}",
        "language": "lean",
        "source": source,
        "source-id": rec["id"],
        "source-notes": notes,
        "vc-description": description,
        "vc-preamble": preamble,
        "vc-helpers": "",
        "vc-definitions": DEFINITIONS,
        "vc-theorems": THEOREMS,
        "vc-postamble": POSTAMBLE,
        **QA,
        "mm-matrices": [[[m[0], m[1]], [m[2], m[3]]] for m in mats],
        "mm-weight": rec["weight"],
    }


def assemble(t: dict) -> str:
    parts = [t["vc-preamble"], t["vc-helpers"], t["vc-definitions"], t["vc-theorems"], t["vc-postamble"]]
    return "\n\n".join(p for p in parts if p) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", help="a K*_results.jsonl file")
    ap.add_argument("-o", "--out", required=True, help="output .jsonl")
    ap.add_argument("--source", default=None, help="value of the `source` field (default from file name)")
    ap.add_argument("--assemble", metavar="DIR", help="also write assembled .lean files here")
    ap.add_argument("--limit", type=int, default=None, help="with --assemble: random sample size")
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()

    k = os.path.basename(a.results).split("_")[0]  # "K3"
    source = a.source or f"matrix_mortality_{k.lower()}_bound2"
    tasks = []
    with open(a.results) as fh:
        for line in fh:
            if '"status": "holdout"' in line:
                tasks.append(task(json.loads(line), len(tasks), source))
    if os.path.dirname(a.out):
        os.makedirs(os.path.dirname(a.out), exist_ok=True)
    with open(a.out, "w") as fh:
        for t in tasks:
            fh.write(json.dumps(t, ensure_ascii=False) + "\n")
    print(f"wrote {len(tasks)} tasks to {a.out}")

    if a.assemble:
        os.makedirs(a.assemble, exist_ok=True)
        pick = tasks if a.limit is None else random.Random(a.seed).sample(tasks, min(a.limit, len(tasks)))
        for t in pick:
            with open(os.path.join(a.assemble, f"{t['id']}.lean"), "w") as fh:
                fh.write(assemble(t))
        print(f"assembled {len(pick)} Lean files in {a.assemble}")


if __name__ == "__main__":
    main()
