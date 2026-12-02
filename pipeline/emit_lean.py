#!/usr/bin/env python3
"""Turn pipeline results (out/K*_results.jsonl) into Lean files.

Each object becomes a namespace with its matrices, the set `S`, and a theorem:

    theorem mortal   : Mortal S   := ...   -- status mortal
    theorem immortal : Immortal S := ...   -- status immortal
    (holdouts get both statements; the prover keeps the true one)

Modes
  --sorry  : every proof is `sorry` (the template handed to an LLM / prover)
  --prove  : proofs are filled from the Python certificates
             (mortal word -> `decide`;  cone -> `immortal_of_invariant` + omega;
              residues -> `immortal_of_mod` + decide); holdouts stay `sorry`

Examples
  python3 pipeline/emit_lean.py out/K3_results.jsonl --status holdout --sorry --name K3_holdouts
  python3 pipeline/emit_lean.py out/K2_results.jsonl --prove --chunk 500
  python3 pipeline/emit_lean.py out/K3_results.jsonl --prove --per-method 40 --name K3_sample
"""

from __future__ import annotations

import argparse
import json
import os
import random
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def mat(m) -> str:
    return "⟨" + ", ".join(str(x) for x in m) + "⟩"


def lin(cx: int, cy: int) -> str:
    terms = []
    for c, v in ((cx, "x"), (cy, "y")):
        if c == 0:
            continue
        mag = "" if abs(c) == 1 else f"{abs(c)} * "
        terms.append(("-" if c < 0 else "+", mag + v))
    if not terms:
        return "0"
    s = ("-" if terms[0][0] == "-" else "") + terms[0][1]
    for sg, t in terms[1:]:
        s += f" {sg} {t}"
    return s


def atom(cx: int, cy: int, rel: str) -> str:
    e = lin(cx, cy)
    return {">=": f"0 ≤ {e}", ">": f"0 < {e}", "=": f"{e} = 0", "!=": f"{e} ≠ 0"}[rel]


def piece(atoms) -> str:
    if not atoms:
        return "True"
    s = " ∧ ".join(atom(*a) for a in atoms)
    return f"({s})" if len(atoms) > 1 else s


def alts(n: int, name: str = "h") -> str:
    return " | ".join([name] * n)


def _mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def mortal_proof(rec) -> str:
    """`prod word = 0` as a chain of suffix products, one literal multiplication per step."""
    word, mats = rec["word"], rec["mats"]
    names = [f"M{i}" for i in word]
    out = [f"by\n  refine ⟨[{', '.join(names)}], by decide, ?_⟩"]
    P = (1, 0, 0, 1)
    prev = None
    for k in range(len(word) - 1, -1, -1):
        P = _mul(mats[word[k]], P)
        hw = "(P := Mat2.one) rfl" if prev is None else prev
        if k == 0:
            out.append(f"  exact prod_cons_eq {hw} (by decide)")
        else:
            out.append(f"  have h{k} : prod [{', '.join(names[k:])}] = {mat(P)} := "
                       f"prod_cons_eq {hw} (by decide)")
            prev = f"h{k}"
    return "\n".join(out)


def _holds(atoms, v) -> bool:
    for cx, cy, rel in atoms:
        e = cx * v[0] + cy * v[1]
        if not {">=": e >= 0, ">": e > 0, "=": e == 0, "!=": e != 0}[rel]:
            return False
    return True


def _samples(atoms):
    """A few points of a piece, recovered from its atoms: a line `d` gives ±d, and a half-cone
    `0 ≤ cross(p, v) ∧ 0 ≤ cross(v, q)` gives interior points of cone(p, q)."""
    if len(atoms) == 1 and atoms[0][2] == "=":
        d = (atoms[0][1], -atoms[0][0])
        return [d, (-d[0], -d[1])]
    if len(atoms) == 2:
        (a, b, _), (c, d, _) = atoms
        p, q = (b, -a), (-d, c)
        return [(2 * p[0] + q[0], 2 * p[1] + q[1]), (p[0] + 2 * q[0], p[1] + 2 * q[1])]
    return []


def _target(M, pieces, i, samples=None) -> int | None:
    """Index of one piece that contains M's image of piece i (a guess; `omega` checks it)."""
    pts = _samples(pieces[i]) if samples is None else samples
    imgs = [(M[0] * x + M[1] * y, M[2] * x + M[3] * y) for x, y in pts]
    if not imgs:
        return None
    for j, pc in enumerate(pieces):
        if all(_holds(pc, v) for v in imgs):
            return j
    return None


def _or_path(j: int, n: int) -> str:
    if n == 1:
        return "by omega"
    if j == n - 1:
        return "Or.inr <| " * (n - 1) + "by omega"
    return "Or.inr <| " * j + "Or.inl <| by omega"


def cone_proof(rec, k: int) -> tuple[str, str]:
    cert = rec["cert"]
    pieces = cert["pieces"]
    x0, y0 = cert["start"]
    names = ", ".join(f"M{i}" for i in range(k))
    head = (f"by\n  refine immortal_of_invariant S P ({x0}) ({y0}) (by simp only [P]; omega) "
            f"(fun x y h => by simp only [P] at h; omega) ?_\n"
            f"  intro M hM\n"
            f"  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hM\n")
    if pieces == [[]]:
        pdef = "def P (x y : Int) : Prop := ¬(x = 0 ∧ y = 0)"
        return pdef, head + (f"  rcases hM with {alts(k, 'rfl')} <;>\n"
                             f"  · intro x y h; simp only [P, {names}] at h ⊢; omega")
    n = len(pieces)
    disj = "\n      ∨ ".join(piece(p) for p in pieces)
    pdef = f"def P (x y : Int) : Prop := ¬(x = 0 ∧ y = 0) ∧\n    ({disj})"
    # Each (matrix, source piece) case gets the disjunct Python expects the image to land in,
    # so the check is a single `omega` call; `pick_omega` is only the fallback.
    lines = [f"  rcases hM with {alts(k, 'rfl')}"]
    for mi, M in enumerate(rec["mats"]):
        lines.append(f"  · intro x y h; simp only [P, {names}] at h ⊢; obtain ⟨hnz, h⟩ := h")
        ind = "    "
        if n > 1:
            lines.append(f"    rcases h with {alts(n)}")
            ind = "    · "
        fallback = "exact ⟨by omega, by pick_omega⟩"
        for i in range(n):
            j = _target(M, pieces, i)
            if j is not None:
                tac = f"first | exact ⟨by omega, {_or_path(j, n)}⟩ | {fallback}"
            elif len(pieces[i]) == 1 and pieces[i][0][2] == "=":
                # a line whose two rays land in different pieces: split on the sign of d . v
                d, nd = _samples(pieces[i])
                j1, j2 = _target(M, pieces, i, [d]), _target(M, pieces, i, [nd])
                if j1 is None or j2 is None:
                    tac = fallback
                else:
                    tac = (f"rcases Int.le_total 0 ({lin(*d)}) with hs | hs <;> first "
                           f"| exact ⟨by omega, {_or_path(j1, n)}⟩ "
                           f"| exact ⟨by omega, {_or_path(j2, n)}⟩ | {fallback}")
            else:
                tac = fallback
            lines.append(ind + tac)
    return pdef, head + "\n".join(lines)


def mod_proof(rec) -> str:
    c = rec["cert"]
    steps = []
    for st in c["steps"]:
        if st[0] == "rank1":
            steps.append(f".rank1 ({st[1][0]}, {st[1][1]}) ({st[2][0]}, {st[2][1]})")
        else:
            steps.append(f".lin {st[1]} {mat(st[2])}")
    O = ", ".join(f"({a}, {b})" for a, b in c["residues"])
    x0, y0 = c["start"]
    return (f"immortal_of_mod S [{', '.join(steps)}] {c['n']}\n"
            f"    [{O}]\n"
            f"    ({x0}) ({y0}) (by decide) (by decide) (by decide) (by decide)")


def emit_object(rec, prove: bool) -> str:
    mats = rec["mats"]
    k = len(mats)
    st = rec["status"]
    doc = f"status `{st}` via `{rec['method']}`"
    if st == "holdout":
        doc += f"; numeric filter: `{rec['numeric']}` (min contraction {rec['min_ratio']:.2e})"
    lines = [f"/-! ### {rec['id']}: {doc} -/", f"namespace {rec['id']}", ""]
    lines += [f"def M{i} : Mat2 := {mat(m)}" for i, m in enumerate(mats)]
    lines += ["def S : List Mat2 := [" + ", ".join(f"M{i}" for i in range(k)) + "]", ""]
    if st == "mortal":
        lines.append(f"theorem mortal : Mortal S := {mortal_proof(rec) if prove else 'sorry'}")
    elif st == "immortal":
        if not prove:
            lines.append("theorem immortal : Immortal S := sorry")
        elif rec["cert"]["kind"] == "cone":
            pdef, proof = cone_proof(rec, k)
            lines += [pdef, "", "set_option maxHeartbeats 1000000 in",
                      f"theorem immortal : Immortal S := {proof}"]
        else:
            lines.append(f"theorem immortal : Immortal S :=\n  {mod_proof(rec)}")
    else:
        first, second = ("immortal", "mortal") if rec["numeric"] == "likely_immortal" else ("mortal", "immortal")
        lines.append("-- Holdout: exactly one of these is true. Prove it and delete the other.")
        for nm in (first, second):
            lines.append(f"theorem {nm} : {nm.capitalize()} S := sorry")
    lines += ["", f"end {rec['id']}", ""]
    return "\n".join(lines)


HEADER = """import Mortality.Basic
import Mortality.Tactic

/-! Generated by `pipeline/emit_lean.py` from `{src}`. -/

namespace Mortality.{mod}
open Mortality

"""


def write_module(recs, path_mod: str, src: str, prove: bool, out_root: str) -> str:
    rel = path_mod.replace(".", "/") + ".lean"
    path = os.path.join(out_root, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as fh:
        fh.write(HEADER.format(src=os.path.basename(src), mod=path_mod.split(".")[-1]))
        for r in recs:
            fh.write(emit_object(r, prove) + "\n")
        fh.write(f"end Mortality.{path_mod.split('.')[-1]}\n")
    return path


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", help="a K*_results.jsonl file")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--sorry", action="store_true", help="emit statements with `sorry` proofs")
    g.add_argument("--prove", action="store_true", help="fill proofs from certificates")
    ap.add_argument("--status", nargs="+", default=["mortal", "immortal", "holdout"])
    ap.add_argument("--method", nargs="+", help="restrict to these methods")
    ap.add_argument("--per-method", type=int, help="random sample of N objects per method")
    ap.add_argument("--limit", type=int, help="first N matching objects")
    ap.add_argument("--chunk", type=int, default=200, help="objects per Lean module")
    ap.add_argument("--lib", default=None, help="Lean library (Proofs or Templates; default by mode)")
    ap.add_argument("--name", default=None, help="module base name (default: results file stem)")
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()

    recs = []
    with open(a.results) as fh:
        for line in fh:
            r = json.loads(line)
            if r["status"] in a.status and (not a.method or r["method"] in a.method):
                recs.append(r)
    if a.per_method:
        by = defaultdict(list)
        for r in recs:
            by[r["method"]].append(r)
        rng = random.Random(a.seed)
        recs = sorted((x for v in by.values() for x in rng.sample(v, min(a.per_method, len(v)))),
                      key=lambda r: r["id"])
    if a.limit:
        recs = recs[: a.limit]

    lib = a.lib or ("Proofs" if a.prove else "Templates")
    base = a.name or os.path.basename(a.results).split("_results")[0]
    chunks = [recs[i: i + a.chunk] for i in range(0, len(recs), a.chunk)] or [[]]
    mods = []
    for ci, ch in enumerate(chunks):
        mod = f"{lib}.{base}" + (f"_{ci:03d}" if len(chunks) > 1 else "")
        write_module(ch, mod, a.results, a.prove, ROOT)
        mods.append(mod)
    print(f"wrote {len(recs)} objects into {len(mods)} module(s) of library {lib}: "
          f"{mods[0]}{' ... ' + mods[-1] if len(mods) > 1 else ''}")


if __name__ == "__main__":
    main()
