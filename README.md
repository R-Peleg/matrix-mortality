# Matrix mortality for small 2×2 integer sets

This pipeline enumerates every set of K ∈ {2, 3} nonzero integer 2×2 matrices with
entries in [-2, 2] that contains at least one singular matrix, decides as many as possible
with exact certificates, checks those certificates in Lean 4, and exports whatever is
left as `sorry` templates for an LLM or prover. The leftover sets are also packed as a
Vericoding-style benchmark (`benchmark/mortality_holdouts.jsonl`).

**Try it in the browser: <https://r-peleg.github.io/matrix-mortality/>.** Play with a set
nobody has solved, see how each method proves its sets, and open any proof in the Lean
playground.

```
pipeline/generate.py     enumerate + classify          -> out/K*_results.jsonl, out/summary.json
pipeline/mort/           the classifier (numpy), one module per decision method:
  linalg.py                exact 2×2 integer algebra (int64, Python ints on overflow risk)
  symmetry.py              sign classes, the order-8 symmetry group, canonical forms
  orbit.py                 reduction to ℝℙ¹ (`Problem`) and the forward orbit BFS
  rp1.py                   angles, rational directions, arcs (double cones), `check_arcs`
  methods/                 orbit_bfs, lines, colines, arcs, modn, mitm (all_invertible
                           only for direct calls: such sets are not enumerated)
  classify.py              runs the methods in order
pipeline/emit_lean.py    results -> Lean (--sorry templates | --prove filled proofs)
pipeline/export_bench.py holdouts -> Vericoding-style JSONL benchmark
pipeline/export_site.py  results -> site/data/*.json (curated examples + every holdout)
site/                    static explainer site (GitHub Pages, no build step)
pipeline/check_lean.py   compile generated modules one at a time under a memory cap
pipeline/capped.sh       run any command under a hard cgroup memory cap
Mortality/Basic.lean     Mat2, Mortal / Immortal, certificate lemmas (Lean core, no Mathlib)
Mortality/Tactic.lean    `pick_omega`
Mortality/Example.lean   hand-proved immortal holdout (K2_0001648)
Scratch/K3_0300641.lean  hand-proved K = 3 holdout (parity + inequality invariant)
```

## Quick start

```bash
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt   # once
. .venv/bin/activate                                                # python3 = venv python
MEM=3G pipeline/capped.sh python3 pipeline/generate.py --k 2 3 --workers 4
MEM=3G pipeline/capped.sh python3 pipeline/generate.py --k 3 --rerun-holdouts   # only re-search holdouts
pipeline/capped.sh lake build Mortality
python3 pipeline/emit_lean.py out/K3_results.jsonl --sorry --status holdout --name K3_holdouts --chunk 2000
python3 pipeline/emit_lean.py out/K2_results.jsonl --prove
python3 pipeline/emit_lean.py out/K3_results.jsonl --prove --method mitm --name K3_mitm
python3 pipeline/check_lean.py Proofs/K2_*.lean
python3 pipeline/export_bench.py out/K3_results.jsonl -o benchmark/mortality_holdouts.jsonl
```

> **Small machines / WSL.** Do not run `lake build Proofs`. It elaborates every generated
> module in parallel, and on a 7 GB VM that runs out of memory. Use `check_lean.py`
> instead: it compiles one file at a time with `lean -j2 -M…`, inside a cgroup
> `MemoryMax`.

## Math behind the classifier

Mortality is unchanged by (a) negating or rescaling a single matrix, (b) conjugating
every matrix by the same signed permutation, and (c) transposing every matrix. Only one
representative per symmetry orbit is classified, and its `weight` records how many raw
sets it stands for.

**Counting.** Two kinds of set are left out because they are trivial. A set containing
the zero matrix is mortal with the word `[0]`. A set of invertible matrices is immortal,
since every product has a nonzero determinant. That leaves 5⁴ − 1 = 624 nonzero matrices,
or 312 classes {A, −A}: 64 rank-1 classes and 248 invertible ones. The enumerator takes K
distinct classes, at least one of them rank 1, so a raw set never contains both A and −A.
That loses nothing, because {A, −A, B} is mortal exactly when {A, B} is. The symmetries
(b) and (c) form a group of order 8, isomorphic to (ℤ/2)³ (−I acts trivially), acting on
the classes. They preserve the determinant up to sign, so they map rank-1 classes to
rank-1 classes. A K-set is fixed by a symmetry exactly when it is a union of its cycles,
and every non-identity element has cycles of length 1 and 2 only:

| element | on the 64 rank-1 classes | on the 248 invertible classes |
|---|---|---|
| identity | 64 fixed | 248 fixed |
| 4 transpose-type | 8 fixed, 28 swapped pairs | 56 fixed, 96 pairs |
| conjugation by diag(1, −1) or by the swap | 8 fixed, 28 pairs | 16 fixed, 116 pairs |
| conjugation by the 90° rotation | 0 fixed, 32 pairs | 24 fixed, 112 pairs |

The number of fixed K-sets with a rank-1 class is (fixed K-sets of all 312 classes) −
(fixed K-sets of the 248 invertible classes). Burnside's lemma then gives
(17,888 + 4·504 + 2·184 + 32)/8 = 2,538 representatives for K = 2 and
(2,501,824 + 4·16,504 + 2·3,064 + 768)/8 = 321,842 for K = 3. A representative's weight
is its orbit size times 2ᴷ, and the weights add up to (C(312, K) − C(248, K))·2ᴷ.

**2×2 reduction.** A rank-1 matrix factors as `A = u wᵀ`. Invertible matrices never
multiply to 0 on their own, and `A_j X A_i = (w_j ⬝ X u_i) · u_j w_iᵀ`. So, writing
`G` for the invertible matrices:

> mortal ⇔ the `G`-orbit of some image line `[u_i]` hits some kernel line `ker A_j`.

Everything therefore happens on the projective line ℝℙ¹, and the classifier tries these
stages in order:

| stage | gives | Lean proof |
|---|---|---|
| BFS over the projective orbit (depth ≤ 40) | mortal word, checked exactly in Python | `⟨word, by decide⟩` |
| finite forward orbit avoiding the kernels | immortal: union of lines | same |
| finite backward orbit of the kernels | immortal: complement of lines | same |
| invariant arcs (orbit hull, widened or snapped to fixed points) | immortal: union of cones | same, using `pick_omega` |
| residue set mod n (rank-1 steps handled projectively) | immortal | `immortal_of_mod` + `decide` |
| bidirectional orbit search: forward from `U`, backward from `K` under `adj(G)`, 30k nodes per side | mortal word, checked exactly in Python | `⟨word, by decide⟩` |
| nothing found | **holdout** | `sorry` template / benchmark task |

The cone lemma is the spec's "invariant cone + structural induction" argument.
`immortal_of_proj_invariant` generalises it to sets that are invariant up to a nonzero
scalar. That generalisation is what the mod-n certificate needs, because a rank-1
matrix scales its image by `w ⬝ v`. The spec suggests `linarith`; this project uses
`omega` instead. `omega` is in Lean core, decides linear integer arithmetic completely,
and also handles the `%` constraints.

## Results (entries in [-2, 2])

From `out/summary.json`. "Reps" are canonical representatives; "raw" counts the
unordered sets of K distinct nonzero matrices, at least one of them singular and with no
pair {A, −A}, that they stand for.

| | K = 2 reps | K = 3 reps | K = 3 raw |
|---|---:|---:|---:|
| mortal: orbit BFS word | 877 | 214,800 | 13,268,512 |
| mortal: bidirectional search word | 0 | 1,613 | 101,504 |
| immortal: lines | 797 | 16,433 | 1,028,448 |
| immortal: colines | 72 | 2,432 | 154,144 |
| immortal: arcs (cones) | 567 | 33,101 | 2,076,608 |
| immortal: mod n | 225 | 44,444 | 2,811,168 |
| **holdout** | **0** | **9,019** | 574,208 |
| total | 2,538 | 321,842 | 20,014,592 |

K = 3: 97.2% of representatives are decided by an exact certificate. The 9,019 holdouts
are in `Templates/K3_holdouts_*.lean`. Every holdout has one rank-1 matrix and two
invertible ones, so the relevant orbit comes from a two-generator semigroup acting on
ℝℙ¹. In 34% of them (3,031), one generator is elliptic of infinite projective order (an
"irrational rotation"), and no cone certificate can exist for those.

The bidirectional search settled 1,613 former holdouts as mortal, with words of length
12 to 40. The forward BFS had missed them because its 4,000-node budget runs out at
about 11 steps with two generators. The spec's floating-point filter has been removed. It
only tagged holdouts and proved nothing, and 1,176 of these 1,613 mortal sets (73%) had
been tagged "likely immortal".

What is left probably needs invariants that mix linear inequalities with congruences,
which `omega` still decides. `Scratch/K3_0300641.lean` is an example. There the image
line's orbit under a shear is `(2n+1, -1)`, `n ≥ 0`. 2-adically this orbit accumulates
on the kernel line, so no mod-n certificate exists. The invariant
`(x odd ∧ y even) ∨ (y = -1 ∧ x ≥ 1 ∧ x odd)` works, because it uses the order
condition `x ≥ 1`. `Mortality/Example.lean` shows how a pair with a rotation generator
is settled by a mod-4 argument.

Lean verification (all with no `sorry`; the axioms are only `propext`, `Classical.choice`
and `Quot.sound`):
* K = 2: all 2,538 proofs (`Proofs/K2_*.lean`) check, in about 8 min (`out/lean_K2.log`).
* K = 3: a random sample of 500 proofs checks (100 per forward-search method,
  `emit_lean.py --per-method 100`). So do the five arcs certificates the head cut-off had
  lost or that changed (see Performance notes). An earlier run also checked the 12 largest
  certificates of each method: 46-atom cone unions, mod sets of 150 residues, and mortal
  words of length 17.
* K = 3 bidirectional search: all 1,613 proofs (`Proofs/K3_mitm_*.lean`, words of length
  up to 40) check, in about 5 min (`out/lean_K3_mitm.log`).
* `Scratch/K3_0300641.lean` (hand-proved immortal holdout), `Scratch/MITM.lean`,
  `Mortality/Example.lean` and `benchmark/example_solution_MM08463.lean` check.
* The holdout templates compile: 5 files with 2 `sorry` theorems per object
  (`out/lean_templates.log`).

`out/K3_results.jsonl` (70 MB) is not committed to git. Regenerate it with
`pipeline/generate.py --k 3` (about 17 min on 4 workers). The full run already includes
the bidirectional search, so it needs no `--rerun-holdouts` pass afterwards.

## Site

Live at <https://r-peleg.github.io/matrix-mortality/>.

`site/` is a static page (plain HTML/CSS/ES modules, no build step) meant to draw people into the
problem. It has a short explanation; a "try it" view where you drag the matrices of an unsolved
K = 3 set into a product and try to reach zero (with solvable warm-up puzzles); one illustrated
card per method (determinant, word search, finite orbit, avoided lines, cones, mod n,
meet-in-the-middle, the hand proof); and mortal words shown as a train of partial products or as
a compact DAG of powers and shared sub-products. Each example, zero word and unsolved set also
has a Lean 4 panel (the `emit_lean.py --prove` proof, or the open `Mortal`/`Immortal` statement)
with a link that opens it in the Lean web playground, with `Mortality/Basic.lean` inlined
(`site/data/preamble.lean`), so the file there needs nothing beyond Lean core.

```bash
python3 pipeline/export_site.py out/K3_results.jsonl   # refresh site/data after a new run
python3 -m http.server -d site 8000                    # preview at http://localhost:8000
```

`.github/workflows/pages.yml` deploys `site/` on every push to `main` that touches it. In the
repository settings, set Pages → Source to "GitHub Actions" once.

## Holdout benchmark

`benchmark/mortality_holdouts.jsonl` has one task per holdout (9,019 lines, 26 MB). Its
fields follow the Lean task schema of the
[Vericoding benchmark](https://github.com/Beneficial-AI-Foundation/vericoding)
(`benchmarks/lean_tasks.jsonl`):

| field | content |
|---|---|
| `id`, `language`, `source`, `source-id` | `MM00000`…, `lean`, `matrix_mortality_k3_bound2`, pipeline id (`K3_…`) |
| `source-notes` | symmetry weight, the type of each matrix, what the automatic search ruled out |
| `vc-description` | the problem in words, with the matrices |
| `vc-preamble` | self-contained spec (Lean core): `Mat2`, `prod`, `Mortal`, `Immortal`, `M0..M2`, `S` |
| `vc-helpers` | empty; the solver may add lemmas here |
| `vc-definitions` | `def answer : Bool := sorry` (`true` = mortal) |
| `vc-theorems` | `theorem answer_spec : if answer then Mortal S else Immortal S := by sorry` |
| `vc-postamble` | `end MatrixMortality` |
| `qa-*` | Vericoding's QA columns, set to "not applicable" (`-1`, `""`, `null`) |
| `mm-matrices`, `mm-weight` | extra: the matrices as nested lists, raw-set multiplicity |

A task's Lean file is the preamble, helpers, definitions, theorems and postamble joined by
blank lines (`export_bench.assemble`). It compiles with exactly two `sorry`s (checked on a
random sample of 25). `answer` must be a computable `def`, so the shortcut
`@decide (Mortal S) (Classical.propDecidable _)` does not compile. Evaluators should also
reject any remaining `sorry` and check `#print axioms answer_spec`.
`benchmark/example_solution_MM08463.lean` is a solved task (`Scratch/K3_0300641`'s proof,
with the certificate lemma copied into `vc-helpers`).

## Performance notes

* Classification: about 17 min for K = 3 on 4 workers. Most of the time goes to sets
  where the arc search fails. The search skips arcs when an irrational-rotation generator
  makes them impossible. It locates each orbit point once, computes each tail hull once
  per head, and tests exactly only the early orbit points that lie outside their
  component's tail hull; the others are provably inside every admissible arc. The orbit
  searches expand a whole BFS level per numpy product and normalise directions with
  gcd(Mv) = gcd(gcd(x, det M), y), which holds for primitive v.
* An earlier version of this speedup was documented as giving identical results. It did
  not. It also stopped the arc search once there were more than 8·`max_lines` = 256 early
  orbit points. That lost four arcs certificates: K3_0231001 and K3_0231009 became
  holdouts, and K3_0263836 and K3_0266969 fell through to mod n. The cut-off has been
  removed. A rerun now gives the same status and method as the previously stored results
  for every set. The output still differs from that file in two ways: 1,911 arcs
  certificates list their pieces in a different order, and K3_0263836 and K3_0292265
  carry a different certificate (fewer lines) that `check_arcs` also accepts.
* Lean: mortal words are checked as a chain of literal multiplications (`prod_cons_eq`).
  A single `decide` on `prod w` grows exponentially in the kernel. Cone proofs give each
  (matrix, piece) case the disjunct Python expects the image to land in. Lines that
  straddle two half-cones are split on the sign of `d ⬝ v`. `pick_omega` remains only as
  a fallback.
