/-!
# Matrix mortality for small 2×2 integer matrices

Core definitions plus the two generic certificate lemmas used by the pipeline.

* `Mortal S`   : some finite product of matrices from `S` is the zero matrix.
* `Immortal S` : `¬ Mortal S`.

Certificates
* mortal   : an explicit word `w`; `decide` evaluates `prod w = 0`.
* immortal : `immortal_of_invariant` — a nonempty set `P ⊆ ℤ² \ {0}` that every
  matrix maps into itself (an invariant union of cones, checked by `omega`).
* immortal : `immortal_of_mod` — the same idea with `P` = a set of residues mod `n`;
  every side condition is a finite computation discharged by `decide`.

Only Lean core is used (no Mathlib): `omega` plays the role of `linarith` and is a
complete decision procedure for the linear integer arithmetic that appears here.
-/

namespace Mortality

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

/-- Action on the column vector `(x, y)`. -/
def act (M : Mat2) (v : Int × Int) : Int × Int :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

theorem act_mul (M N : Mat2) (v : Int × Int) : (M * N).act v = M.act (N.act v) := by
  show (mul M N).act v = M.act (N.act v)
  simp only [act, mul, Prod.mk.injEq]
  constructor <;> grind

theorem act_zero (v : Int × Int) : zero.act v = (0, 0) := by
  simp [act, zero]

theorem act_one (v : Int × Int) : one.act v = v := by
  simp [act, one]

end Mat2

/-- Product of a word, left to right: `prod [A, B, C] = A * B * C`. -/
def prod : List Mat2 → Mat2
  | [] => Mat2.one
  | m :: w => m * prod w

/-- One step of a product evaluation.  Mortal witnesses are checked as a chain of these, each
a single literal multiplication closed by `decide`: reducing `prod w` in one `decide` makes
the kernel re-evaluate the shared suffix product for every entry (exponential in `|w|`). -/
theorem prod_cons_eq {m : Mat2} {w : List Mat2} {P Q : Mat2} (hw : prod w = P)
    (h : m * P = Q) : prod (m :: w) = Q := by
  show m * prod w = Q
  rw [hw, h]

/-- `S` is mortal: some word over `S` multiplies out to the zero matrix. -/
def Mortal (S : List Mat2) : Prop :=
  ∃ w : List Mat2, (∀ m ∈ w, m ∈ S) ∧ prod w = Mat2.zero

/-- `S` is immortal: no word over `S`, however long, is the zero matrix. -/
def Immortal (S : List Mat2) : Prop := ¬ Mortal S

/-- `P` is mapped into itself by `M`. -/
def Invariant (P : Int → Int → Prop) (M : Mat2) : Prop :=
  ∀ x y : Int, P x y → P (M.a * x + M.b * y) (M.c * x + M.d * y)

/-- `M` maps `P` into itself *up to a nonzero scalar* (projective invariance). -/
def ProjInvariant (P : Int → Int → Prop) (M : Mat2) : Prop :=
  ∀ x y : Int, P x y → ∃ c x' y' : Int, c ≠ 0 ∧ P x' y' ∧
    M.a * x + M.b * y = c * x' ∧ M.c * x + M.d * y = c * y'

/-- **Projective invariant-set certificate.** If `P` contains a vector, never contains
`0`, and every matrix of `S` maps `P` into nonzero multiples of `P`, then `S` is immortal:
by structural induction on the word, `prod w (x₀, y₀) = c • p` with `c ≠ 0`, `p ∈ P`. -/
theorem immortal_of_proj_invariant (S : List Mat2) (P : Int → Int → Prop) (x₀ y₀ : Int)
    (h₀ : P x₀ y₀) (hne : ∀ x y, P x y → ¬ (x = 0 ∧ y = 0))
    (hinv : ∀ M ∈ S, ProjInvariant P M) : Immortal S := by
  rintro ⟨w, hw, hz⟩
  have key : ∀ w : List Mat2, (∀ m ∈ w, m ∈ S) → ∃ c x y : Int, c ≠ 0 ∧ P x y ∧
      (prod w).act (x₀, y₀) = (c * x, c * y) := by
    intro w
    induction w with
    | nil => intro _; exact ⟨1, x₀, y₀, by decide, h₀, by simp [prod, Mat2.act_one]⟩
    | cons m w ih =>
      intro hw
      obtain ⟨c, x, y, hc, hP, hact⟩ := ih (fun m' hm' => hw m' (by simp [hm']))
      obtain ⟨c', x', y', hc', hP', h1, h2⟩ := hinv m (hw m (by simp)) x y hP
      refine ⟨c * c', x', y', Int.mul_ne_zero hc hc', hP', ?_⟩
      show (m * prod w).act (x₀, y₀) = _
      rw [Mat2.act_mul, hact]
      simp only [Mat2.act, Prod.mk.injEq]
      constructor
      · rw [Int.mul_assoc, ← h1]; grind
      · rw [Int.mul_assoc, ← h2]; grind
  obtain ⟨c, x, y, hc, hP, hact⟩ := key w hw
  rw [hz, Mat2.act_zero] at hact
  simp only [Prod.mk.injEq] at hact
  obtain ⟨hx, hy⟩ := hact
  exact hne x y hP ⟨(Int.mul_eq_zero.mp hx.symm).resolve_left hc,
    (Int.mul_eq_zero.mp hy.symm).resolve_left hc⟩

/-- **Invariant-set certificate** (the cone version): `P ⊆ ℤ² \ {0}` nonempty and mapped
into itself by every matrix.  Per matrix this is a linear-arithmetic fact for `omega`. -/
theorem immortal_of_invariant (S : List Mat2) (P : Int → Int → Prop) (x₀ y₀ : Int)
    (h₀ : P x₀ y₀) (hne : ∀ x y, P x y → ¬ (x = 0 ∧ y = 0))
    (hinv : ∀ M ∈ S, Invariant P M) : Immortal S :=
  immortal_of_proj_invariant S P x₀ y₀ h₀ hne fun M hM x y h =>
    ⟨1, _, _, by decide, hinv M hM x y h, by simp, by simp⟩

theorem lin_emod (a b x y : Int) (n : Int) :
    (a * x + b * y) % n = (a * (x % n) + b * (y % n)) % n := by
  rw [Int.add_emod, Int.mul_emod, Int.mul_emod b]
  conv => rhs; rw [Int.add_emod, Int.mul_emod, Int.mul_emod b]
  simp [Int.emod_emod_of_dvd]

/-- How the modular certificate sees a matrix: `lin c M` is `c • M`; `rank1 u w` is `u wᵀ`
(so it sends `v` to the multiple `(w ⬝ v) • u` of the fixed vector `u`). -/
inductive Step where
  | lin (c : Int) (M : Mat2)
  | rank1 (u w : Int × Int)
deriving DecidableEq, Repr

def Step.toMat : Step → Mat2
  | .lin c M => ⟨c * M.a, c * M.b, c * M.c, c * M.d⟩
  | .rank1 u w => ⟨u.1 * w.1, u.1 * w.2, u.2 * w.1, u.2 * w.2⟩

/-- Finite check, mod `n`, that a step maps the residue set `O` into nonzero multiples of `O`. -/
def Step.modOk (n : Int) (O : List (Int × Int)) : Step → Bool
  | .lin c M => c != 0 && O.all fun r =>
      O.contains ((M.a * r.1 + M.b * r.2) % n, (M.c * r.1 + M.d * r.2) % n)
  | .rank1 u w => O.contains (u.1 % n, u.2 % n) && O.all fun r => (w.1 * r.1 + w.2 * r.2) % n != 0

/-- **Modular certificate.** `O` is a set of residue vectors mod `n` avoiding `0`, containing
`(x₀, y₀) mod n`, and every step maps it into nonzero multiples of itself.  All hypotheses
are closed computations, discharged by `decide`. -/
theorem immortal_of_mod (S : List Mat2) (steps : List Step) (n : Int) (O : List (Int × Int))
    (x₀ y₀ : Int) (hS : steps.map Step.toMat = S)
    (h₀ : O.contains (x₀ % n, y₀ % n) = true) (h0 : O.contains (0, 0) = false)
    (hok : steps.all (Step.modOk n O) = true) : Immortal S := by
  subst hS
  refine immortal_of_proj_invariant _ (fun x y => O.contains (x % n, y % n) = true) x₀ y₀ h₀ ?_ ?_
  · rintro x y h ⟨rfl, rfl⟩
    simp only [Int.zero_emod] at h
    rw [h0] at h
    exact Bool.false_ne_true h
  · intro M hM x y h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hM
    have hs' := List.all_eq_true.mp hok s hs
    have hr : (x % n, y % n) ∈ O := List.contains_iff_mem.mp h
    cases s with
    | lin c M =>
      simp only [Step.modOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hs'
      refine ⟨c, M.a * x + M.b * y, M.c * x + M.d * y, hs'.1, ?_, ?_, ?_⟩
      · show O.contains ((M.a * x + M.b * y) % n, (M.c * x + M.d * y) % n) = true
        rw [lin_emod M.a M.b x y n, lin_emod M.c M.d x y n]
        exact hs'.2 _ hr
      · simp only [Step.toMat]; grind
      · simp only [Step.toMat]; grind
    | rank1 u w =>
      simp only [Step.modOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hs'
      refine ⟨w.1 * x + w.2 * y, u.1, u.2, ?_, hs'.1, ?_, ?_⟩
      · intro h0'
        have := hs'.2 _ hr
        rw [← lin_emod, h0'] at this
        exact this (Int.zero_emod n)
      · simp only [Step.toMat]; grind
      · simp only [Step.toMat]; grind

end Mortality

/-!
`pick_omega` closes a goal `A₁ ∨ A₂ ∨ … ∨ Aₙ` of linear-arithmetic disjuncts.

It tries `omega` on one disjunct at a time and only then on the whole remaining
disjunction. Calling `omega` on the whole goal up front would make it case-split on
every negated disjunct, which is exponential in `n`. Trying disjuncts one by one
costs O(n) `omega` calls.
-/

syntax "pick_omega" : tactic

macro_rules
  | `(tactic| pick_omega) =>
    `(tactic| first | (left; omega) | (right; pick_omega) | omega)

open Mortality
