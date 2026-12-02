/-! Example solution for benchmark task MM08463 (pipeline holdout K3_0587351).
Assembled as preamble + helpers + definitions + theorems + postamble; only `vc-helpers`
and the two `sorry`s were filled in. -/

namespace MatrixMortality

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

def M0 : Mat2 := ⟨1, -2, 0, 1⟩
def M1 : Mat2 := ⟨1, 2, -2, -2⟩
def M2 : Mat2 := ⟨2, -2, -2, 2⟩

def S : List Mat2 := [M0, M1, M2]

namespace Mat2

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

/-- Invariant: a 2-adic ball (x odd, y even) plus the `M0`-orbit `(2n+1, -1)`, `n ≥ 0`,
of the image line of `M2`. -/
def P (x y : Int) : Prop := (x % 2 = 1 ∧ y % 2 = 0) ∨ (y = -1 ∧ x ≥ 1 ∧ x % 2 = 1)

/-- `true` if `S` is mortal, `false` if `S` is immortal. -/
def answer : Bool :=
  false

theorem answer_spec : if answer then Mortal S else Immortal S := by
  show Immortal S
  refine immortal_of_proj_invariant S P 1 (-1) (by unfold P; omega)
    (by intro x y h; simp only [P] at h; omega) ?_
  intro M hM x y h
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl
  · refine ⟨1, x - 2 * y, y, by decide, ?_, ?_, ?_⟩ <;> simp only [P, M0] at * <;> omega
  · refine ⟨1, x + 2 * y, -2 * x - 2 * y, by decide, ?_, ?_, ?_⟩ <;> simp only [P, M1] at * <;> omega
  · refine ⟨2 * (x - y), 1, -1, ?_, by unfold P; omega, ?_, ?_⟩ <;> simp only [P, M2] at * <;> omega

#print axioms answer_spec

end MatrixMortality
