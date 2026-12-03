import Mortality.Basic

/-!
# Worked example: a "rotational" holdout that no cone can certify

    S = { G = [[0, 1], [-2, -1]],   R = [[1, 1], [1, 1]] }        (object `K2_0002007`)

Why the naive filters fail on it:

* `det R = 0`, so the determinant gives no information.
* `G` has `tr = -1` and `det = 2`, so its eigenvalues are `(-1 ± i√7) / 2`: a rotation by an
  irrational multiple of `π` combined with scaling by `√2`. The projective orbit of any line
  under `G` is therefore dense in `ℝℙ¹`. No proper cone (or finite union of cones) is
  invariant under `G`, so the cone + `linarith` strategy cannot work here.
* The BFS over words meets entries that grow like `2^{n/2}` and never reaches zero.

Why it is immortal. Write `R = u wᵀ` with `u = w = (1, 1)`. A product containing `R` twice has
the form `R Gⁿ R = (w ⬝ Gⁿ u) • R`. Since `G (x, y) = (y, -2x - y)`, the orbit is
`(1,1) → (1,-3) → (-3,1) → (1,5) → (5,-7) → …`, and its coordinates
`1, 1, -3, 1, 5, -7, -3, 17, …` form the Ramanujan–Nagell sequence. That sequence satisfies
`xₙ₊₂ = -xₙ₊₁ - 2xₙ`, so every term is `≡ 1 (mod 4)`, and `w ⬝ Gⁿ u = xₙ + xₙ₊₁ ≡ 2 (mod 4)` is
never `0`.

As a certificate: let `P = {(x, y) : x ≡ y ≡ ±1 (mod 4)}`. Then `G` maps `P` into `P`, and `R`
maps `P` onto nonzero multiples of `u ∈ P`, because `x + y ≡ 2 (mod 4)`. This is exactly the
projective invariant-set lemma `immortal_of_proj_invariant`. Each obligation is linear
arithmetic with `%` by a literal, which `omega` decides.
-/

namespace Mortality.Example
open Mortality

def G : Mat2 := ⟨0, 1, -2, -1⟩
def R : Mat2 := ⟨1, 1, 1, 1⟩
def S : List Mat2 := [G, R]

/-- The invariant set: both coordinates `≡ 1 (mod 4)` or both `≡ 3 (mod 4)`. -/
def P (x y : Int) : Prop := (x % 4 = 1 ∧ y % 4 = 1) ∨ (x % 4 = 3 ∧ y % 4 = 3)

theorem P_ne_zero (x y : Int) (h : P x y) : ¬ (x = 0 ∧ y = 0) := by
  unfold P at h; omega

/-- `G` maps `P` into itself (scalar `1`). -/
theorem G_inv : ProjInvariant P G := by
  intro x y h
  refine ⟨1, y, -2 * x - y, by decide, ?_, ?_, ?_⟩ <;> simp only [P, G] at * <;> omega

/-- `R = u wᵀ` maps `P` onto the multiple `x + y` of `u = (1, 1) ∈ P`, and `x + y ≢ 0`. -/
theorem R_inv : ProjInvariant P R := by
  intro x y h
  refine ⟨x + y, 1, 1, ?_, ?_, ?_, ?_⟩ <;> simp only [P, R] at * <;> omega

theorem immortal : Immortal S :=
  immortal_of_proj_invariant S P 1 1 (by unfold P; decide) P_ne_zero (by
    intro M hM
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · exact G_inv
    · exact R_inv)

/-! Sanity checks: the products really do grow, and they are never zero. -/
example : prod [R, G, G, G, G, G, R] ≠ Mat2.zero := by decide
example : prod [G, G, G, G, G, G, G, G] = ⟨-14, 3, -6, -17⟩ := by decide

end Mortality.Example
