import Mortality.Basic
/-! Holdout K3_0587351, settled by hand: immortal.
Invariant = a 2-adic ball (x odd, y even) ∪ the M0-orbit {(2n+1, -1) : n ≥ 0} of the image u = (1,-1).
The orbit accumulates 2-adically on the kernel line [(1,1)], so no pure mod-n certificate exists;
the order condition `x ≥ 1` (positivity of n) is what excludes the kernel. -/
namespace Mortality.K3_0587351

def M0 : Mat2 := ⟨1, -2, 0, 1⟩
def M1 : Mat2 := ⟨1, 2, -2, -2⟩
def M2 : Mat2 := ⟨2, -2, -2, 2⟩
def S : List Mat2 := [M0, M1, M2]

def P (x y : Int) : Prop := (x % 2 = 1 ∧ y % 2 = 0) ∨ (y = -1 ∧ x ≥ 1 ∧ x % 2 = 1)

theorem immortal : Immortal S := by
  refine immortal_of_proj_invariant S P 1 (-1) (by unfold P; omega) (by intro x y h; unfold P at h; omega) ?_
  intro M hM x y h
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl
  · refine ⟨1, x - 2 * y, y, by decide, ?_, ?_, ?_⟩ <;> simp only [P, M0] at * <;> omega
  · refine ⟨1, x + 2 * y, -2 * x - 2 * y, by decide, ?_, ?_, ?_⟩ <;> simp only [P, M1] at * <;> omega
  · refine ⟨2 * (x - y), 1, -1, ?_, by unfold P; omega, ?_, ?_⟩ <;> simp only [P, M2] at * <;> omega

/-- Sanity: the short words around the kernel really are nonzero. -/
example : prod [M2, M0, M1, M2] ≠ Mat2.zero := by decide

end Mortality.K3_0587351
#print axioms Mortality.K3_0587351.immortal
