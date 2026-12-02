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
