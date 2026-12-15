import DegreeDiameter.HalvedFlags

/-!
The bipartite graph of even and odd partial flags. We keep the lengths of
walks exact, without removing backtracking or steps projecting to loops.
-/

open DegreeDiameter

namespace NCG

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

abbrev FlagVertex (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :=
  EvenPartialFlag (K := K) (V := V) (n := n) ⊕ OddPartialFlag (K := K) (V := V) (n := n)

/-- Compatibility in either direction and no same-side steps. -/
def flagStep : FlagVertex K V n → FlagVertex K V n → Prop
  | .inl A, .inr B => Compatible A B
  | .inr B, .inl A => Compatible A B
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- Existence of a walk of exactly the specified number of steps. -/
def flagReach (Y : FlagVertex K V n) : ℕ → FlagVertex K V n → Prop
  | 0, X => Y = X
  | t+1, X => ∃ Z, flagReach Y t Z ∧ flagStep Z X

end NCG
