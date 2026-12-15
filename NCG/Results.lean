import NCG.Defs

namespace NCG

/-- A single graph on n vertices witnesses the whole closed price interval.
For each price we quantify over a true social optimum, minimizing over all valid
connected profiles. Disconnected profiles have infinite cost by convention. -/
def Witness (k n : ℕ) (lo hi r : ℝ) (d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (S : V → Finset V), Fintype.card V = n ∧
    (∀ u, (nbr (graph S) u).card ≤ d) ∧
    ((∀ u v, dist (graph S) u v ≤ 2*k) ∧ ∃ u v, dist (graph S) u v = 2*k) ∧
    strictSwap (graph S) ∧
    ∀ α, lo ≤ α → α ≤ hi → strictNE S α ∧
      ∃ T : V → Finset V, valid T ∧ conn (graph T) ∧
        (∀ U : V → Finset V, valid U → conn (graph U) → social T α ≤ social U α) ∧
        0 < social T α ∧ r ≤ social S α / social T α

end NCG
