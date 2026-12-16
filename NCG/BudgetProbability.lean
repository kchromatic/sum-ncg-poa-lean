import NCG.BudgetCycles
import NCG.BudgetProbabilityCore

/-! Balanced buyers for the positive-budget variant of the game. -/

namespace NCG
open Finset
open scoped Classical
variable {V : Type} [Fintype V]

/-- Every vertex buys half its incident edges, rounded up or down. The
same simultaneous repair bound as for independently oriented edges holds. -/
theorem balancedBuyerProfile (G : V → V → Prop) (L : ℕ) (ρ P : ℝ)
    (hc : conn G) (hirr : ∀ x, ¬ G x x) (hsym : ∀ x y, G x y → G y x)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (hL : 0 < L) (hP : 0 < P)
    (hB : ∀ z, ((ball G L z).card : ℝ) ≤ (1+2/40)*P)
    (hO : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    ∃ S : V → Finset V, graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
      ∀ u z, ¬G u z → (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5*P/8 := by
  exact balancedBuyerProfile_of_decomposition G L ρ P hc (decompose G hirr hsym)
    hp hr hn hL hP hB hO

end NCG
