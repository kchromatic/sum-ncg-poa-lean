import NCG.FoldDegree
import NCG.Paper

/-! The concrete underlying graph in the finite theorem. These statements
also work for any presentation of the finite field, not just the field
obtained by invoking prime-power existence. -/
namespace NCG.Paper
open NCG.Fold DegreeDiameter Module
open scoped Classical

variable (K : Type) [Field K] [Finite K] (k : ℕ)

theorem numberOfFlags :
    Nat.card (E K k) = Nat.card (O K k) ∧
    Nat.card (E K k) = qFactorial (Nat.card K) (2*k+1) / (Nat.card K+1)^k ∧
    (Nat.card K)^(2*k^2) ≤ Nat.card (E K k) := by
  refine ⟨Nat.card_congr (pol K k), ?_, card_lower k⟩
  apply natCard_evenPartialFlag_eq_qFactorial_div
  simp [Space]

/-- Every folded flag graph in the asserted regime actually supports the
profile. Adjacency is the compatibility of u with the orthogonal dual of v,
excluding u itself. The maximum degree is attained at the coordinate flag. -/
theorem flags [Fintype (E K k)] (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ Nat.card K) :
    let q := Nat.card K
    let d := (q+1)^k
    q^(2*k^2) ≤ Fintype.card (E K k) ∧ Fintype.card (E K k) ≤ d^(2*k) ∧
    ∃ S : E K k → Finset (E K k),
      (∀ u v, (MathlibGame.network S).Adj u v ↔ u ≠ v ∧ Compatible u (pol K k v)) ∧
      (MathlibGame.network S).degree (coord K k) = d ∧ ProfileResult S k d := by
  obtain ⟨hl,hu,S,hadj,hdegree,_,hS,_⟩ := flagsWithMargin K k hk hq
  exact ⟨hl,hu,S,hadj,hdegree,hS⟩

end NCG.Paper
