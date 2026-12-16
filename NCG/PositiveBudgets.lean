import NCG.MarginFlags

/-! The budget corollary, projected from the strengthened joint statements. -/

namespace NCG.Paper
open Finset Fold DegreeDiameter
open scoped Classical

/-- Corollary 5.2 on the exact flag graph over any presentation of the field. -/
theorem positiveBudgetFlags (K : Type) [Field K] [Finite K] (k : ℕ) [Fintype (E K k)]
    (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ Nat.card K) :
    letI : Nonempty (E K k) := ⟨coord K k⟩
    let d := (Nat.card K+1)^k
    (Nat.card K)^(2*k^2) ≤ Fintype.card (E K k) ∧ Fintype.card (E K k) ≤ d^(2*k) ∧
    ∃ S : E K k → Finset (E K k),
      (∀ u v, (MathlibGame.network S).Adj u v ↔ u ≠ v ∧ Compatible u (pol K k v)) ∧
      (MathlibGame.network S).degree (coord K k) = d ∧ BudgetWitness S k d := by
  letI : Nonempty (E K k) := ⟨coord K k⟩
  intro d
  obtain ⟨hl,hu,S,hadj,hd,_,hS,_⟩ := positiveBudgetFlagsWithMargin K k hk hq
  exact ⟨hl,hu,S,hadj,hd,hS⟩

/-- The same profile works for all real disconnected-pair penalties M ≥ n². -/
theorem positiveBudgets (k q : ℕ) (hk : 2 ≤ k) (hprime : IsPrimePow q) (hq : 2^15*k^5 ≤ q) :
    let d := (q+1)^k
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (S : V → Finset V),
      q^(2*k^2) ≤ Fintype.card V ∧ Fintype.card V ≤ d^(2*k) ∧
      (∃ u, (MathlibGame.network S).degree u = d) ∧ BudgetWitness S k d := by
  let K := PrimePowerField ⟨q,hprime⟩
  letI : Fintype (E K k) := Fintype.ofFinite _
  letI : Nonempty (E K k) := ⟨coord K k⟩
  have hK : Nat.card K = q := natCard_primePowerField ⟨q,hprime⟩
  have h := positiveBudgetFlags K k hk (hK.symm ▸ hq)
  rw [hK] at h
  obtain ⟨hl,hu,S,_,hd,hS⟩ := h
  exact ⟨E K k,inferInstance,inferInstance,S,hl,hu,⟨coord K k,hd⟩,hS⟩

end NCG.Paper
