import NCG.Incidence
import NCG.NewTransfer

/-!
# From compatibility walks to the sharp transfer hypotheses

The folded relation keeps stationary steps. Covering is supplied by the
simultaneous preferred choices and overlap by the bound in the bipartite
graph. The only other counting input is the exact number of destinations
that force a given first step. No order estimate or transitivity is needed.
-/

open scoped Classical

namespace NCG.Fold

variable {K : Type} [Field K] [Finite K] {k : ℕ} [Fintype (E K k)]

theorem exactWalkData (hk : 2 ≤ k)
    (hexact : ∀ u v : E K k, R u v →
      Nat.card {x // Transfer.exclusive R (2*k-1) u v x} = (Nat.card K)^(k*(2*k-1))) :
    Transfer.ExactWalkData (@R K _ k) k (Nat.card K) where
  symm _ _ h := symm h
  degree := regular_card
  cover u x := (even_endpoints u x (by omega)).mp (Incidence.covering u x)
  overlap := by
    intro v z hne
    have hh := Incidence.overlap hk (pol K k v) (pol K k z) ((pol K k).injective.ne hne)
    refine le_trans (Nat.mul_le_mul_right _ ?_) hh
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hodd : (2*k-1)%2 = 1 := by omega
    apply Nat.card_le_card_of_injective (fun x ↦ ⟨x.1,
      (odd_endpoints v x.1 hodd).mpr x.2.1, (odd_endpoints z x.1 hodd).mpr x.2.2⟩)
    intro x y heq
    have he := congrArg Subtype.val heq
    exact Subtype.ext he
  exactCount := hexact

end NCG.Fold
