import NCG.FoldCore

/-! The local condition (13) for a unique first step. -/

open DegreeDiameter Module

namespace NCG.Fold

variable {K : Type} [Field K] {k : ℕ}

/-- At each interior odd rank, the uniquely prescribed line lies in the
specified one-dimensional extension and misses its predecessor. -/
def forcedRanks (F : CompleteFlag K (Space K (2*k+1)) (2*k+1)) (X : E K k) : Prop :=
  ∀ (r : Fin (2*k+1+1)), r.val % 2 = 1 → (hr : r.val < 2*k+1) →
    let A := X.1 r.rev ⊓ F ⟨r.val+1, by omega⟩
    finrank K A = 1 ∧ A ≤ F r ∧ ¬ A ≤ F ⟨r.val-1, by omega⟩

end NCG.Fold
