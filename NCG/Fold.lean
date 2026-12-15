import NCG.FoldWalk
import NCG.Overlap

/-! # The finite flag construction for every prime-power field order -/

namespace NCG

/-- All six geometric inputs come from the same compatibility relation on
the even flags of the coordinate space over a field with q elements. -/
theorem geometry_exists (k q : ℕ) (hk : 2 ≤ k) (hq : IsPrimePow q) :
    ∃ (V : Type) (_ : Fintype V) (R : V → V → Prop), Geometry R k q := by
  apply Fold.geometry_exists_of_overlap k q hk hq
  exact fun Y Z h ↦ overlap hk Y Z h

end NCG
