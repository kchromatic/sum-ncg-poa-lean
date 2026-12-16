import NCG.Defs

/-!
Interface for the decomposition into independently orientable pieces.
Each piece offers at most one outgoing edge at a given vertex in each direction.
-/

open Finset
open scoped Classical

namespace NCG

/-- The properties of a specific table of orientable pieces. -/
def Decomposes {V : Type} [Fintype V] (G : V → V → Prop) {n : ℕ}
    (E : Fin n → V → Bool → Finset V) : Prop :=
    (∀ i u b, (E i u b).card ≤ 1) ∧
    (∀ u (w : V → ℝ), (∑ i, ((∑ v ∈ E i u true, w v) + (∑ v ∈ E i u false, w v))) =
      ∑ v ∈ nbr G u, w v) ∧
    (∀ f : Fin n → Bool, let S := fun u => univ.biUnion (fun i => E i u (f i))
      graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
      (∀ u (w : V → ℝ), ∑ v ∈ S u, w v = ∑ i, ∑ v ∈ E i u (f i), w v))

def Decomposition {V : Type} [Fintype V] (G : V → V → Prop) : Prop :=
  ∃ n : ℕ, ∃ E : Fin n → V → Bool → Finset V, Decomposes G E

end NCG
