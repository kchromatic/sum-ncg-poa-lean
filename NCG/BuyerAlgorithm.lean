import NCG.BuyerTable
import NCG.DistanceTable
import NCG.PieceTable
import NCG.FindPiece

/-!
# An executable buyer assignment, starting with the graph alone

Give the vertices any linear order. No proof, distance oracle, decomposition
or random seed is part of the input. The output contains a purchase set
per vertex and a count of the tentative potential entries computed in
the orientation phase. This counter measures one part of the algorithm.
-/

namespace NCG.Deterministic
open Finset Budget

variable {V : Type} [Fintype V] [LinearOrder V]

/-- Orient cycles and leaf-to-leaf paths, breaking ties by the given
vertex order in the decomposition and by preferring true in the update. -/
def assign (G : V → V → Prop) [DecidableRel G] (L : ℕ) : (V → Finset V) × ℕ :=
  let layers := buildDistanceTable G
  let pieces := pieceTable findPiece G
  run G (lookupDistance layers) L pieces.2

/-- Each execution uses a correct distance matrix and a valid table of
at most n² pieces. No size or sparsity bound is needed to justify those
two steps. -/
theorem assign_eq (G : V → V → Prop) [DecidableRel G] (L : ℕ)
    (hc : conn G) (hirr : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    (hn : 2 ≤ Fintype.card V) :
    let E := pieceTable findPiece G
    E.1 ≤ Fintype.card V ^ 2 ∧ Decomposes G E.2 ∧
    (assign G L).1 = profile G L E.2 ∧ (assign G L).2 ≤ 2 * Fintype.card V ^ 4 := by
  obtain ⟨hb,he⟩ := pieceTable_spec findPiece findPiece_spec G hirr hs
  exact ⟨hb,he,run_profile G (distanceTable G) (distanceTable_eq G hc) hc L _,
    run_updates G (distanceTable G) L _ (by simpa only [sq] using hb) hn⟩

/-- Lemma 2.3, for the actual output of the deterministic algorithm.
The count concerns the two tentative entries per piece and ordered pair. -/
theorem assign_spec (G : V → V → Prop) [DecidableRel G] (L : ℕ) (ρ P : ℝ)
    (hc : conn G) (hirr : ∀ x, ¬ G x x) (hsym : ∀ x y, G x y → G y x)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (hL : 0 < L) (hP : 0 < P)
    (hB : ∀ z, ((ball G L z).card : ℝ) ≤ (1+2/40)*P)
    (hO : letI : DecidableEq V := Classical.typeDecidableEq V;
      ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    letI : DecidableEq V := Classical.typeDecidableEq V
    let S := (assign G L).1
    (assign G L).2 ≤ 2 * Fintype.card V ^ 4 ∧
    graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
      ∀ u z, ¬G u z → (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5*P/8 := by
  obtain ⟨_,he,eq,hcount⟩ := assign_eq G L hc hirr hsym hn
  refine ⟨hcount,?_⟩
  rw [eq]
  exact profile_spec G L ρ P _ he hc hp hr hn hL hP hB hO

end NCG.Deterministic

namespace NCG.Deterministic
open Finset
open scoped Classical
variable {V : Type} [Fintype V]

/-- Every finite vertex type can be numbered. Instantiating the executable
algorithm with any such numbering removes the order from the statement. -/
theorem exists_assigned (G : V → V → Prop) (L : ℕ) (ρ P : ℝ)
    (hc : conn G) (hirr : ∀ x, ¬ G x x) (hsym : ∀ x y, G x y → G y x)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (hL : 0 < L) (hP : 0 < P)
    (hB : ∀ z, ((ball G L z).card : ℝ) ≤ (1+2/40)*P)
    (hO : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    ∃ S : V → Finset V, graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
      ∀ u z, ¬G u z → (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5*P/8 := by
  let e := Fintype.equivFin V
  letI : LinearOrder V := LinearOrder.lift' e e.injective
  exact ⟨(assign G L).1, (assign_spec G L ρ P hc hirr hsym hp hr hn hL hP hB hO).2⟩

end NCG.Deterministic
