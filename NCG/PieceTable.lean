import NCG.BudgetCycles

/-!
# Computing a table of independently orientable pieces

Given a routine selecting a directed piece from each nonempty simple
graph, remove its edges in both directions and repeat. Both the current
graph and the selected orientation are stored as finite sets of ordered
pairs. In particular, a query to the residual graph never recursively
reruns any previous piece searches.

The loop starts with one unit of fuel per ordered adjacency. Each
successful iteration removes at least one such pair. The correctness
proof reuses the orientation and balance lemmas in BudgetCycles.
-/

namespace NCG.Budget
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev adj (D : Finset (V × V)) (u v : V) : Prop := (u,v) ∈ D

private def pairs (G : V → V → Prop) [DecidableRel G] : Finset (V × V) :=
  univ.filter (fun p => G p.1 p.2)

omit [DecidableEq V] in
private theorem pairs_adj (G : V → V → Prop) [DecidableRel G] :
    adj (pairs G) = G := by
  funext u v
  simp [adj, pairs]

private def removeBoth (D A : Finset (V × V)) : Finset (V × V) :=
  D.filter fun p => p ∉ A ∧ p.swap ∉ A

omit [Fintype V] in
private theorem removeBoth_adj (D A : Finset (V × V)) :
    adj (removeBoth D A) = rest (adj D) (adj A) := by
  funext u v
  simp [adj, removeBoth, rest]

omit [Fintype V] in
private theorem removeBoth_lt {D A : Finset (V × V)} (ha : Piece (adj D) (adj A)) :
    (removeBoth D A).card < D.card := by
  obtain ⟨u,v,huv⟩ := ha.edge
  apply card_lt_card
  refine ⟨filter_subset _ _, ?_⟩
  intro h
  exact (mem_filter.mp (h (show (u,v) ∈ D from ha.sub _ _ huv))).2.1 huv

/-- One row offers the forward and the reverse orientation. -/
private def row (A : Finset (V × V)) (u : V) (b : Bool) : Finset V :=
  univ.filter fun v => (if b then (u,v) else (v,u)) ∈ A

private theorem row_eq (A : Finset (V × V)) : row A = side (adj A) := by
  funext u b
  ext v
  cases b <;> simp [row, adj]

variable (pick : ∀ H : V → V → Prop, [DecidableRel H] → V → V → Bool)

private def selected (D : Finset (V × V)) : Finset (V × V) :=
  let choose := pick (adj D)
  pairs (fun u v => choose u v = true)

private def tableLoop : ℕ → Finset (V × V) → Σ m : ℕ, Fin m → V → Bool → Finset V
  | 0, _ => ⟨0, Fin.elim0⟩
  | fuel + 1, D =>
    if D = ∅ then ⟨0, Fin.elim0⟩
    else
      let A := selected pick D
      let tail := tableLoop fuel (removeBoth D A)
      ⟨tail.1 + 1, Fin.cons (row A) tail.2⟩

/-- An executable decomposition, parametrized by the piece-selection routine. -/
def pieceTable (G : V → V → Prop) [DecidableRel G] :
    Σ m : ℕ, Fin m → V → Bool → Finset V :=
  let D := pairs G
  tableLoop pick D.card D

variable (hpick : ∀ (H : V → V → Prop) [DecidableRel H],
  (∀ u, ¬ H u u) → (∀ u v, H u v → H v u) → (∃ u v, H u v) →
  Piece H (fun u v => pick H u v = true))

include hpick

private theorem tableLoop_spec (fuel : ℕ) (D : Finset (V × V)) (hf : D.card ≤ fuel)
    (hi : ∀ u, ¬ adj D u u) (hs : ∀ u v, adj D u v → adj D v u) :
    (tableLoop pick fuel D).1 ≤ D.card ∧
    Decomposes (adj D) (tableLoop pick fuel D).2 := by
  induction fuel generalizing D with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)
    exact ⟨Nat.zero_le _, empty_decomp_spec (by simp [adj, he])⟩
  | succ fuel ih =>
    rw [tableLoop]
    split
    next he =>
      rw [if_pos he]
      exact ⟨Nat.zero_le _, empty_decomp_spec (by simp [adj, he])⟩
    next hne =>
      rw [if_neg hne]
      let A := selected pick D
      have ha : Piece (adj D) (adj A) := by
        unfold A selected
        rw [pairs_adj]
        obtain ⟨⟨u,v⟩, huv⟩ := nonempty_iff_ne_empty.mpr hne
        exact hpick (adj D) hi hs ⟨u,v,huv⟩
      have less := removeBoth_lt ha
      have hirr : ∀ u, ¬ adj (removeBoth D A) u u := by
        rw [removeBoth_adj]
        exact fun u h => hi u h.1
      have hsym : ∀ u v, adj (removeBoth D A) u v → adj (removeBoth D A) v u := by
        rw [removeBoth_adj]
        exact fun u v h => ⟨hs u v h.1, h.2.2, h.2.1⟩
      obtain ⟨hn,ht⟩ := ih (removeBoth D A) (by omega) hirr hsym
      rw [removeBoth_adj] at ht
      refine ⟨Nat.succ_le_of_lt (hn.trans_lt less), ?_⟩
      dsimp only
      rw [row_eq]
      exact ha.cons_spec hi hs ht

/-- The returned table has at most n² rows. All of its orientations give
exactly G, assign each edge once, and round each outdegree to half its
degree. The weight identities needed for the payer argument hold as well. -/
theorem pieceTable_spec (G : V → V → Prop) [DecidableRel G]
    (hirr : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u) :
    (pieceTable pick G).1 ≤ Fintype.card V ^ 2 ∧ Decomposes G (pieceTable pick G).2 := by
  obtain ⟨hb, ht⟩ := tableLoop_spec pick hpick _ (pairs G) le_rfl
    (by rw [pairs_adj]; exact hirr) (by rw [pairs_adj]; exact hs)
  rw [pairs_adj] at ht
  refine ⟨hb.trans ?_, ht⟩
  rw [sq, ← Fintype.card_prod]
  exact card_le_univ _

end NCG.Budget

