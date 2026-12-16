import NCG.Time.Program

/-!
# Exact agreement with the original algorithm

A Boolean purchase matrix has one entry for each ordered pair. Ignoring
empty padding, the computed output agrees entry by entry with assign,
including every tie in the path search and in the choice of direction.
-/

namespace NCG.Time
open Finset Budget Deterministic
variable {n m : ℕ}

private theorem choose_collect (g : Matrix n Bool) (hc : conn (rel g))
    (L : ℕ) (hL : 0 < L)
    (a : Fin (n*n) → Matrix n Bool) (E : Fin m → Fin n → Bool → Finset (Fin n))
    (hE : Decomposes (rel g) E) (h : Represents a E) :
    decode (collect.eval n (choose.eval n (g,dist (rel g),L,a))) =
      profile (rel g) L E := by
  let μ := maxOverlap (rel g) L
  let t := allLoads.eval n (g,dist (rel g),L,a)
  let w := table (rel g) L E
  have hμ : μ ≤ n := by simpa only [Fintype.card_fin] using maxOverlap_card_le (rel g) L
  have hw : ∀ i c b, w i c b ≤ μ := table_le (rel g) L E hc hL hE.1
  have ha (i : Fin m) (c : Pair (rel g)) (b : Bool) :
      loadAt (t (Fin.castLE h.bound i)) c.val.1 c.val.2 b = w i c b := by
    unfold t
    rw [allLoads_eval]
    exact loads_eval g L hc E i _ (h.live i) c b
  have hc' : choose.eval n (g,dist (rel g),L,a) = (a,orientBits.eval n (g,μ,t)) := by
    simp only [choose, Term.eval, overlapSize_eval g L hc, μ, t]
  rw [hc']
  have hdecode := decode_collect a (orientBits.eval n (g,μ,t)) E h (orient μ w)
    (orientBits_eval g μ t w h.bound hμ hw ha)
  rw [hdecode]
  funext u
  ext v
  simp only [profile, mem_biUnion, mem_univ, true_and, μ, w]
  apply exists_congr
  intro j
  have heq : ∀ (I J : Fintype (Pair (rel g))), @orient _ I μ m w = @orient _ J μ m w := by
    intro I J; rw [Subsingleton.elim I J]
  exact iff_of_eq (congrArg (fun f => v ∈ E j u (f j)) (heq _ _))

/-- For any positive L, every entry matches the old executable assignment.
No private-set or overlap assumptions are needed for this comparison. -/
theorem withLength_agrees (g : Matrix n Bool) (hc : conn (rel g))
    (hi : ∀ u, ¬ rel g u u) (hs : ∀ u v, rel g u v → rel g v u)
    (L : ℕ) (hL : 0 < L) :
    decode (withLength.eval n (g,L)) = (assign (rel g) L).1 := by
  have h := pieces_eval find find_eval g hi hs
  have hE := (pieceTable_spec findPiece findPiece_spec (rel g) hi hs).2
  have eq := choose_collect g hc L hL _ _ hE h
  have old := run_profile (rel g) (distanceTable (rel g)) (distanceTable_eq (rel g) hc)
    hc L (pieceTable findPiece (rel g)).2
  have cal : withLength.eval n (g,L) =
      collect.eval n (choose.eval n (g,dist (rel g),L,(pieces find).eval n g)) := by
    simp only [withLength, Term.eval, distance_eval g hc]
  rw [cal, eq]
  exact old.symm

/-- On a connected graph of positive diameter, the graph-only program
chooses the same purchases as the algorithm supplied with that diameter. -/
theorem buyer_agrees (g : Matrix n Bool) (hc : conn (rel g))
    (hi : ∀ u, ¬ rel g u u) (hs : ∀ u v, rel g u v → rel g v u)
    (L : ℕ) (hL : 0 < L) (hd : ∀ u v, dist (rel g) u v ≤ L)
    (hatt : ∃ u v, dist (rel g) u v = L) :
    decode (buyer.eval n g) = (assign (rel g) L).1 := by
  have e : buyer.eval n g = withLength.eval n (g,L) := by
    simp only [buyer, withLength, Term.eval, distance_eval g hc,
      longest_eval (dist (rel g)) hd hatt]
  rw [e]
  exact withLength_agrees g hc hi hs L hL

end NCG.Time
