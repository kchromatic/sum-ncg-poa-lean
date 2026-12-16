import NCG.BudgetGame

/-!
# An executable all-pairs distance table

Starting from the empty relation, each round adds the diagonal and
prepends one graph edge to every reachability witness from the preceding
round. The resulting relation is a finite set of ordered pairs, stored
at the front of a list. A membership test uses that set directly, so it
does not recursively recompute the preceding round.

For a connected graph on n vertices the distance of each pair is the
number of rounds among the first n in which the pair is still missing.
The proof works for directed relations as well.
-/

namespace NCG.Deterministic
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Add one round to the list of materialized reachability relations. -/
private def nextRound (G : V → V → Prop) [DecidableRel G]
    (tables : List (Finset (V × V))) : List (Finset (V × V)) :=
  let previous := tables.headD ∅
  let current := univ.filter (fun p : V × V ↦
    p.1 = p.2 ∨ ∃ z, G p.1 z ∧ (z, p.2) ∈ previous)
  current :: tables

/-- At time t, the newest table contains the pairs at distance less than t. -/
private def rounds (G : V → V → Prop) [DecidableRel G] : ℕ → List (Finset (V × V))
  | 0 => []
  | t + 1 => nextRound G (rounds G t)

private theorem rounds_spec (G : V → V → Prop) [DecidableRel G] (hc : conn G)
    (t : ℕ) (x y : V) :
    (x, y) ∈ (rounds G t).headD ∅ ↔ dist G x y < t := by
  induction t generalizing x with
  | zero => simp [rounds]
  | succ t ih =>
    simp only [rounds, nextRound, List.headD_cons, mem_filter, mem_univ, true_and, ih]
    constructor
    · rintro (rfl | ⟨z, hxz, hzy⟩)
      · simp
      · have h := dist_le (show steps G (dist G z y + 1) x y from ⟨z, hxz, dist_steps hc z y⟩)
        omega
    · intro h
      have hw := dist_steps hc x y
      cases he : dist G x y with
      | zero =>
        rw [he, steps] at hw
        exact Or.inl hw
      | succ m =>
        rw [he, steps] at hw
        obtain ⟨z, hxz, hzy⟩ := hw
        exact Or.inr ⟨z, hxz, (dist_le hzy).trans_lt (by omega)⟩

/-- Count how many stored relations exclude the queried pair. -/
def lookupDistance (tables : List (Finset (V × V))) (x y : V) : ℕ :=
  tables.countP fun R ↦ decide ((x, y) ∉ R)

private theorem lookupDistance_spec (G : V → V → Prop) [DecidableRel G] (hc : conn G)
    (t : ℕ) (x y : V) :
    lookupDistance (rounds G t) x y = min t (dist G x y) := by
  induction t with
  | zero => simp [rounds, lookupDistance]
  | succ t ih =>
    have h := rounds_spec G hc (t + 1) x y
    rw [rounds, nextRound, List.headD_cons] at h
    unfold lookupDistance at ih ⊢
    rw [rounds, nextRound, List.countP_cons, ih]
    simp only [decide_eq_true_eq, h]
    split <;> omega

/-- The list of n reachability tables. Bind this list once and pass
it to lookupDistance to share all the rounds across multiple queries. -/
def buildDistanceTable (G : V → V → Prop) [DecidableRel G] : List (Finset (V × V)) :=
  rounds G (Fintype.card V)

theorem buildDistanceTable_length (G : V → V → Prop) [DecidableRel G] :
    (buildDistanceTable G).length = Fintype.card V := by
  suffices h : ∀ t, (rounds G t).length = t from h _
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [rounds, nextRound, List.length_cons, ih]

/-- At most n³ pair entries are stored over the entire run. -/
theorem buildDistanceTable_size (G : V → V → Prop) [DecidableRel G] :
    ((buildDistanceTable G).map Finset.card).sum ≤ Fintype.card V ^ 3 := by
  have bound (t : ℕ) : ((rounds G t).map Finset.card).sum ≤ t * Fintype.card V ^ 2 := by
    induction t with
    | zero => simp [rounds]
    | succ t ih =>
      rw [rounds, nextRound, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
      apply Nat.add_le_add ih
      rw [sq, ← Fintype.card_prod]
      exact card_le_univ _
  simpa only [buildDistanceTable, pow_succ' (Fintype.card V) 2] using bound (Fintype.card V)

/-- Distances from a decidable adjacency relation. A pair that never
becomes reachable returns n. -/
def distanceTable (G : V → V → Prop) [DecidableRel G] : V → V → ℕ :=
  lookupDistance (buildDistanceTable G)

theorem distanceTable_eq (G : V → V → Prop) [DecidableRel G] (hc : conn G) :
    distanceTable G = dist G := by
  funext x y
  exact (lookupDistance_spec G hc _ x y).trans (min_eq_right (Budget.dist_lt_card hc x y).le)

end NCG.Deterministic
