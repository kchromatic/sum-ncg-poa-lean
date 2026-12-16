import NCG.BudgetChains

/-!
# Finding a directed piece by extending a path

The existential proof in BudgetChains can start from a longest path.
To compute a piece it suffices to start at *any* edge and extend the
path greedily, reversing it when the first endpoint is stuck.  A repeated
vertex closes a simple cycle, and two stuck endpoints give a leaf-to-leaf
path. Each recursive step adds a new vertex. The order on the vertices
is used only to break ties.
-/

open Finset

namespace NCG.Budget

variable {V : Type} {G : V → V → Prop} {n : ℕ} {x : ℕ → V}

/-- The explicit chain used in the proof of Chain.prepend. -/
theorem Chain.prepend' (hc : Chain G n x) {u : V} (hu : G u (x 0))
    (hfresh : ∀ i, i ≤ n → x i ≠ u) :
    Chain G (n+1) (fun i => if i = 0 then u else x (i-1)) := by
  refine ⟨by omega, ?_, ?_⟩
  · rintro (_|i) hi
    · exact hu
    · simpa using hc.adj i (by omega)
  · rintro (_|i) (_|j) hi hj he
    · rfl
    · exact (hfresh j (by omega) (by simpa using he.symm)).elim
    · exact (hfresh i (by omega) (by simpa using he)).elim
    · exact congrArg Nat.succ (hc.inj i j (by omega) (by omega) (by simpa using he))

namespace Greedy

variable [LinearOrder V]

/-- Test the n forward arcs, and the closing arc in the cycle case. -/
def arcs (n : ℕ) (x : ℕ → V) (closed : Bool) (u v : V) : Bool :=
  decide ((∃ i : Fin n, x i.val = u ∧ x (i.val+1) = v) ∨
    (closed = true ∧ x n = u ∧ x 0 = v))

theorem arcs_eq (n : ℕ) (x : ℕ → V) (closed : Bool) :
    (fun u v => arcs n x closed u v = true) = arc n x (closed = true) := by
  funext u v
  apply propext
  simp only [arcs, decide_eq_true_eq]
  constructor
  · rintro (⟨i, rfl, rfl⟩ | ⟨h, rfl, rfl⟩)
    · exact ⟨i.val, i.val+1, by omega, by omega, rfl, rfl, Or.inl rfl⟩
    · exact ⟨n, 0, le_rfl, Nat.zero_le _, rfl, rfl, Or.inr ⟨h,rfl,rfl⟩⟩
  · rintro ⟨i,j,hi,hj,rfl,rfl,rfl|⟨h,rfl,rfl⟩⟩
    · exact Or.inl ⟨⟨i, by omega⟩, rfl, rfl⟩
    · exact Or.inr ⟨h,rfl,rfl⟩

variable [Fintype V]

/-- The possible extra neighbours of the first vertex. -/
def options (G : V → V → Prop) [DecidableRel G] (x : ℕ → V) : Finset V :=
  univ.filter (fun v => G (x 0) v ∧ v ≠ x 1)

theorem stuck [DecidableRel G] (h : ¬(options G x).Nonempty) : Leaf G (x 0) := by
  have he (v : V) (hv : G (x 0) v) : v = x 1 := by
    by_contra hn
    exact h ⟨v, mem_filter.mpr ⟨mem_univ _, hv, hn⟩⟩
  exact fun a b ha hb => (he a ha).trans (he b hb).symm

/-- Try the other endpoint if the first one is stuck. -/
def prepare (G : V → V → Prop) [DecidableRel G] (n : ℕ) (x : ℕ → V) : ℕ → V :=
  if (options G x).Nonempty then x else fun i => x (n-i)

theorem prepare_chain [DecidableRel G] (hs : ∀ u v, G u v → G v u) (hx : Chain G n x) :
    Chain G n (prepare G n x) := by
  unfold prepare
  split
  · exact hx
  · exact hx.reverse hs

theorem stuck_both [DecidableRel G] (h : ¬(options G (prepare G n x)).Nonempty) :
    Leaf G (prepare G n x 0) ∧ Leaf G (prepare G n x n) := by
  refine ⟨stuck h, ?_⟩
  unfold prepare at h ⊢
  split
  next hc => rw [if_pos hc] at h; exact (h hc).elim
  next hc => simpa using stuck hc

/-- One step chooses an extra neighbour u, if one exists. If u occurs
at position j we return the cycle on the prefix up to j. Otherwise we
put u in front and repeat. The zero-fuel case is unreachable on a
nonempty simple graph with the initial fuel used below. -/
def grow (G : V → V → Prop) [DecidableRel G] : ℕ → ℕ → (ℕ → V) → V → V → Bool
  | 0, _, _ => fun _ _ => false
  | fuel+1, n, x =>
    let y := prepare G n x
    let s := options G y
    if hs : s.Nonempty then
      let u := s.min' hs
      let seen := (range (n+1)).filter (fun j => y j = u)
      if hj : seen.Nonempty then arcs (seen.min' hj) y true
      else grow G fuel (n+1) (fun i => if i = 0 then u else y (i-1))
    else arcs n y false


theorem grow_spec [DecidableRel G] (hirr : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    (fuel : ℕ) (hx : Chain G n x) (hbound : Fintype.card V < n + fuel) :
    Piece G (fun u v => grow G fuel n x u v = true) := by
  induction fuel generalizing n x with
  | zero => have := hx.bound; omega
  | succ fuel ih =>
    let y := prepare G n x
    have hy : Chain G n y := prepare_chain hs hx
    let s := options G y
    simp only [grow]
    by_cases h : s.Nonempty
    · rw [dif_pos h]
      let u := s.min' h
      have hu : G (y 0) u ∧ u ≠ y 1 := (mem_filter.mp (s.min'_mem h)).2
      let seen := (range (n+1)).filter (fun j => y j = u)
      by_cases hj : seen.Nonempty
      · rw [dif_pos hj, arcs_eq]
        let j := seen.min' hj
        have hmem : j ∈ range (n+1) ∧ y j = u := mem_filter.mp (seen.min'_mem hj)
        have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hmem.1)
        have hj0 : j ≠ 0 := by
          intro he
          have he' : y 0 = u := (congrArg y he.symm).trans hmem.2
          exact hirr _ (he' ▸ hu.1)
        have hj1 : j ≠ 1 := fun he => hu.2 (hmem.2.symm.trans (congrArg y he))
        have hc : Chain G j y :=
          ⟨by omega, fun i hi => hy.adj i (by omega),
            fun a b ha hb => hy.inj a b (by omega) (by omega)⟩
        have hclose : G (y j) (y 0) := by rw [hmem.2]; exact hs _ _ hu.1
        exact chain_piece hs hc _ (fun _ => ⟨by omega, hclose⟩) (fun h => (h rfl).elim)
      · rw [dif_neg hj]
        have hfresh : ∀ i, i ≤ n → y i ≠ u :=
          fun i hi he => hj ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩⟩
        exact ih (hy.prepend' (hs _ _ hu.1) hfresh) (by omega)
    · rw [dif_neg h, arcs_eq]
      exact chain_piece hs hy _ (fun hc => by contradiction) (fun _ => stuck_both h)

end Greedy

variable [Fintype V] [LinearOrder V]

/-- Start at the lexicographically first edge, then greedily find a
cycle or a leaf-to-leaf path. Return no arcs if the graph is empty. -/
def findPiece (G : V → V → Prop) [DecidableRel G] : V → V → Bool :=
  let starts := univ.filter (fun u => ∃ v, G u v)
  if h : starts.Nonempty then
    let u := starts.min' h
    let ends := univ.filter (G u)
    if he : ends.Nonempty then
      let v := ends.min' he
      Greedy.grow G (Fintype.card V) 1 (fun i => if i = 0 then u else v)
    else fun _ _ => false
  else fun _ _ => false

theorem findPiece_spec (G : V → V → Prop) [DecidableRel G] (hirr : ∀ u, ¬ G u u)
    (hs : ∀ u v, G u v → G v u) (h : ∃ u v, G u v) :
    Piece G (fun u v => findPiece G u v = true) := by
  let starts := univ.filter (fun u => ∃ v, G u v)
  have hn : starts.Nonempty := by
    obtain ⟨u, hu⟩ := h
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  let u := starts.min' hn
  let ends := univ.filter (G u)
  have he : ends.Nonempty := by
    obtain ⟨v,hv⟩ := (mem_filter.mp (starts.min'_mem hn)).2
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  let v := ends.min' he
  have huv : G u v := (mem_filter.mp (ends.min'_mem he)).2
  have hne : u ≠ v := fun h => hirr _ (h ▸ huv)
  have hstart : Chain G 1 (fun i => if i = 0 then u else v) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact huv
    · intro i j hi hj hij
      split_ifs at hij <;> first | omega | exact (hne hij).elim | exact (hne hij.symm).elim
  simp only [findPiece]
  rw [dif_pos hn, dif_pos he]
  exact Greedy.grow_spec hirr hs (Fintype.card V) hstart (by omega)

end NCG.Budget
