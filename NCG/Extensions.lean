import NCG.Paper
import NCG.FoldDegree
import NCG.Copying
import NCG.BudgetGame
import NCG.BudgetProbability

/-! Extra results in the review materials. Nothing from this file is required
for the paper theorems. All three applications concern the very same graph. -/
namespace NCG
open Finset
open scoped Classical

private theorem degree_nearly_regular {V : Type} [Fintype V] {k q : ℕ}
    {R : V → V → Prop} (hg : Geometry R k q) (u : V) :
    (q+1)^k ≤ (nbr (eraseLoops R) u).card + 1 := by
  have sub : nbr R u ⊆ insert u (nbr (eraseLoops R) u) := by
    intro x h
    by_cases hne : u = x
    · exact mem_insert.mpr (.inl hne.symm)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,hne⟩))
  exact (hg.degree u).symm.le.trans ((card_le_card sub).trans (card_insert_le _ _))

/-- The equilibrium in the original game may be made balanced. In the
prescribed-budget game the same profile then witnesses the lower bound.
Another assignment of buyers on the same graph fails to be Nash at every price. -/
theorem Paper.extensions (k q : ℕ) (hk : 2 ≤ k) (hprime : IsPrimePow q) (hq : 2^15*k^5 ≤ q) :
    let d := (q+1)^k
    ∃ (V : Type) (_ : Fintype V) (S : V → Finset V),
      q^(2*k^2) ≤ Fintype.card V ∧ Fintype.card V ≤ d^(2*k) ∧
      ProfileResult S k d ∧ (∃ u, (nbr (graph S) u).card = d) ∧
      (∀ u, (nbr (graph S) u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr (graph S) u).card+1) ∧
      (∀ u, (d-1)/2 ≤ (S u).card ∧ (S u).card ≤ (d+1)/2) ∧
      (∀ u v, (S u).card ≤ (S v).card + 1) ∧
      Budget.Conclusion (fun u => (S u).card) S k ∧
      (∃ T : V → Finset V, graph T = graph S ∧ valid T ∧
        (∀ u v, v ∈ T u → u ∉ T v) ∧ ∀ α : ℝ, ¬nash T α) := by
  intro d
  obtain ⟨V, iV, R, hg, hd, hx⟩ := geometry_exact_degree k q hk hprime
  have h := transfer hk hq hg
  have hs : ∀ x y, eraseLoops R x y → eraseLoops R y x :=
    fun x y hxy => ⟨hg.symm x y hxy.1, hxy.2.symm⟩
  have hk0 : 0 < k := by omega
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  obtain ⟨S, he, hv, ho, hb, hp⟩ := balancedBuyerProfile (eraseLoops R) (2*k) (3*(k:ℝ)^2/q)
    ((d:ℝ)^(2*k-1)) h.connected (fun _ hx' => hx'.2 rfl) hs
    (by positivity) h.sparse (estimate_size hk h).1 (by omega) (by positivity)
    (ball_for_game hk h.connected hd h.large) h.overlap
  have hS := profileResult hk h hd he hv ho hp
  have h40 : 40 ≤ d := h.large
  have hb' (u : V) : (d-1)/2 ≤ (S u).card ∧ (S u).card ≤ (d+1)/2 := by
    have hu := hb u
    have hr : d ≤ (nbr (eraseLoops R) u).card + 1 := degree_nearly_regular hg u
    have hm : (nbr (eraseLoops R) u).card ≤ d := hd u
    omega
  refine ⟨V,iV,S,hg.size,h.upper,hS,he.symm ▸ hx,by rw [he]; exact hb,hb',?_,?_,?_⟩
  · intro u v
    have h1 := hb' u
    have h2 := hb' v
    omega
  · exact Budget.result hk S (hS.2.2.2 _ le_rfl (margins hk h.large).2).1 ho hS.2.1
      (fun u => by have hu := hb' u; omega)
  · rw [he]
    exact copying_no_nash hk hg h

end NCG
