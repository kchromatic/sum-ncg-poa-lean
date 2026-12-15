import NCG.Counts
import NCG.TransferWalk
import NCG.TransferNumerics

/-!
# From exact flag walks to distances in the simple graph

This module proves the sufficient estimates in Section 5 with the constants
used in the equilibrium proof. The first-vertex symmetry is a property of the
bipartite cover, not an automorphism assertion for the folded simple graph.
-/

open Finset
open scoped Classical

namespace NCG
namespace Transfer

variable {V : Type} [Fintype V] {R : V → V → Prop} {k q : ℕ}

theorem order_upper (h : Geometry R k q) :
    Fintype.card V ≤ ((q+1)^k)^(2*k) := by
  by_cases hv : Nonempty V
  · obtain ⟨u⟩ := hv
    have := card_steps_le (G := R) (fun x => (h.degree x).le) (2*k) u
    simpa [h.cover] using this
  · haveI : IsEmpty V := not_nonempty_iff.mp hv
    simp

theorem private_count (hk : 2 ≤ k) (h : Geometry R k q)
    {u v : V} (huv : R u v) :
    2 * Fintype.card V ≤ ((q+1)^k) * ((q+1)^k)^(2*k-1)
      + ((q+1)^k) * Nat.card {x // exclusive R (2*k-1) u v x} := by
  have count := exclusive_count_lower (nbr R u) (steps R (2*k-1))
      (exclusive R (2*k-1) u) (((q+1)^k)^(2*k-1)) (i₀ := v)
  rw [h.degree] at count
  apply count
  · intro x
    have hex := h.cover u x
    rw [show 2*k = 2*k-1+1 by omega, steps] at hex
    obtain ⟨w, hw, hx⟩ := hex
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, hx⟩
  · intro w _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_steps_le (G := R) (fun y => (h.degree y).le) _ _
  · intro w _ x hx he
    exact ⟨hx, fun z hz => he z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩
  · intro w hw
    obtain ⟨σ, τ, hu, hw', hm⟩ := h.transitive u w v (mem_filter.mp hw).2 huv
    exact equal_exclusive h.symm σ τ hu hw' hm (by omega)

/-- Every exclusive endpoint is a private target or belongs to the small
intersection between walks from the first neighbour and walks from the source. -/
theorem private_cover (hk : 2 ≤ k) (h : Geometry R k q)
    (hc : conn (eraseLoops R)) {u v : V} (huv : R u v) (hd : 2 ≤ (q+1)^k) :
    Nat.card {x // exclusive R (2*k-1) u v x} ≤
      (priv (eraseLoops R) (2*k) u v).card +
      (univ.filter (fun x => steps R (2*k-1) v x ∧ steps R (2*k-1) u x)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  have hex := (mem_filter.mp hx).2
  rcases em (steps R (2*k-1) u x) with h' | h'
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hex.1, h'⟩)
  · apply mem_union_left
    have he := exclusive_private h.symm hc huv (by rw [h.degree]; exact hd) hex h'
    rwa [show 2*k-1+1 = 2*k by omega] at he

theorem degree_le (h : Geometry R k q) (u : V) :
    (nbr (eraseLoops R) u).card ≤ (q+1)^k := by
  refine le_trans (card_le_card ?_) (h.degree u).le
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩

theorem ball_inter (hk : 2 ≤ k) (h : Geometry R k q) (hc : conn (eraseLoops R))
    (hd : 2 ≤ (q+1)^k) (v z : V) :
    (ball (eraseLoops R) (2*k) v ∩ ball (eraseLoops R) (2*k) z).card ≤
      (univ.filter (fun x => steps R (2*k-1) v x ∧ steps R (2*k-1) z x)).card +
      4*((q+1)^k)^(2*k-1-1) := by
  let T := 2*k-1
  let W := univ.filter (fun x => steps R T v x ∧ steps R T z x)
  let G := eraseLoops R
  have sub : ball G (2*k) v ∩ ball G (2*k) z ⊆ W ∪ (ball G T v ∪ ball G T z) := by
    intro x hx
    obtain ⟨hv, hz⟩ := mem_inter.mp hx
    have hv' := (mem_filter.mp hv).2
    have hz' := (mem_filter.mp hz).2
    by_cases h1 : dist G v x < T
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
    by_cases h2 : dist G z x < T
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩))
    have ev : dist G v x = T := by unfold T at *; omega
    have ez : dist G z x = T := by unfold T at *; omega
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_univ _, restore_loops (ev ▸ dist_steps hc v x),
      restore_loops (ez ▸ dist_steps hc z x)⟩
  have hb (u : V) : (ball G T u).card ≤ 2*((q+1)^k)^(T-1) := by
    have h' := ball_le_two hc (degree_le h) hd (T-1) u
    rwa [show T-1+1 = T by unfold T; omega] at h'
  refine le_trans (card_le_card sub) (le_trans (card_union_le _ _) (Nat.add_le_add_left ?_ _))
  exact le_trans (card_union_le _ _) (le_trans (Nat.add_le_add (hb v) (hb z))
    (by change 2 * ((q+1)^k)^(T-1) + 2 * ((q+1)^k)^(T-1) ≤ 4 * ((q+1)^k)^(T-1); omega))

end Transfer

/-- Section 5. All sufficient estimates for the game hold simultaneously
after removing the loops of the folded compatibility relation. -/
theorem transfer {V : Type} [Fintype V] {R : V → V → Prop} {k q : ℕ}
    (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q) (h : Geometry R k q) :
    Estimates (eraseLoops R) k q := by
  obtain ⟨hq40, hfrac⟩ := Numeric.scale hk hq
  have hqp : 0 < q := by omega
  have hdq := Numeric.degree_ge_q hk q
  have hd40 := hq40.trans hdq
  have hd2 : 2 ≤ (q+1)^k := by omega
  have hn := Numeric.order_lower hqp h.size
  have hu := Transfer.order_upper h
  have hp := lt_of_lt_of_le (pow_pos hqp _) h.size
  have ht : 2*k-1+1 = 2*k := by omega
  have hc : conn (eraseLoops R) := by
    intro x y
    obtain ⟨m, _, hm⟩ := Transfer.drop_loops (h.cover x y)
    exact ⟨m, hm⟩
  refine ⟨hc, ?_, hu, ?_, hd40, Numeric.log_bound hk hq hp hu, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨m, hm, hy⟩ := Transfer.drop_loops (h.cover x y)
    exact (dist_le hy).trans hm
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hn
    rw [mul_div_assoc]
    linarith only [hfrac]
  · rw [mul_div_assoc]
    linarith only [hfrac]
  · intro u v huv
    have hc' := Transfer.private_count hk h huv.1
    have hw := Numeric.overlap_nat (h.overlap v u huv.2.symm)
    have he := Transfer.private_cover hk h hc huv.1 hd2
    rw [← Nat.cast_pow]
    refine Numeric.private_enough (by omega) hqp hfrac ?_ hc' hw he
    rw [← Nat.cast_mul, ← pow_succ', ht, Nat.cast_pow]
    exact hn
  · intro v z hvz
    have hw := Numeric.overlap_nat (h.overlap v z hvz)
    exact Numeric.overlap_enough hk hqp hdq (by omega) hw (Transfer.ball_inter hk h hc hd2 v z)

end NCG
