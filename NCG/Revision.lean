import NCG.ForcedStep
import NCG.WalkData
import NCG.FoldDegree
import NCG.Margin

/-!
# The revised proof, from incidence to equilibrium

The input to the transfer consists of the degree, covering, overlap,
and the exact count for a specified first step. We derive the vertex
lower bound from that count. The profile is chosen by orienting pieces
with the product potential, and its strictness follows from the margin.
-/

namespace NCG
open Finset Fold DegreeDiameter
open scoped Classical

/-- Combine the quantitative inequality with the welfare calculation.
In this proof the price-by-price strictness is a consequence of (9). -/
theorem profileResultWithMargin {V : Type} [Fintype V] {k q : ℕ}
    {G : V → V → Prop} {S : V → Finset V}
    (hk : 2 ≤ k) (h : Estimates G k q)
    (hd : ∀ u, (nbr G u).card ≤ (q+1)^k)
    (hb : BalancedTest G (2*k) ((q+1)^k) S) :
    ProfileResult S k ((q+1)^k) ∧ UniformMargin S (2*k) ((q+1)^k) := by
  obtain ⟨he,hv,ho,_,hpay⟩ := hb
  have hm := uniformMargin_of_buyers h.connected (by omega) h.diameter hd h.large
    h.private_lb he hv ho hpay
  have hc : conn (graph S) := he.symm ▸ h.connected
  have h40 := h.large
  exact ⟨profileResult_of_strict hk h hd he (fun _ lo hi =>
    hm.strictNE hv hc (by omega) lo hi), hm⟩

namespace Paper

variable {K : Type} [Field K] [Finite K] {k : ℕ} [Fintype (E K k)]

/-- The five estimates of Lemma 5.1 on the actual loop-erased graph. -/
theorem sharpFlags (hk : 2 ≤ k) :
    let q := Nat.card K
    let G := eraseLoops (@R K _ k)
    let d := (q+1)^k
    let P := (d:ℝ)^(2*k-1)
    let η := 2*(k:ℝ)^2/q
    q^(2*k^2) ≤ Fintype.card (E K k) ∧ Fintype.card (E K k) ≤ d^(2*k) ∧
    (1-η) * (d:ℝ)^(2*k) ≤ (Fintype.card (E K k):ℝ) ∧
    (∀ u v, G u v → (1-2*η)*P ≤ ((priv G (2*k) u v).card : ℝ)) ∧
    (∀ v z, v ≠ z → ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
      (η + 2/d)*P) := by
  letI : Nonempty (E K k) := ⟨coord K k⟩
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  exact Transfer.sharpBounds hk hq (exactWalkData hk (card_exclusive hk))


/-- In a folded flag graph erasing loops removes at most one neighbour. -/
theorem foldedDegreeBounds {K : Type} [Field K] [Finite K] {k : ℕ} [Fintype (E K k)]
    (u : E K k) :
    (nbr (eraseLoops R) u).card ≤ (Nat.card K+1)^k ∧
    (Nat.card K+1)^k ≤ (nbr (eraseLoops R) u).card + 1 := by
  rw [← regular_card u]
  have sub : nbr R u ⊆ insert u (nbr (eraseLoops R) u) := by
    intro x hx
    by_cases hne : u = x
    · exact mem_insert.mpr (.inl hne.symm)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,hne⟩))
  refine ⟨card_le_card ?_, (card_le_card sub).trans (card_insert_le _ _)⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩

/-- The two inputs to the priced and positive-budget results. Neither
input depends on a chosen price or penalty. -/
theorem flagInputs (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ Nat.card K) :
    Estimates (V := E K k) (eraseLoops R) k (Nat.card K) ∧
    ∃ S : E K k → Finset (E K k),
      BalancedTest (eraseLoops R) (2*k) ((Nat.card K+1)^k) S := by
  letI : Nonempty (E K k) := ⟨coord K k⟩
  let q := Nat.card K
  let d := (q+1)^k
  let G := eraseLoops (@R K _ k)
  have hw := exactWalkData (K := K) hk (card_exclusive hk)
  have h := Transfer.estimates_of_walk_data hk hq hw
  have hd : ∀ u, (nbr G u).card ≤ d := fun u => (foldedDegreeBounds u).1
  have hs : ∀ x y, G x y → G y x := fun x y hxy => ⟨hw.symm x y hxy.1, hxy.2.symm⟩
  have hk0 : 0 < k := by omega
  have hpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  refine ⟨h, ?_⟩
  exact Deterministic.exists_assigned G (2*k) (3*(k:ℝ)^2/q)
    ((d:ℝ)^(2*k-1)) h.connected (fun _ hx => hx.2 rfl) hs
    (by positivity) h.sparse (estimate_size hk h).1 (by omega) (by positivity)
    (ball_for_game hk h.connected hd h.large) h.overlap

/-- All conclusions on the same profile on the specified flag graph. -/
theorem flagsWithMargin (K : Type) [Field K] [Finite K] (k : ℕ)
    [Fintype (E K k)] (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ Nat.card K) :
    let d := (Nat.card K+1)^k
    (Nat.card K)^(2*k^2) ≤ Fintype.card (E K k) ∧ Fintype.card (E K k) ≤ d^(2*k) ∧
    ∃ S : E K k → Finset (E K k),
      (∀ u v, (MathlibGame.network S).Adj u v ↔ u ≠ v ∧ Compatible u (pol K k v)) ∧
      (MathlibGame.network S).degree (coord K k) = d ∧
      BalancedTest (eraseLoops R) (2*k) d S ∧ ProfileResult S k d ∧ UniformMargin S (2*k) d := by
  obtain ⟨h,S,hb⟩ := flagInputs hk hq
  have he := hb.1
  have hv := hb.2.1
  refine ⟨(sharpFlags (K := K) hk).1,h.upper,S,?_,?_,hb,
    profileResultWithMargin hk h (fun u => (foldedDegreeBounds u).1) hb⟩
  · intro u v
    rw [MathlibGame.network_adj hv, he]
    exact and_comm
  · rw [MathlibGame.degree_eq hv, he]
    exact exact_degree K k hk

end Paper
end NCG
