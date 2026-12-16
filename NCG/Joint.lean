import NCG.Statement
import NCG.PositiveBudgets

/-!
# One witness for the revised manuscript

The functions network, sumDist, cost and social below are the expanded
definitions in Statement. The one profile S precedes every choice of price,
replacement and disconnection penalty. The displayed margin is additive, so
the inequality also has its usual meaning for a disconnected deviation.
-/

namespace NCG.Statement
open scoped Classical ENNReal symmDiff

/-- Theorems 1.1 and 1.4, the balanced purchases of Proposition 2.2, equation
(9), and Corollary 5.2. Natural number division rounds down. -/
theorem joint (k q : ℕ) (hk : 2 ≤ k) (hprime : IsPrimePow q) (hq : 2^15*k^5 ≤ q) :
    let d := (q+1)^k
    let P := d^(2*k-1)
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (S : V → Finset V),
      q^(2*k^2) ≤ Fintype.card V ∧ Fintype.card V ≤ d^(2*k) ∧
      (∀ u, u ∉ S u) ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (network S).degree u ≤ d) ∧ (∃ u, (network S).degree u = d) ∧
      (∀ u, (network S).degree u ≤ 2*(S u).card+1 ∧
        2*(S u).card ≤ (network S).degree u + 1) ∧
      (network S).ediam = ↑(2*k : ℕ) ∧
      (∀ u v, (network S).Adj u v →
        let H := (network S).deleteEdges {s(u,v)}
        sumDist (network S) u < sumDist H u ∧
        ∀ z, z ≠ u → z ≠ v →
          sumDist (network S) u < sumDist (H ⊔ SimpleGraph.edge u z) u) ∧
      (∀ α : ℝ, 8*(P:ℝ)/d ≤ α → α ≤ 5/6*(P:ℝ) →
        (∀ u (A : Finset V), u ∉ A →
          cost S α u + ENNReal.ofReal (α / 20 * ((A ∆ S u).card : ℝ)) ≤
            cost (Function.update S u A) α u) ∧
        (∀ u (A : Finset V), u ∉ A → A ≠ S u →
          cost S α u < cost (Function.update S u A) α u) ∧
        ∃ T : V → Finset V, (∀ u, u ∉ T u) ∧
          (∀ U : V → Finset V, (∀ u, u ∉ U u) → social T α ≤ social U α) ∧
          0 < social T α ∧ social T α < ∞ ∧
          ENNReal.ofReal ((k:ℝ)*(1-3/(d:ℝ))) ≤ social S α / social T α) ∧
      (let b := fun u => (S u).card
       (∀ u, 1 ≤ b u ∧ b u < Fintype.card V ∧ (b u = (d-1)/2 ∨ b u = (d+1)/2)) ∧
       (∀ u v, b u ≤ b v + 1) ∧
       ∀ M : ℝ, (Fintype.card V : ℝ)^2 ≤ M → Budget.Penalty.Result M b S k) := by
  intro d P
  obtain ⟨V,iV,iN,S,hl,hu,attained,hb,hbudget,hm⟩ :=
    Paper.positiveBudgetsWithMargin k q hk hprime hq
  obtain ⟨⟨hd,hdiam,hswap,hprices⟩,ho,bpos,bdiff,ball⟩ := hbudget
  have hv := hb.2.1
  have hdeg (u : V) : (network S).degree u = (nbr (graph S) u).card :=
    MathlibGame.degree_eq hv u
  refine ⟨V,iV,iN,S,hl,hu,hv,ho,fun u => (hdeg u).trans_le (hd u),attained,?_,?_,?_,?_,
    bpos,bdiff,ball⟩
  · intro u
    rw [hdeg]
    exact hb.2.2.2.1 u
  · have eq : (network S).Adj = graph S := MathlibGame.network_adj hv
    apply MathlibGame.ediam_eq
    · rw [eq]; exact hswap.1
    · rw [eq]; exact hdiam.1
    · rw [eq]; exact hdiam.2
  · have eq : (network S).Adj = graph S := MathlibGame.network_adj hv
    exact MathlibGame.strictSwap_to_mathlib (G := network S) (eq.symm ▸ hswap)
  · intro α lo hi
    have ha : 0 ≤ α := le_trans (by positivity) lo
    have low : 8*(d:ℝ)^(2*k-1)/d ≤ α := by simpa only [P,Nat.cast_pow] using lo
    have high : α ≤ 5/6*(d:ℝ)^(2*k-1) := by simpa only [P,Nat.cast_pow] using hi
    obtain ⟨he,T,hT,hc,hmin,hp,hr⟩ := hprices α low high
    have opt : optimal T α := ⟨hT,hc,hmin⟩
    refine ⟨hm α low high, ((MathlibGame.strictNE_iff ha).mp he).2,
      T,hT,((MathlibGame.optimal_iff ha).mp opt).2,?_,?_,?_⟩
    · change 0 < MathlibGame.totalCost T α
      rw [MathlibGame.totalCost_eq hT hc ha]
      exact ENNReal.ofReal_pos.mpr hp
    · change MathlibGame.totalCost T α < ∞
      rw [MathlibGame.totalCost_eq hT hc ha]
      exact ENNReal.ofReal_lt_top
    · exact (MathlibGame.ratio_eq ha he.nash opt hp).symm ▸ ENNReal.ofReal_le_ofReal hr

end NCG.Statement

