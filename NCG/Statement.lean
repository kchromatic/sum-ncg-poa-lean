import NCG.Paper

/-!
# An expanded, reviewer-facing statement

Read this file independently of the internal graph and cost lemmas.
All mathematical definitions here use only standard Lean/Mathlib concepts.
The proof that the constructed graph has the stated properties is just
definitional equality with the result in Paper.lean. Thus one can check the
statement without opening the combinatorial proof or any abstraction layer.
-/
namespace NCG.Statement
open scoped Classical ENNReal
open Filter
noncomputable section

variable {V : Type}

/-- Either endpoint suffices. The resulting edges are undirected. -/
def network (S : V → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (v ∈ S u ∨ u ∈ S v)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype V]

/-- Extended hop distance is infinite for vertices in distinct components. -/
def sumDist (G : SimpleGraph V) (u : V) : ℝ≥0∞ :=
  ∑ v, (G.edist u v : ℝ≥0∞)

def cost (S : V → Finset V) (α : ℝ) (u : V) : ℝ≥0∞ :=
  ENNReal.ofReal α * (S u).card + sumDist (network S) u

def social (S : V → Finset V) (α : ℝ) : ℝ≥0∞ := ∑ u, cost S α u

/-- All valid profiles on all labellings of n players. Weak Nash is used in
the numerator. The denominator is an actual minimum. -/
def priceOfAnarchy (n : ℕ) (α : ℝ) : ℝ≥0∞ :=
  sSup {x | ∃ (W : Type) (_ : Fintype W) (S T : W → Finset W),
    Fintype.card W = n ∧
    ((∀ u, u ∉ S u) ∧ ∀ u (A : Finset W), u ∉ A →
      cost S α u ≤ cost (Function.update S u A) α u) ∧
    ((∀ u, u ∉ T u) ∧ ∀ U : W → Finset W, (∀ u, u ∉ U u) →
      social T α ≤ social U α) ∧ x = social S α / social T α}

theorem finite (k q : ℕ) (hk : 2 ≤ k) (hprime : IsPrimePow q) (hq : 2^15*k^5 ≤ q) :
    let d := (q+1)^k
    let P := d^(2*k-1)
    ∃ n : ℕ, q^(2*k^2) ≤ n ∧ n ≤ d^(2*k) ∧
      ∃ (W : Type) (_ : Fintype W) (S : W → Finset W),
        Fintype.card W = n ∧ (∀ u, u ∉ S u) ∧
        (∀ u, (network S).degree u ≤ d) ∧ (network S).ediam = ↑(2*k : ℕ) ∧
        (∀ u v, (network S).Adj u v →
          let H := (network S).deleteEdges {s(u,v)}
          sumDist (network S) u < sumDist H u ∧
          ∀ z, z ≠ u → z ≠ v →
            sumDist (network S) u < sumDist (H ⊔ SimpleGraph.edge u z) u) ∧
        ∀ α : ℝ, 8*(P:ℝ)/d ≤ α → α ≤ 5/6*(P:ℝ) →
          ((∀ u, u ∉ S u) ∧ ∀ u (A : Finset W), u ∉ A → A ≠ S u →
            cost S α u < cost (Function.update S u A) α u) ∧
          ∃ T : W → Finset W, (∀ u, u ∉ T u) ∧
            (∀ U : W → Finset W, (∀ u, u ∉ U u) → social T α ≤ social U α) ∧
            0 < social T α ∧ social T α < ∞ ∧
            ENNReal.ofReal ((k:ℝ)*(1-3/(d:ℝ))) ≤ social S α / social T α :=
  Paper.finite k q hk hprime hq

theorem unbounded (C : ℝ) :
    ∃ᶠ n in atTop, ∃ α : ℝ, 0 < α ∧ ENNReal.ofReal C < priceOfAnarchy n α :=
  Paper.unbounded C

theorem fixedPrice {ε : ℝ} (hε : 0 < ε) (hhalf : ε < 1/2) :
    ENNReal.ofReal ((⌈1/ε⌉₊:ℝ)-1) ≤
      limsup (fun n : ℕ => priceOfAnarchy n ((n:ℝ)^(1-ε))) atTop :=
  Paper.fixedPrice hε hhalf

/-- No empty price interval, and every price used in the theorem is at least two. -/
theorem nonvacuous {k q : ℕ} (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q) :
    let d := (q+1)^k
    let P := d^(2*k-1)
    2 ≤ 8*(P:ℝ)/d ∧ 8*(P:ℝ)/d ≤ 5/6*(P:ℝ) := by
  intro d P
  have hk5 : k ≤ k^5 := le_self_pow₀ (by omega) (by decide)
  have hd : q+1 ≤ d := le_self_pow₀ (by omega) (by omega)
  simpa only [P,Nat.cast_pow] using margins hk (show 40 ≤ d by omega)

/-- The supremum over arbitrary labellings is finite and attained on
Fin n. This includes all prices used in the construction. -/
theorem maximum {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (ha : 2 ≤ α) :
    priceOfAnarchy n α < ∞ ∧
    ∃ S T : Fin n → Finset (Fin n),
      ((∀ u, u ∉ S u) ∧ ∀ u (A : Finset (Fin n)), u ∉ A →
        cost S α u ≤ cost (Function.update S u A) α u) ∧
      ((∀ u, u ∉ T u) ∧ ∀ U : Fin n → Finset (Fin n), (∀ u, u ∉ U u) →
        social T α ≤ social U α) ∧
      priceOfAnarchy n α = social S α / social T α := by
  have ha0 : 0 ≤ α := by linarith
  have he : priceOfAnarchy n α = NCG.PoA n α := MathlibGame.poa_eq hn ha0
  obtain ⟨S, T, hs, ht, h⟩ := PoA_attained (Fintype.card_fin n)
    (centerStar_strict (⟨0,by omega⟩ : Fin n) (show 1 < α by linarith)).nash
  have hp := connected_social_pos (by simpa using hn : 2 ≤ Fintype.card (Fin n)) ha0 ht.2.1
  refine ⟨lt_top_iff_ne_top.mpr (he ▸ PoA_ne_top n α), S, T,
    ⟨hs.1, ?_⟩, (MathlibGame.optimal_iff ha0).mp ht, ?_⟩
  · intro u A hnA
    have heq : @Function.update (Fin n) (fun _ => Finset (Fin n)) (Classical.typeDecidableEq _) S u A =
        Function.update S u A := by
      congr 1
      exact Subsingleton.elim _ _
    rw [← heq]
    exact ((MathlibGame.nash_iff ha0).mp hs).2 u A hnA
  exact he.trans (h.trans (MathlibGame.ratio_eq ha0 hs ht hp).symm)

end
end NCG.Statement
