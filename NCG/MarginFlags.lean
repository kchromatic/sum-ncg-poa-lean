import NCG.Margin
import NCG.BudgetPenalty

/-!
# One profile for priced and budget equilibria

A balanced assignment passing the repair test supplies all the conclusions
at once. The geometric estimates and the payer assignment are separate
inputs, so either can be replaced without having to reconstruct the proof
for budgets. The specializations to flags and to prime powers make those
inputs explicit and then discharge them.
-/

namespace NCG.Paper
open Finset Fold DegreeDiameter
open scoped Classical

/-- A fixed balanced profile works for every price and every admissible
penalty, and satisfies the margin per changed purchase. -/
theorem budgetWitnessWithMargin_of_estimates {V : Type} [Fintype V] [Nonempty V]
    {G : V → V → Prop} {S : V → Finset V} {k q : ℕ}
    (hk : 2 ≤ k) (h : Estimates G k q)
    (hd : ∀ u, (nbr G u).card ≤ (q+1)^k)
    (hdl : ∀ u, (q+1)^k ≤ (nbr G u).card + 1)
    (hb : BalancedTest G (2*k) ((q+1)^k) S) :
    BudgetWitness S k ((q+1)^k) ∧ UniformMargin S (2*k) ((q+1)^k) := by
  let d := (q+1)^k
  obtain ⟨hS,hm⟩ := profileResultWithMargin hk h hd hb
  obtain ⟨he,hv,ho,hbal,_⟩ := hb
  have h40 : 40 ≤ d := h.large
  have hbounds (u) : 1 ≤ (S u).card ∧ (S u).card < Fintype.card V ∧
      ((S u).card = (d-1)/2 ∨ (S u).card = (d+1)/2) := by
    have hu := hbal u
    have hr : d ≤ (nbr G u).card + 1 := hdl u
    have hdu : (nbr G u).card ≤ d := hd u
    have hlt : (S u).card < Fintype.card V := by
      have hh := card_le_univ (insert u (S u))
      rw [card_insert_of_notMem (hv u)] at hh
      exact hh
    omega
  refine ⟨⟨hS,ho,hbounds,?_,?_⟩,hm⟩
  · intro u v
    have h1 := (hbounds u).2.2
    have h2 := (hbounds v).2.2
    change (S u).card ≤ (S v).card + 1
    omega
  · have hc : conn (graph S) := he.symm ▸ h.connected
    have hpriced := hm.strictNE hv hc (by omega) le_rfl (margins hk h.large).2
    have hbudget := Budget.result hk S hpriced ho hS.2.1 (fun u => (hbounds u).1)
    exact Budget.Penalty.uniform (estimate_size hk h).1 hc hbudget

/-- The field-level assembly only uses the two inputs stated here.
In particular it does not depend on a particular proof of the first-step
count or on a particular method of assigning payers. -/
theorem positiveBudgetFlagsWithMargin_of_estimates
    (K : Type) [Field K] [Finite K] (k : ℕ) [Fintype (E K k)]
    (hk : 2 ≤ k) (hlo : (Nat.card K)^(2*k^2) ≤ Fintype.card (E K k))
    (h : Estimates (V := E K k) (eraseLoops R) k (Nat.card K))
    (hchoice : ∃ S : E K k → Finset (E K k),
      BalancedTest (eraseLoops R) (2*k) ((Nat.card K+1)^k) S) :
    letI : Nonempty (E K k) := ⟨coord K k⟩
    let d := (Nat.card K+1)^k
    (Nat.card K)^(2*k^2) ≤ Fintype.card (E K k) ∧ Fintype.card (E K k) ≤ d^(2*k) ∧
    ∃ S : E K k → Finset (E K k),
      (∀ u v, (MathlibGame.network S).Adj u v ↔ u ≠ v ∧ Compatible u (pol K k v)) ∧
      (MathlibGame.network S).degree (coord K k) = d ∧
      BalancedTest (eraseLoops R) (2*k) d S ∧ BudgetWitness S k d ∧ UniformMargin S (2*k) d := by
  letI : Nonempty (E K k) := ⟨coord K k⟩
  intro d
  obtain ⟨S,hb⟩ := hchoice
  have hS := budgetWitnessWithMargin_of_estimates hk h
    (fun u => (foldedDegreeBounds u).1) (fun u => (foldedDegreeBounds u).2) hb
  have he := hb.1
  have hv := hb.2.1
  refine ⟨hlo,h.upper,S,?_,?_,hb,hS⟩
  · intro u v
    rw [MathlibGame.network_adj hv, he]
    exact and_comm
  · rw [MathlibGame.degree_eq hv, he]
    exact exact_degree K k hk

/-- The concrete folded graph, over any presentation of the finite field. -/
theorem positiveBudgetFlagsWithMargin (K : Type) [Field K] [Finite K] (k : ℕ)
    [Fintype (E K k)] (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ Nat.card K) :
    letI : Nonempty (E K k) := ⟨coord K k⟩
    let d := (Nat.card K+1)^k
    (Nat.card K)^(2*k^2) ≤ Fintype.card (E K k) ∧ Fintype.card (E K k) ≤ d^(2*k) ∧
    ∃ S : E K k → Finset (E K k),
      (∀ u v, (MathlibGame.network S).Adj u v ↔ u ≠ v ∧ Compatible u (pol K k v)) ∧
      (MathlibGame.network S).degree (coord K k) = d ∧
      BalancedTest (eraseLoops R) (2*k) d S ∧ BudgetWitness S k d ∧ UniformMargin S (2*k) d := by
  obtain ⟨h,hchoice⟩ := flagInputs hk hq
  exact positiveBudgetFlagsWithMargin_of_estimates K k hk (sharpFlags (K := K) hk).1 h hchoice

/-- Prime-power formulation with all geometric and game hypotheses discharged.
The same assignment has the asserted welfare ratio, positive budgets, degree
balance, and quantitative strictness at every price in the closed interval. -/
theorem positiveBudgetsWithMargin (k q : ℕ) (hk : 2 ≤ k) (hprime : IsPrimePow q)
    (hq : 2^15*k^5 ≤ q) :
    let d := (q+1)^k
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (S : V → Finset V),
      q^(2*k^2) ≤ Fintype.card V ∧ Fintype.card V ≤ d^(2*k) ∧
      (∃ u, (MathlibGame.network S).degree u = d) ∧
      BalancedTest (graph S) (2*k) d S ∧ BudgetWitness S k d ∧ UniformMargin S (2*k) d := by
  let K := PrimePowerField ⟨q,hprime⟩
  letI : Fintype (E K k) := Fintype.ofFinite _
  letI : Nonempty (E K k) := ⟨coord K k⟩
  have hK : Nat.card K = q := natCard_primePowerField ⟨q,hprime⟩
  have h := positiveBudgetFlagsWithMargin K k hk (hK.symm ▸ hq)
  rw [hK] at h
  obtain ⟨hl,hu,S,_,hd,hb,hS⟩ := h
  refine ⟨E K k,inferInstance,inferInstance,S,hl,hu,⟨coord K k,hd⟩,?_,hS⟩
  rw [hb.1]
  exact hb

end NCG.Paper
