import NCG.Potential
import NCG.BudgetCycles
import NCG.Payers
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Deterministic choice of balanced payers

Instantiate the exact integer algorithm from `NCG.Potential` with the
private-set intersections. The decomposition interface allows the cycles
to be cut open into paths after deleting auxiliary edges. The existing
`decompose` proof builds such pieces directly in the original graph.

`profile_spec` verifies the result for every input decomposition.
`bounded_decomposition` supplies a decomposition with at most n² rows.
`balancedPayerProfile` packages the resulting existence statement for use
by the game-theoretic theorems.

Only the orientation algorithm on a supplied integer table is executable
here. The graph-to-table definitions use the project's classical graph
and distance interface. The bounds on rows and integer sizes do not
formalize a running time for finding or evaluating the decomposition.
-/

namespace NCG.Deterministic
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

/-- Exactly the ordered pairs in the product-potential argument. -/
abbrev Pair (G : V → V → Prop) := {p : V × V // ¬ G p.1 p.2 ∧ p.1 ≠ p.2}

theorem pair_count (G : V → V → Prop) (hn : 2 ≤ Fintype.card V) :
    Fintype.card (Pair G) < Fintype.card V * Fintype.card V := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  rw [← Fintype.card_prod]
  exact Fintype.card_subtype_lt (x := (v,v)) (by simp)

/-- The integer μ. Diagonal terms are set to zero. -/
def maxOverlap (G : V → V → Prop) (L : ℕ) : ℕ :=
  (univ : Finset (V × V)).sup
    (fun p => if p.1 = p.2 then 0 else (ball G L p.1 ∩ ball G L p.2).card)

theorem overlap_le (G : V → V → Prop) (L : ℕ) {v z : V} (hne : v ≠ z) :
    (ball G L v ∩ ball G L z).card ≤ maxOverlap G L := by
  unfold maxOverlap
  simpa only [if_neg hne] using le_sup
    (f := fun p : V × V => if p.1 = p.2 then 0 else (ball G L p.1 ∩ ball G L p.2).card)
    (mem_univ (v,z))

theorem maxOverlap_card_le (G : V → V → Prop) (L : ℕ) :
    maxOverlap G L ≤ Fintype.card V := by
  unfold maxOverlap
  apply Finset.sup_le
  intro p _
  split
  · exact Nat.zero_le _
  · exact card_le_univ _

theorem maxOverlap_le (G : V → V → Prop) (L : ℕ) (ρ P : ℝ)
    (hp : 0 < ρ) (hn : 2 ≤ Fintype.card V) (hP : 0 < P)
    (hO : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    (maxOverlap G L : ℝ) ≤ ρ*P := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  unfold maxOverlap
  obtain ⟨p, _, eq⟩ := exists_mem_eq_sup univ ⟨(v,v), mem_univ _⟩
    (fun p : V × V => if p.1 = p.2 then 0 else (ball G L p.1 ∩ ball G L p.2).card)
  rw [eq]
  split
  · simpa using mul_nonneg hp.le hP.le
  · exact hO _ _ ‹_›

def weight (G : V → V → Prop) (L : ℕ) (c : Pair G) (v : V) : ℕ :=
  (priv G L c.val.1 v ∩ ball G L c.val.2).card

theorem weight_le (G : V → V → Prop) (L : ℕ) (hc : conn G) (hL : 0 < L)
    (c : Pair G) (v : V) : weight G L c v ≤ maxOverlap G L := by
  by_cases hv : G c.val.1 v
  · have hne : v ≠ c.val.2 := by intro e; exact c.property.1 (e ▸ hv)
    have hs : priv G L c.val.1 v ⊆ ball G L v := fun _ hx => (priv_first hc hL hx).2
    exact (card_le_card (inter_subset_inter hs (Subset.refl (ball G L c.val.2)))).trans
      (overlap_le G L hne)
  · have he : priv G L c.val.1 v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hv (priv_first hc hL hx).1
    simp [weight, he]

variable {m : ℕ}

/-- A row of this table records the two possible loads for each constraint. -/
def table (G : V → V → Prop) (L : ℕ) (E : Fin m → V → Bool → Finset V)
    (i : Fin m) (c : Pair G) (b : Bool) : ℕ :=
  ∑ v ∈ E i c.val.1 b, weight G L c v

theorem table_le (G : V → V → Prop) (L : ℕ) (E : Fin m → V → Bool → Finset V)
    (hc : conn G) (hL : 0 < L) (hcard : ∀ i u b, (E i u b).card ≤ 1)
    (i : Fin m) (c : Pair G) (b : Bool) : table G L E i c b ≤ maxOverlap G L := by
  calc
    _ ≤ ∑ _v ∈ E i c.val.1 b, maxOverlap G L :=
      sum_le_sum fun v _ => weight_le G L hc hL c v
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact mul_le_of_le_one_left (Nat.zero_le _) (hcard i c.val.1 b)

/-- A bound on the integer numerators solely in terms of n and the number
of rows. This works also for an initial segment of the decomposition. -/
theorem table_numerator_bound (G : V → V → Prop) (L : ℕ) (E : Fin m → V → Bool → Finset V)
    (hc : conn G) (hL : 0 < L) (hcard : ∀ i u b, (E i u b).card ≤ 1)
    (c : Pair G) (f : Fin m → Bool) :
    ∏ i, factor (maxOverlap G L) (table G L E i c) (f i) ≤ (11 * Fintype.card V)^m := by
  exact (numerator_bound (maxOverlap G L) (fun i => table G L E i c)
    (fun i => table_le G L E hc hL hcard i c) f).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 11 (maxOverlap_card_le G L)) m)

/-- The payer profile obtained from the given decomposition by processing
its table in order, using the exact orientation algorithm. -/
def profile (G : V → V → Prop) (L : ℕ) (E : Fin m → V → Bool → Finset V) (u : V) :
    Finset V :=
  univ.biUnion (fun i => E i u (orient (maxOverlap G L) (table G L E) i))

/-- Correctness for any supplied decomposition satisfying the interface
in `NCG.Decomposition`. No postselection of a good bit string is needed. -/
theorem profile_spec (G : V → V → Prop) (L : ℕ) (ρ P : ℝ)
    (E : Fin m → V → Bool → Finset V)
    (hE : Decomposes G E)
    (hc : conn G)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (hL : 0 < L) (hP : 0 < P)
    (hB : ∀ z, ((ball G L z).card : ℝ) ≤ (1+2/40)*P)
    (hO : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    let S := profile G L E
    graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
      ∀ u z, ¬G u z → (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5*P/8 := by
  obtain ⟨hcard, hsum, hdecomp⟩ := hE
  have hw (c : Pair G) :
      ∑ i, ((table G L E i c true : ℝ) + table G L E i c false) ≤ (1+2/40)*P := by
    simp only [table, Nat.cast_sum]
    refine (hsum c.val.1 (fun v => (weight G L c v : ℝ))).trans_le ?_
    exact (priv_inter_le hc hL c.val.1 c.val.2 (nbr G c.val.1)).trans (hB c.val.2)
  have good := orient_load (maxOverlap G L) (Fintype.card V) (table G L E) ρ P
    (maxOverlap_le G L ρ P hp hn hP hO) (table_le G L E hc hL hcard) hw
    (pair_count G hn) hn hr hP
  obtain ⟨he,hv,hu,hb,hs⟩ := hdecomp (orient (maxOverlap G L) (table G L E))
  refine ⟨he,hv,hu,hb,?_⟩
  intro u z hz
  by_cases h : u = z
  · subst z
    have hh (v : V) : priv G L u v ∩ ball G L u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      have h₃ := (mem_filter.mp h₁).2.1
      have h₄ := (mem_filter.mp h₂).2
      omega
    simp only [hh, card_empty, Nat.cast_zero, sum_const_zero]
    positivity
  · let c : Pair G := ⟨(u,z), hz, h⟩
    refine (hs u (fun v => (weight G L c v : ℝ))).trans_le ?_
    simpa only [table, Nat.cast_sum] using good c

/-- There are at most n² rows of the orientation table. -/
theorem bounded_decomposition (G : V → V → Prop)
    (hirr : ∀ x, ¬ G x x) (hsym : ∀ x y, G x y → G y x) :
    ∃ m : ℕ, ∃ E : Fin m → V → Bool → Finset V,
      m ≤ Fintype.card V * Fintype.card V ∧ Decomposes G E := by
  obtain ⟨m, E, hm, hE⟩ := decompose_bounded G hirr hsym
  refine ⟨m, E, hm.trans ?_, hE⟩
  calc
    _ ≤ ∑ _u : V, Fintype.card V := sum_le_sum fun u _ => card_le_univ (nbr G u)
    _ = _ := by simp

/-- Choice of payers (Lemma 2.3). The same profile simultaneously
balances purchases and enforces the repair bound at every nonedge. -/
theorem balancedPayerProfile (G : V → V → Prop) (L : ℕ) (ρ P : ℝ)
    (hc : conn G) (hirr : ∀ x, ¬ G x x) (hsym : ∀ x y, G x y → G y x)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (hL : 0 < L) (hP : 0 < P)
    (hB : ∀ z, ((ball G L z).card : ℝ) ≤ (1+2/40)*P)
    (hO : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    ∃ S : V → Finset V, graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
      ∀ u z, ¬G u z → (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5*P/8 := by
  obtain ⟨_, E, _, hE⟩ := bounded_decomposition G hirr hsym
  exact ⟨profile G L E, profile_spec G L ρ P E hE hc hp hr hn hL hP hB hO⟩

end
end NCG.Deterministic
