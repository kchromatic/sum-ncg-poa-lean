import NCG.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# SUM with prescribed positive link budgets

In the version of Ehsani et al. every player must buy exactly their own
budget of distinct links, and pays only a distance sum. The distance between
different components is n². The social objective is the diameter, with the
same disconnected-distance convention. Reciprocal purchases are allowed.
-/

namespace NCG.Budget
noncomputable section
open Finset
open scoped Classical ENNReal

variable {V : Type} [Fintype V]

/-- Buyers other than u put no constraint on the choices of u. -/
def feasible (b : V → ℕ) (S : V → Finset V) : Prop :=
  valid S ∧ ∀ u, (S u).card = b u

def hops (S : V → Finset V) (u v : V) : ℕ :=
  if ∃ m, steps (graph S) m u v then dist (graph S) u v else (Fintype.card V)^2

def expense (S : V → Finset V) (u : V) : ℝ := ∑ v, (hops S u v : ℝ)

def diameter (S : V → Finset V) : ℕ := univ.sup (fun u ↦ univ.sup (hops S u))

def strict (b : V → ℕ) (S : V → Finset V) : Prop :=
  feasible b S ∧ ∀ u (T : Finset V), u ∉ T → T.card = b u → T ≠ S u →
    expense S u < expense (Function.update S u T) u

def nash (b : V → ℕ) (S : V → Finset V) : Prop :=
  feasible b S ∧ ∀ u (T : Finset V), u ∉ T → T.card = b u →
    expense S u ≤ expense (Function.update S u T) u

def optimal (b : V → ℕ) (T : V → Finset V) : Prop :=
  feasible b T ∧ ∀ U, feasible b U → diameter T ≤ diameter U

def PoA (b : V → ℕ) : ℝ≥0∞ :=
  sSup {x | ∃ S T, nash b S ∧ optimal b T ∧ x = ENNReal.ofReal ((diameter S : ℝ) / diameter T)}

/-- The equilibrium, social optimum and PoA statements for the same budgets. -/
def Conclusion (b : V → ℕ) (S : V → Finset V) (k : ℕ) : Prop :=
  (∀ u, 1 ≤ b u) ∧ strict b S ∧ diameter S = 2*k ∧
  (∃ T, optimal b T ∧ diameter T = 2) ∧ (k : ℝ≥0∞) ≤ PoA b

theorem strict.nash {b : V → ℕ} {S : V → Finset V} (h : strict b S) : nash b S := by
  refine ⟨h.1, ?_⟩
  intro u T hu he
  by_cases hc : T = S u
  · simp [hc]
  · exact (h.2 u T hu he hc).le

theorem hops_of_conn {S : V → Finset V} (h : conn (graph S)) (u v : V) :
    hops S u v = dist (graph S) u v := if_pos (h u v)

theorem expense_of_conn {S : V → Finset V} (h : conn (graph S)) (u : V) :
    expense S u = sigma (graph S) u := by simp [expense, hops_of_conn h, sigma]

/- If one player can reach everybody in an undirected network it is connected. -/
omit [Fintype V] in
private theorem conn_from (S : V → Finset V) (u : V)
    (h : ∀ v, ∃ m, steps (graph S) m u v) : conn (graph S) := by
  intro x y
  obtain ⟨n,hx⟩ := h x
  obtain ⟨m,hy⟩ := h y
  clear h
  induction n generalizing u m with
  | zero =>
    rw [steps] at hx
    subst x
    exact ⟨m,hy⟩
  | succ n ih =>
    obtain ⟨z,ha,hz⟩ := hx
    exact ih z hz (m+1) ⟨u, Or.symm ha, hy⟩

/- All integral distances along a shortest walk are attained. -/
omit [Fintype V] in
private theorem intermediate {G : V → V → Prop} (h : conn G) (x y : V)
    (i : ℕ) (hi : i ≤ dist G x y) : ∃ z, dist G z y = i := by
  induction hn : dist G x y generalizing x with
  | zero => exact ⟨x, by omega⟩
  | succ n ih =>
    by_cases he : i = n+1
    · exact ⟨x, hn.trans he.symm⟩
    have hw := dist_steps h x y
    rw [hn, steps] at hw
    obtain ⟨z,ha,hz⟩ := hw
    have hu := dist_le hz
    have hl := dist_le (show steps G (dist G z y + 1) x y from ⟨z, ha, dist_steps h z y⟩)
    exact ih z (by omega) (by omega)

theorem dist_lt_card {G : V → V → Prop} (h : conn G) (x y : V) :
    dist G x y < Fintype.card V := by
  have hex (i : Fin (dist G x y + 1)) : ∃ z, dist G z y = i.val :=
    intermediate h x y _ (Nat.le_of_lt_succ i.isLt)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j heq
    exact Fin.ext ((hf i).symm.trans ((congrArg (fun z ↦ dist G z y) heq).trans (hf j)))
  simpa using Fintype.card_le_of_injective f hinj

theorem expense_lt_of_conn {S : V → Finset V} (h : conn (graph S)) (u : V) :
    expense S u < (Fintype.card V : ℝ)^2 := by
  have hne : (univ : Finset V).Nonempty := ⟨u, mem_univ _⟩
  rw [expense_of_conn h, sigma]
  calc
    _ < ∑ _v : V, (Fintype.card V : ℝ) := by
      exact sum_lt_sum_of_nonempty hne (fun v _ ↦ Nat.cast_lt.mpr (dist_lt_card h u v))
    _ = _ := by simp [sq]

theorem expense_ge_of_disconnected {S : V → Finset V} (h : ¬conn (graph S)) (u : V) :
    (Fintype.card V : ℝ)^2 ≤ expense S u := by
  have he : ¬∀ v, ∃ m, steps (graph S) m u v := fun hc ↦ h (conn_from S u hc)
  obtain ⟨v,hv⟩ := not_forall.mp he
  have hd : hops S u v = (Fintype.card V)^2 := if_neg hv
  calc
    _ = (hops S u v : ℝ) := by rw [hd]; norm_cast
    _ ≤ _ := single_le_sum (f := fun w ↦ (hops S u w : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ _)

/-- The transfer uses fixed budget sizes and handles disconnecting deviations
separately because the disconnected penalty is finite in this variant. -/
theorem strict_of_priced {S : V → Finset V} {α : ℝ} (h : strictNE S α) :
    strict (fun u ↦ (S u).card) S := by
  refine ⟨⟨h.1, fun _ ↦ rfl⟩, ?_⟩
  intro u T hu he hd
  by_cases hc : conn (graph (Function.update S u T))
  · have hi := h.2.2 u T hu hd hc
    rw [expense_of_conn h.2.1, expense_of_conn hc]
    simp only [cost, Function.update_self, he, add_lt_add_iff_left] at hi
    exact hi
  · exact (expense_lt_of_conn h.2.1 u).trans_le (expense_ge_of_disconnected hc u)

theorem hops_le_diameter (S : V → Finset V) (x y : V) :
    hops S x y ≤ diameter S :=
  le_trans (le_sup (f := hops S x) (mem_univ y)) (le_sup (f := fun z ↦ univ.sup (hops S z)) (mem_univ x))

theorem diameter_le {S : V → Finset V} {d : ℕ} (h : ∀ x y, hops S x y ≤ d) :
    diameter S ≤ d := Finset.sup_le (fun x _ ↦ Finset.sup_le (fun y _ ↦ h x y))

theorem diameter_eq_of_conn {S : V → Finset V} {d : ℕ} (h : conn (graph S))
    (hd : (∀ x y, dist (graph S) x y ≤ d) ∧ ∃ x y, dist (graph S) x y = d) :
    diameter S = d := by
  apply le_antisymm
  · exact diameter_le (fun x y ↦ by rw [hops_of_conn h]; exact hd.1 x y)
  · obtain ⟨x, y, he⟩ := hd.2
    rw [← he, ← hops_of_conn h]
    exact hops_le_diameter _ _ _

omit [Fintype V] in
private theorem choose_link (S : V → Finset V) (hv : valid S)
    (hpos : ∀ u, 1 ≤ (S u).card) (c u : V) :
    ∃ T : Finset V, u ∉ T ∧ T.card = (S u).card ∧ (u ≠ c → c ∈ T) := by
  by_cases hu : u = c
  · exact ⟨S u, hv u, rfl, fun hn ↦ (hn hu).elim⟩
  by_cases hc : c ∈ S u
  · exact ⟨S u, hv u, rfl, fun _ ↦ hc⟩
  obtain ⟨x,hx⟩ := card_pos.mp (hpos u)
  have he : c ∉ (S u).erase x := fun hm ↦ hc (mem_of_mem_erase hm)
  refine ⟨insert c ((S u).erase x), ?_, ?_, fun _ ↦ mem_insert_self _ _⟩
  · intro hm
    exact (mem_insert.mp hm).elim hu (fun hin ↦ hv u (mem_of_mem_erase hin))
  · rw [card_insert_of_notMem he, card_erase_of_mem hx, Nat.sub_add_cancel (hpos u)]

/-- Direct every leaf to a common centre, keeping exactly as many outgoing
arcs at each vertex as in the original profile. -/
theorem star_feasible (S : V → Finset V) (hv : valid S) (hpos : ∀ u, 1 ≤ (S u).card)
    (c : V) : ∃ T, feasible (fun u ↦ (S u).card) T ∧ diameter T ≤ 2 := by
  choose T hT using choose_link S hv hpos c
  refine ⟨T, ⟨fun u ↦ (hT u).1, fun u ↦ (hT u).2.1⟩, ?_⟩
  have short (x y : V) : ∃ n, n ≤ 2 ∧ steps (graph T) n x y := by
    by_cases hx : x = c
    · subst x
      by_cases hy : y = c
      · exact ⟨0, by decide, hy.symm⟩
      · exact ⟨1, by decide, y, Or.inr ((hT y).2.2 hy), rfl⟩
    by_cases hy : y = c
    · subst y
      exact ⟨1, by decide, c, Or.inl ((hT x).2.2 hx), rfl⟩
    exact ⟨2, le_rfl, c, Or.inl ((hT x).2.2 hx), y, Or.inr ((hT y).2.2 hy), rfl⟩
  apply diameter_le
  intro x y
  obtain ⟨n,hn,hs⟩ := short x y
  rw [hops, if_pos (show ∃ m, steps (graph T) m x y from ⟨n,hs⟩)]
  exact (dist_le hs).trans hn

/-- Count both directed purchases of a possible edge, with multiplicity. -/
private def paid (S : V → Finset V) (x y : V) : ℕ :=
  (if y ∈ S x then 1 else 0) + (if x ∈ S y then 1 else 0)

private theorem paid_sum (S : V → Finset V) :
    (∑ x, ∑ y, paid S x y) = (∑ x, (S x).card) + ∑ x, (S x).card := by
  have rev : (∑ x, ∑ y, if x ∈ S y then 1 else 0 : ℕ) = ∑ y, (S y).card := by
    rw [sum_comm]
    simp
  simp only [paid, sum_add_distrib, rev]
  simp

/-- If S has no doubly purchased edge and misses a pair, no feasible T
with the same budgets can contain every possible edge. -/
private theorem not_complete {S : V → Finset V} (hv : valid S)
    (hone : ∀ u v, v ∈ S u → u ∉ S v)
    {x y : V} (hne : x ≠ y) (hn : ¬ graph S x y)
    (T : V → Finset V) (ht : feasible (fun u ↦ (S u).card) T) :
    ¬∀ a b, a ≠ b → graph T a b := by
  intro hc
  have positive (a b : V) (hab : a ≠ b) : 1 ≤ paid T a b := by
    have := hc a b hab
    unfold graph at this
    unfold paid
    split_ifs <;> grind
  have le (a b : V) : paid S a b ≤ paid T a b := by
    by_cases hab : a = b
    · subst b
      simp [paid, hv a]
    apply le_trans _ (positive a b hab)
    unfold paid
    split_ifs <;> grind
  have lt : paid S x y < paid T x y := by
    have hm := not_or.mp hn
    rw [show paid S x y = 0 by simp [paid, hm.1, hm.2]]
    exact positive x y hne
  have hs : (∑ a, ∑ b, paid S a b) < ∑ a, ∑ b, paid T a b :=
    sum_lt_sum (fun a _ ↦ sum_le_sum (fun b _ ↦ le a b))
      ⟨x, mem_univ _, sum_lt_sum (fun b _ ↦ le x b) ⟨y, mem_univ _, lt⟩⟩
  rw [paid_sum, paid_sum] at hs
  simp only [ht.2, lt_self_iff_false] at hs

private theorem complete_of_small {T : V → Finset V} (hn : 2 ≤ Fintype.card V)
    (h : diameter T < 2) (x y : V) (hne : x ≠ y) : graph T x y := by
  have hxy := (hops_le_diameter T x y).trans_lt h
  unfold hops at hxy
  split at hxy
  next hr =>
    have hw : steps (graph T) (dist (graph T) x y) x y := by
      rw [dist, dif_pos hr]
      exact Nat.find_spec hr
    by_cases hz : dist (graph T) x y = 0
    · rw [hz, steps] at hw
      exact (hne hw).elim
    rw [show dist (graph T) x y = 1 by omega, steps] at hw
    obtain ⟨z,hz,hzy⟩ := hw
    rw [steps] at hzy
    exact hzy ▸ hz
  next _ =>
    have := Nat.pow_le_pow_left hn 2
    omega

/-- In particular, budgets obtained from any noncomplete singly owned
strict equilibrium with positive outdegrees have optimal diameter two. -/
theorem optimal_two {S : V → Finset V} (hv : valid S)
    (hone : ∀ u v, v ∈ S u → u ∉ S v)
    (hpos : ∀ u, 1 ≤ (S u).card) (hn : 2 ≤ Fintype.card V)
    {x y : V} (hne : x ≠ y) (hx : ¬ graph S x y) :
    ∃ T, optimal (fun u ↦ (S u).card) T ∧ diameter T = 2 := by
  obtain ⟨T,ht,hu⟩ := star_feasible S hv hpos x
  have lower (U : V → Finset V) (hf : feasible (fun u ↦ (S u).card) U) : 2 ≤ diameter U :=
    le_of_not_gt fun h ↦ not_complete hv hone hne hx U hf (complete_of_small hn h)
  exact ⟨T, ⟨ht, fun U hf ↦ hu.trans (lower U hf)⟩, le_antisymm hu (lower T ht)⟩

theorem result {k : ℕ} (hk : 2 ≤ k) (S : V → Finset V) {α : ℝ} (h : strictNE S α)
    (hone : ∀ u v, v ∈ S u → u ∉ S v)
    (hd : (∀ u v, dist (graph S) u v ≤ 2*k) ∧ ∃ u v, dist (graph S) u v = 2*k)
    (hpos : ∀ u, 1 ≤ (S u).card) : Conclusion (fun u ↦ (S u).card) S k := by
  have he := strict_of_priced h
  have hs := diameter_eq_of_conn h.2.1 hd
  obtain ⟨x,y,hxy⟩ := hd.2
  have hn := dist_lt_card h.2.1 x y
  have hne : x ≠ y := by rintro rfl; rw [dist_self] at hxy; omega
  have hx : ¬graph S x y := by
    intro ha
    have := dist_le (show steps (graph S) 1 x y from ⟨y, ha, rfl⟩)
    omega
  obtain ⟨T,ht,hdT⟩ := optimal_two h.1 hone hpos (by omega) hne hx
  refine ⟨hpos, he, hs, ⟨T,ht,hdT⟩, le_sSup ⟨S, T, he.nash, ht, ?_⟩⟩
  rw [hs, hdT]
  push_cast
  rw [show (2:ℝ) * k / 2 = k by linarith, ENNReal.ofReal_natCast]

end
end NCG.Budget
