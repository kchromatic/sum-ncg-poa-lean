import NCG.PoA
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.Positivity

/-!
# Correspondence with the standard extended graph metric

The proof of the game inequalities works with finite real costs, on connected
outcomes. Here the same result is transported to Mathlib simple graphs and to
costs in the extended nonnegative reals. In particular, disconnected deviations
and disconnected candidates for the social optimum are explicitly quantified
over in the final statement.
-/

open Finset
open scoped Classical ENNReal ENat
noncomputable section

namespace NCG.MathlibGame

variable {V : Type} {S : V → Finset V} {G : SimpleGraph V} {x y : V}

/-- Simple undirected graph induced by either endpoint paying. -/
def network (S : V → Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (b ∈ S a ∨ a ∈ S b)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem network_adj (hv : valid S) : (network S).Adj = graph S := by
  funext a b
  apply propext
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    exact h.elim (hv a) (hv a)

/-- Exact step witnesses give Mathlib walks of the same length. -/
theorem walk_of_steps {n : ℕ} (h : steps G.Adj n x y) :
    ∃ p : G.Walk x y, p.length = n := by
  induction n generalizing x with
  | zero =>
    rw [steps] at h
    subst y
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    rw [steps] at h
    obtain ⟨z, hxz, hzy⟩ := h
    obtain ⟨p, hp⟩ := ih hzy
    exact ⟨.cons hxz p, by simp [hp]⟩

theorem steps_of_walk (p : G.Walk x y) : steps G.Adj p.length x y := by
  induction p with
  | nil => simp [steps]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, steps]
    exact ⟨_, h, ih⟩

theorem conn_iff : conn G.Adj ↔ G.Preconnected := by
  constructor
  · intro h a b
    obtain ⟨n, hn⟩ := h a b
    obtain ⟨p, _⟩ := walk_of_steps hn
    exact ⟨p⟩
  · intro h a b
    obtain ⟨p⟩ := h a b
    exact ⟨_, steps_of_walk p⟩

theorem edist_eq (hc : conn G.Adj) (a b : V) :
    G.edist a b = ↑(dist G.Adj a b) := by
  obtain ⟨p, hp⟩ := walk_of_steps (dist_steps hc a b)
  obtain ⟨q, hq⟩ := (conn_iff.mp hc a b).exists_walk_length_eq_edist
  apply le_antisymm
  · simpa only [hp] using p.edist_le
  · rw [← hq]
    exact_mod_cast dist_le (steps_of_walk q)

theorem ediam_eq {L : ℕ} (hc : conn G.Adj) (hmax : ∀ a b, dist G.Adj a b ≤ L)
    (hex : ∃ a b, dist G.Adj a b = L) : G.ediam = L := by
  apply le_antisymm
  · apply SimpleGraph.ediam_le_of_edist_le
    intro a b
    rw [edist_eq hc]
    exact_mod_cast hmax a b
  · obtain ⟨a, b, he⟩ := hex
    have h : G.edist a b ≤ G.ediam := SimpleGraph.edist_le_ediam
    rwa [edist_eq hc, he] at h

variable [Fintype V] {α : ℝ}

/-- SUM distance cost, with disconnected pairs at infinite distance. -/
def distanceSum (G : SimpleGraph V) (u : V) : ℝ≥0∞ :=
  ∑ x, (G.edist u x : ℝ≥0∞)

def playerCost (S : V → Finset V) (α : ℝ) (u : V) : ℝ≥0∞ :=
  ENNReal.ofReal α * (S u).card + distanceSum (network S) u

def totalCost (S : V → Finset V) (α : ℝ) : ℝ≥0∞ := ∑ u, playerCost S α u

/-- All legal unilateral deviations, with no restriction on connectivity. -/
def strictEquilibrium (S : V → Finset V) (α : ℝ) : Prop :=
  valid S ∧ ∀ u (T : Finset V), u ∉ T → T ≠ S u →
    playerCost S α u < playerCost (Function.update S u T) α u

/-- All incident edge deletions and swaps, including swaps that try to
add an edge that already exists. -/
def strictSwapEquilibrium (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v →
    let H := G.deleteEdges {s(u, v)}
    distanceSum G u < distanceSum H u ∧
    ∀ z, z ≠ u → z ≠ v → distanceSum G u < distanceSum (H ⊔ SimpleGraph.edge u z) u


theorem distanceSum_eq (hc : conn G.Adj) (u : V) :
    distanceSum G u = ENNReal.ofReal (sigma G.Adj u) := by
  unfold distanceSum sigma
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simp only [edist_eq hc, ENat.toENNReal_coe, ENNReal.ofReal_natCast]

theorem distanceSum_infinite (hc : ¬ conn G.Adj) (u : V) : distanceSum G u = ∞ := by
  have hex : ∃ v, ¬ G.Reachable u v := by
    by_contra! h
    exact hc (conn_iff.mpr (fun x y => (h x).symm.trans (h y)))
  obtain ⟨v, hv⟩ := hex
  exact ENNReal.sum_eq_top.mpr ⟨v, mem_univ v,
    by rw [SimpleGraph.edist_eq_top_of_not_reachable hv, ENat.toENNReal_top]⟩

theorem playerCost_eq (hv : valid S) (hc : conn (graph S)) (hα : 0 ≤ α) (u : V) :
    playerCost S α u = ENNReal.ofReal (cost S α u) := by
  have hp : conn (network S).Adj := by rw [network_adj hv]; exact hc
  unfold playerCost cost
  rw [distanceSum_eq hp, network_adj hv, ENNReal.ofReal_add (by positivity)
    (by unfold sigma; positivity), ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast]

theorem playerCost_infinite (hv : valid S) (hc : ¬ conn (graph S)) (α : ℝ) (u : V) :
    playerCost S α u = ∞ := by
  have hp : ¬ conn (network S).Adj := by rw [network_adj hv]; exact hc
  rw [playerCost, distanceSum_infinite hp, add_top]

theorem totalCost_eq (hv : valid S) (hc : conn (graph S)) (hα : 0 ≤ α) :
    totalCost S α = ENNReal.ofReal (social S α) := by
  unfold totalCost social
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; unfold cost sigma; positivity)]
  exact sum_congr rfl fun u _ => playerCost_eq hv hc hα u

theorem totalCost_infinite (hv : valid S) (hc : ¬ conn (graph S)) (α : ℝ) :
    totalCost S α = ∞ := by
  have hex : Nonempty V := by
    by_contra h
    exact hc (fun u _ => (h ⟨u⟩).elim)
  obtain ⟨u⟩ := hex
  exact ENNReal.sum_eq_top.mpr ⟨u, mem_univ u, playerCost_infinite hv hc α u⟩

omit [Fintype V] in
theorem valid_update (hv : valid S) {u : V} {T : Finset V} (hT : u ∉ T) :
    valid (Function.update S u T) := by
  intro x
  by_cases h : x = u
  · subst x
    simpa only [Function.update_self] using hT
  · simpa only [Function.update_of_ne h] using hv x

/-- Explicit equivalence with the real-cost connected-deviation formulation.
The reverse implication also establishes connectivity of every strict
equilibrium. At a disconnected outcome, every player's cost would be infinite. -/
theorem strictNE_iff (hα : 0 ≤ α) :
    strictNE S α ↔ strictEquilibrium S α := by
  constructor
  · rintro ⟨hv, hc, hne⟩
    refine ⟨hv, ?_⟩
    intro u T hT hn
    rw [playerCost_eq hv hc hα]
    by_cases hc' : conn (graph (Function.update S u T))
    · rw [playerCost_eq (valid_update hv hT) hc' hα]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold cost sigma; positivity)).mpr
        (hne u T hT hn hc')
    · rw [playerCost_infinite (valid_update hv hT) hc']
      exact ENNReal.ofReal_lt_top
  · rintro ⟨hv, hne⟩
    have hc : conn (graph S) := by
      by_contra h
      unfold conn at h
      push Not at h
      obtain ⟨u, v, huv⟩ := h
      have hneuv : u ≠ v := fun e => huv 0 (by rw [steps]; exact e)
      have hnotin : v ∉ S u := fun hmem =>
        huv 1 (by rw [steps]; exact ⟨v, Or.inl hmem, by rw [steps]⟩)
      have ht : u ∉ insert v (S u) := by simp [hv u, hneuv]
      have hneq : insert v (S u) ≠ S u := by
        intro he
        exact hnotin (he ▸ mem_insert_self v (S u))
      have himp := hne u _ ht hneq
      rw [playerCost_infinite hv (fun h => (h u v).elim huv)] at himp
      exact (not_lt_of_ge le_top) himp
    refine ⟨hv, hc, ?_⟩
    intro u T hT hn hc'
    have h := hne u T hT hn
    rw [playerCost_eq hv hc hα, playerCost_eq (valid_update hv hT) hc' hα] at h
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h).1


omit [Fintype V] in
theorem delete_adj (G : SimpleGraph V) (u v : V) :
    (G.deleteEdges {s(u, v)}).Adj = delete G.Adj u v := by
  funext a b
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, delete, not_or]

omit [Fintype V] in
theorem swap_adj (G : SimpleGraph V) {u v z : V} (hzu : z ≠ u) :
    ((G.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge u z).Adj = swap G.Adj u v z := by
  funext a b
  apply propext
  rw [SimpleGraph.sup_adj, delete_adj, SimpleGraph.edge_adj]
  unfold delete swap
  grind

omit [Fintype V] in
theorem swap_of_adj {u v z : V} (hzv : z ≠ v) (hadj : G.Adj u z) :
    ((G.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge u z) = G.deleteEdges {s(u, v)} := by
  apply sup_eq_left.mpr
  intro a b hab
  rw [SimpleGraph.edge_adj] at hab
  have hzu : u ≠ z := hadj.ne
  have hsymm := hadj.symm
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  grind

theorem distanceSum_strict {H : SimpleGraph V} {u : V}
    (hc : conn G.Adj) (h : conn H.Adj → sigma G.Adj u < sigma H.Adj u) :
    distanceSum G u < distanceSum H u := by
  rw [distanceSum_eq hc]
  by_cases hc' : conn H.Adj
  · rw [distanceSum_eq hc']
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold sigma; positivity)).mpr (h hc')
  · rw [distanceSum_infinite hc']
    exact ENNReal.ofReal_lt_top

theorem strictSwap_to_mathlib (h : strictSwap G.Adj) : strictSwapEquilibrium G := by
  intro u v huv
  obtain ⟨hdelete, hswap⟩ := h.2 u v huv
  have hd : distanceSum G u < distanceSum (G.deleteEdges {s(u, v)}) u := by
    apply distanceSum_strict h.1
    rwa [delete_adj]
  refine ⟨hd, ?_⟩
  intro z hzu hzv
  by_cases hadj : G.Adj u z
  · rw [swap_of_adj hzv hadj]
    exact hd
  · apply distanceSum_strict h.1
    rw [swap_adj G hzu]
    exact hswap z hzu hzv hadj


/-- The witness stated with Mathlib's native metric, degrees and diameter.
The comparison profile minimizes social cost over all valid profiles. -/
def Witness (k n : ℕ) (lo hi r : ℝ) (d : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (S : W → Finset W),
    Fintype.card W = n ∧ valid S ∧
    (∀ u, (network S).degree u ≤ d) ∧ (network S).ediam = ↑(2*k : ℕ) ∧
    strictSwapEquilibrium (network S) ∧
    ∀ α, lo ≤ α → α ≤ hi → strictEquilibrium S α ∧
      ∃ T : W → Finset W, valid T ∧ (∀ U : W → Finset W, valid U → totalCost T α ≤ totalCost U α) ∧
        0 < totalCost T α ∧ totalCost T α < ∞ ∧
        ENNReal.ofReal r ≤ totalCost S α / totalCost T α

/-- Weak Nash equilibria use arbitrary replacements with infinite cost
for disconnected outcomes. -/
def equilibrium (S : V → Finset V) (α : ℝ) : Prop :=
  valid S ∧ ∀ u (T : Finset V), u ∉ T →
    playerCost S α u ≤ playerCost (Function.update S u T) α u

/-- Minimization without a connectivity guard. -/
def optimum (T : V → Finset V) (α : ℝ) : Prop :=
  valid T ∧ ∀ U : V → Finset V, valid U → totalCost T α ≤ totalCost U α

def PoA (n : ℕ) (α : ℝ) : ℝ≥0∞ :=
  sSup {x | ∃ (W : Type) (_ : Fintype W) (S T : W → Finset W),
    Fintype.card W = n ∧ equilibrium S α ∧ optimum T α ∧
    x = totalCost S α / totalCost T α}

/-- A single player can ensure connectivity by buying every possible link. -/
theorem buy_all_connected (S : V → Finset V) (u : V) :
    conn (graph (Function.update S u (univ.erase u))) := by
  let T := Function.update S u (univ.erase u)
  have link (x : V) (hx : x ≠ u) : x ∈ T u := by simp [T, hx]
  intro a b
  by_cases ha : a = u
  · subst a
    by_cases hb : b = u
    · exact ⟨0, by rw [steps]; exact hb.symm⟩
    exact ⟨1, by rw [steps]; exact ⟨b, Or.inl (link b hb), by rw [steps]⟩⟩
  by_cases hb : b = u
  · exact ⟨1, by rw [steps]; exact ⟨u, Or.inr (link a ha), by rw [steps]; exact hb.symm⟩⟩
  refine ⟨2, ?_⟩
  rw [steps]
  refine ⟨u, Or.inr (link a ha), ?_⟩
  rw [steps]
  exact ⟨b, Or.inl (link b hb), by rw [steps]⟩

theorem nash_iff (hα : 0 ≤ α) : nash S α ↔ equilibrium S α := by
  constructor
  · rintro ⟨hv, hc, hne⟩
    refine ⟨hv, ?_⟩
    intro u T hT
    by_cases hc' : conn (graph (Function.update S u T))
    · rw [playerCost_eq hv hc hα, playerCost_eq (valid_update hv hT) hc' hα]
      exact ENNReal.ofReal_le_ofReal (hne u T hT hc')
    · rw [playerCost_infinite (valid_update hv hT) hc']
      exact le_top
  · rintro ⟨hv, hne⟩
    have hc : conn (graph S) := by
      by_contra h
      have hex : Nonempty V := by
        by_contra hn
        exact h (fun u _ => (hn ⟨u⟩).elim)
      obtain ⟨u⟩ := hex
      have ht : u ∉ univ.erase u := notMem_erase _ _
      have hbad := hne u _ ht
      rw [playerCost_infinite hv h, playerCost_eq (valid_update hv ht)
        (buy_all_connected S u) hα] at hbad
      exact (not_le_of_gt ENNReal.ofReal_lt_top) hbad
    refine ⟨hv, hc, ?_⟩
    intro u T hT hc'
    have h := hne u T hT
    rw [playerCost_eq hv hc hα, playerCost_eq (valid_update hv hT) hc' hα] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by unfold cost sigma; positivity)).mp h

theorem optimal_iff (hα : 0 ≤ α) : optimal S α ↔ optimum S α := by
  constructor
  · rintro ⟨hv, hc, hm⟩
    refine ⟨hv, ?_⟩
    intro U hU
    by_cases hc' : conn (graph U)
    · rw [totalCost_eq hv hc hα, totalCost_eq hU hc' hα]
      exact ENNReal.ofReal_le_ofReal (hm U hU hc')
    · rw [totalCost_infinite hU hc']
      exact le_top
  · rintro ⟨hv, hm⟩
    have hc : conn (graph S) := by
      by_contra h
      have hex : Nonempty V := by
        by_contra hn
        exact h (fun u _ => (hn ⟨u⟩).elim)
      obtain ⟨u⟩ := hex
      have ht : u ∉ univ.erase u := notMem_erase _ _
      have hbad := hm _ (valid_update hv ht)
      rw [totalCost_infinite hv h, totalCost_eq (valid_update hv ht)
        (buy_all_connected S u) hα] at hbad
      exact (not_le_of_gt ENNReal.ofReal_lt_top) hbad
    refine ⟨hv, hc, ?_⟩
    intro U hU hc'
    have h := hm U hU
    rw [totalCost_eq hv hc hα, totalCost_eq hU hc' hα] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by unfold social cost sigma; positivity)).mp h


theorem ratio_eq {T : V → Finset V} (hα : 0 ≤ α) (hS : nash S α) (hT : optimal T α)
    (hp : 0 < social T α) :
    totalCost S α / totalCost T α = ENNReal.ofReal (social S α / social T α) := by
  rw [totalCost_eq hS.1 hS.2.1 hα, totalCost_eq hT.1 hT.2.1 hα,
    ENNReal.ofReal_div_of_pos hp]

/-- Equality of the two prices of anarchy, pointwise on the game's domain. -/
theorem poa_eq {n : ℕ} (hn : 2 ≤ n) (hα : 0 ≤ α) :
    PoA n α = NCG.PoA n α := by
  unfold PoA NCG.PoA
  congr 1
  ext x
  constructor
  · rintro ⟨W, iW, S, T, hw, he, ho, rfl⟩
    have hs := (nash_iff hα).mpr he
    have ht := (optimal_iff hα).mpr ho
    exact ⟨W, iW, S, T, hw, hs, ht, ratio_eq hα hs ht
      (connected_social_pos (hw.symm ▸ hn) hα ht.2.1)⟩
  · rintro ⟨W, iW, S, T, hw, he, ho, rfl⟩
    exact ⟨W, iW, S, T, hw, (nash_iff hα).mp he, (optimal_iff hα).mp ho,
      (ratio_eq hα he ho (connected_social_pos (hw.symm ▸ hn) hα ho.2.1)).symm⟩

theorem degree_eq (hv : valid S) (u : V) :
    (network S).degree u = (nbr (graph S) u).card := by
  have he : (network S).neighborFinset u = nbr (graph S) u := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, network_adj hv]
    simp [nbr]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he]

end NCG.MathlibGame

namespace NCG
open MathlibGame

/-- The finite result with Mathlib distances and fully extended costs.
In particular, the theorem quantifies over *all* legal deviations. -/
theorem Witness.mathlib {k n : ℕ} {lo hi r : ℝ} {d : ℕ}
    (h : Witness k n lo hi r d) (hlo : 0 ≤ lo) (hinterval : lo ≤ hi) :
    MathlibGame.Witness k n lo hi r d := by
  obtain ⟨W, iW, S, hn, hd, hdiam, hswap, hprices⟩ := h
  have hv := (hprices lo le_rfl hinterval).1.1
  refine ⟨W, iW, S, hn, hv, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [degree_eq hv]
    exact hd u
  · apply ediam_eq
    · rw [network_adj hv]; exact hswap.1
    · rw [network_adj hv]
      exact hdiam.1
    · rw [network_adj hv]
      exact hdiam.2
  · apply strictSwap_to_mathlib
    rwa [network_adj hv]
  · intro α hlow hhigh
    have hα := hlo.trans hlow
    obtain ⟨he, T, hT, hc, hm, hp, hr⟩ := hprices α hlow hhigh
    have ho : optimal T α := ⟨hT, hc, hm⟩
    refine ⟨(strictNE_iff hα).mp he, T, hT, ((optimal_iff hα).mp ho).2, ?_, ?_, ?_⟩
    · rw [totalCost_eq hT hc hα]
      exact ENNReal.ofReal_pos.mpr hp
    · rw [totalCost_eq hT hc hα]
      exact ENNReal.ofReal_lt_top
    · rw [ratio_eq hα he.nash ho hp]
      exact ENNReal.ofReal_le_ofReal hr

end NCG


namespace NCG
open Filter

/-- Transport the entire finite theorem, including the price interval.
No extra game-theoretic hypotheses are required. -/
theorem AsymptoticInput.mathlib (H : AsymptoticInput NCG.Witness) :
    AsymptoticInput MathlibGame.Witness := by
  intro k q hk hprime hq d P
  obtain ⟨n, hl, hu, hw⟩ := H k q hk hprime hq
  have hk5 : k ≤ k^5 := le_self_pow₀ (by omega) (by decide)
  have hqd : q+1 ≤ d := le_self_pow₀ (by omega) (by omega)
  have hd : (40 : ℝ) ≤ d := by exact_mod_cast (show 40 ≤ d by omega)
  have hp : (0 : ℝ) < d := by linarith
  refine ⟨n, hl, hu, hw.mathlib (by positivity) ?_⟩
  change 8 * (P:ℝ) / d ≤ 5/6*(P:ℝ)
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) P),
    Nat.cast_nonneg (α := ℝ) P]

theorem MathlibGame.unbounded (H : AsymptoticInput NCG.Witness) (C : ℝ) :
    ∃ᶠ n in atTop, ∃ α : ℝ, 0 < α ∧ ENNReal.ofReal C < MathlibGame.PoA n α := by
  refine ((PoA_unbounded H C).and_eventually (eventually_ge_atTop 2)).mono ?_
  rintro n ⟨⟨α, ha, hc⟩, hn⟩
  exact ⟨α, ha, by rwa [MathlibGame.poa_eq hn ha.le]⟩

theorem MathlibGame.fixed_limsup (H : AsymptoticInput NCG.Witness)
    {e : ℝ} (he : 0 < e) (he' : e < 1/2) :
    ENNReal.ofReal ((⌈1/e⌉₊:ℝ)-1) ≤
      limsup (fun n : ℕ => MathlibGame.PoA n ((n:ℝ)^(1-e))) atTop := by
  have heq : (fun n : ℕ => MathlibGame.PoA n ((n:ℝ)^(1-e))) =ᶠ[atTop]
      (fun n : ℕ => NCG.PoA n ((n:ℝ)^(1-e))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact MathlibGame.poa_eq hn (by positivity)
  rw [limsup_congr heq]
  exact PoA_fixed_limsup H he he'

end NCG

