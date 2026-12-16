import NCG.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimum and strictness of the star in which the centre buys every edge

All bounds concern connected networks. The distance between distinct
agents is at least two unless one of them buys the link. For connectivity,
choose a first step toward a common root for every nonroot vertex. These
steps charge distinct purchases, even if some links have two buyers.
-/

namespace NCG
open Finset
open scoped Classical
noncomputable section

def starCost (n : ℕ) (α : ℝ) : ℝ := ((n:ℝ)-1)*(α+2*n-2)

variable {V : Type} [Fintype V]

/-- Every link is bought by the centre. -/
def centerStar (c : V) (x : V) : Finset V := if x = c then univ.erase c else ∅

theorem centerStar_valid (c : V) : valid (centerStar c) := by
  intro u
  by_cases h : u = c <;> simp [centerStar, h]

omit [Fintype V] in
private theorem first_step_to {G : V → V → Prop} (hc : conn G) {x c : V} (hne : x ≠ c) :
    ∃ y, G x y ∧ dist G y c < dist G x c := by
  have hw := dist_steps hc x c
  cases hd : dist G x c with
  | zero =>
    rw [hd, steps] at hw
    exact False.elim (hne hw)
  | succ k =>
    rw [hd, steps] at hw
    obtain ⟨y, ha, hp⟩ := hw
    exact ⟨y, ha, Nat.lt_succ_of_le (dist_le hp)⟩

omit [Fintype V] in
private theorem pos_distinct {G : V → V → Prop} (hc : conn G) {x y : V} (hne : x ≠ y) :
    1 ≤ dist G x y := by
  obtain ⟨_, _, h⟩ := first_step_to hc hne
  omega

omit [Fintype V] in
private theorem two_of_nonadjacent {G : V → V → Prop} (hc : conn G) {x y : V}
    (hne : x ≠ y) (ha : ¬ G x y) : 2 ≤ dist G x y := by
  have h := pos_distinct hc hne
  by_contra! h'
  have hw := dist_steps hc x y
  rw [show dist G x y = 1 by omega, steps] at hw
  obtain ⟨z, hz, hz'⟩ := hw
  rw [steps] at hz'
  exact ha (hz' ▸ hz)

private theorem purchase_lower (S : V → Finset V) (hc : conn (graph S)) (c : V) :
    (Fintype.card V : ℝ) - 1 ≤ ∑ u, ((S u).card : ℝ) := by
  have toRoot (x : V) : ∃ y, x ≠ c → graph S x y ∧ dist (graph S) y c < dist (graph S) x c := by
    by_cases h : x = c
    · exact ⟨x, fun hx => (hx h).elim⟩
    obtain ⟨y, hy⟩ := first_step_to hc h
    exact ⟨y, fun _ => hy⟩
  choose p hp using toRoot
  let charge (x : V) := if p x ∈ S x then (x,p x) else (p x,x)
  let purchases (u : V) := ({u} : Finset V) ×ˢ S u
  have hinj : Set.InjOn charge ↑(univ.erase c) := by
    intro x hx y hy he
    have hdx := (hp x (mem_erase.mp hx).1).2
    have hdy := (hp y (mem_erase.mp hy).1).2
    unfold charge at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> grind
  have subset : (univ.erase c).image charge ⊆ univ.biUnion purchases := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hadj := (hp x (mem_erase.mp hx).1).1
    by_cases hb : p x ∈ S x
    · exact mem_biUnion.mpr ⟨x, mem_univ _, by simp [purchases, charge, hb]⟩
    · have hbuy : x ∈ S (p x) := Or.resolve_left hadj hb
      exact mem_biUnion.mpr ⟨p x, mem_univ _, by simp [purchases, charge, hb, hbuy]⟩
  have hcard : (univ.erase c).card ≤ ∑ u, (S u).card := by
    calc
      _ = ((univ.erase c).image charge).card := (card_image_of_injOn hinj).symm
      _ ≤ (univ.biUnion purchases).card := card_le_card subset
      _ ≤ ∑ u, (purchases u).card := card_biUnion_le
      _ = _ := by simp [purchases]
  rw [card_erase_of_mem (mem_univ c), card_univ] at hcard
  rw [sub_le_iff_le_add]
  exact_mod_cast (show Fintype.card V ≤ (∑ u, (S u).card) + 1 by omega)

/-- A purchase can account for at most one unit of distance below two
in each direction of its edge. -/
private def paid (s : Finset V) (y : V) : ℝ := if y ∈ s then 1 else 0

private theorem sum_paid (s : Finset V) : (∑ y, paid s y) = (s.card : ℝ) := by
  simp [paid]

private def pairCharge (S : V → Finset V) (x y : V) : ℝ :=
  (dist (graph S) x y : ℝ) + paid (S x) y + paid (S y) x

private def pairBase (x y : V) : ℝ := 2 - if x = y then 2 else 0

omit [Fintype V] in
private theorem pairCharge_ge (S : V → Finset V) (hc : conn (graph S)) (x y : V) :
    pairBase x y ≤ pairCharge S x y := by
  by_cases hxy : x = y
  · subst y
    simp [pairBase, pairCharge, paid]
    split <;> norm_num
  have hl : (1:ℝ) ≤ dist (graph S) x y := by exact_mod_cast pos_distinct hc hxy
  unfold pairBase pairCharge paid
  rw [if_neg hxy]
  split_ifs with h h' h''
  · linarith
  · linarith
  · linarith
  · have hl' : (2:ℝ) ≤ dist (graph S) x y := by
      exact_mod_cast two_of_nonadjacent hc hxy (by simp [graph, *])
    linarith

private theorem sum_pairBase :
    (∑ x : V, ∑ y, pairBase x y) = (Fintype.card V : ℝ) * (2 * Fintype.card V - 2) := by
  simp [pairBase, Finset.sum_sub_distrib, mul_comm]
  ring

private theorem sum_pairCharge (S : V → Finset V) (α : ℝ) :
    social S α = (∑ x, ∑ y, pairCharge S x y) + (α-2) * ∑ u, ((S u).card : ℝ) := by
  have rev : (∑ x, ∑ y, paid (S y) x) = ∑ u, ((S u).card : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [sum_paid]
  simp only [social, cost, sigma, pairCharge, Finset.sum_add_distrib, sum_paid, rev, ← Finset.mul_sum]
  ring

theorem starLower (S : V → Finset V) {α : ℝ} (ha : 2 ≤ α)
    (hc : conn (graph S)) (c : V) : starCost (Fintype.card V) α ≤ social S α := by
  rw [sum_pairCharge]
  have h1 := Finset.sum_le_sum (s := univ)
    (fun x _ => Finset.sum_le_sum (s := univ) (fun y _ => pairCharge_ge S hc x y))
  rw [sum_pairBase] at h1
  have h2 := mul_le_mul_of_nonneg_left (purchase_lower S hc c) (sub_nonneg.mpr ha)
  unfold starCost
  linarith only [h1, h2]


private theorem star_adj (c x y : V) :
    graph (centerStar c) x y ↔ x ≠ y ∧ (x = c ∨ y = c) := by
  by_cases hx : x = c <;> by_cases hy : y = c <;> simp [graph, centerStar, hx, hy, Ne.symm]

private theorem star_one (c : V) {x y : V} (hne : x ≠ y) (ha : x = c ∨ y = c) :
    steps (graph (centerStar c)) 1 x y := by
  rw [steps]
  exact ⟨y, (star_adj c x y).mpr ⟨hne, ha⟩, by rw [steps]⟩

private theorem star_two {c x y : V} (hx : x ≠ c) (hy : y ≠ c) :
    steps (graph (centerStar c)) 2 x y := by
  rw [steps]
  exact ⟨c, (star_adj c x c).mpr ⟨hx, Or.inr rfl⟩, star_one c (Ne.symm hy) (Or.inl rfl)⟩

theorem centerStar_conn (c : V) : conn (graph (centerStar c)) := by
  intro x y
  by_cases h : x = y
  · exact ⟨0, by rwa [steps]⟩
  by_cases ha : x = c ∨ y = c
  · exact ⟨1, star_one c h ha⟩
  exact ⟨2, star_two (not_or.mp ha).1 (not_or.mp ha).2⟩

theorem centerStar_dist (c x y : V) :
    dist (graph (centerStar c)) x y =
      if x = y then 0 else if x = c ∨ y = c then 1 else 2 := by
  by_cases h : x = y
  · simp [h]
  rw [if_neg h]
  split
  next ha =>
    exact le_antisymm (dist_le (star_one c h ha)) (pos_distinct (centerStar_conn c) h)
  next ha =>
    apply le_antisymm (dist_le (star_two (not_or.mp ha).1 (not_or.mp ha).2))
    exact two_of_nonadjacent (centerStar_conn c) h (by simp [star_adj, ha])

private theorem pairCharge_star (c x y : V) :
    pairCharge (centerStar c) x y = pairBase x y := by
  unfold pairCharge pairBase paid
  rw [centerStar_dist]
  by_cases h : x = y
  · subst y
    by_cases hx : x = c <;> simp [hx, centerStar]
  by_cases hx : x = c
  · have hy : y ≠ c := fun he => h (hx.trans he.symm)
    norm_num [centerStar, hx, hy, Ne.symm hy]
  by_cases hy : y = c
  · norm_num [centerStar, hx, hy]
  norm_num [centerStar, h, hx, hy]

theorem centerStar_social (c : V) (α : ℝ) :
    social (centerStar c) α = starCost (Fintype.card V) α := by
  have hp : (∑ u, ((centerStar c u).card : ℝ)) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.sum_eq_single c]
    · simp [centerStar, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨c⟩)]
    · intro u _ hne
      simp [centerStar, hne]
    · simp
  rw [sum_pairCharge, hp]
  simp_rw [pairCharge_star]
  rw [sum_pairBase, starCost]
  ring

/-- Exact optimum for every price at least two. The minimum is attained
and every valid connected competitor has at least this social cost. -/
theorem starOptimal (hn : 2 ≤ Fintype.card V) {α : ℝ} (ha : 2 ≤ α) :
    (∃ S : V → Finset V, valid S ∧ conn (graph S) ∧ social S α = starCost (Fintype.card V) α) ∧
      ∀ T : V → Finset V, valid T → conn (graph T) →
        starCost (Fintype.card V) α ≤ social T α := by
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact ⟨⟨centerStar c, centerStar_valid c, centerStar_conn c, centerStar_social c α⟩,
    fun T _ hc => starLower T ha hc c⟩


/-- The centre cannot change its strategy while preserving connectivity.
Every other vertex has an empty strategy. -/
private theorem center_fixed (c : V) (T : Finset V) (ht : c ∉ T)
    (hc : conn (graph (Function.update (centerStar c) c T))) : T = centerStar c c := by
  ext x
  by_cases hx : x = c
  · simp [hx, ht, centerStar]
  have hxt : x ∈ T := by
    obtain ⟨y, ha, _⟩ := first_step_to hc hx
    by_cases hy : y = c
    · simpa [graph, hy, hx, centerStar] using ha
    · simp [graph, hy, hx, centerStar] at ha
  simp [centerStar, hx, hxt]

/-- At each destination a leaf can only gain by buying a direct edge, and
its gain there is at most one. -/
private theorem leaf_gains {u c : V} (hu : u ≠ c) (T : Finset V)
    (hc : conn (graph (Function.update (centerStar c) u T))) (v : V) :
    (dist (graph (centerStar c)) u v : ℝ) ≤
      dist (graph (Function.update (centerStar c) u T)) u v + paid T v := by
  rw [centerStar_dist]
  by_cases hv : u = v
  · rw [if_pos hv, Nat.cast_zero]
    unfold paid
    split <;> positivity
  have hd : (1:ℝ) ≤ dist (graph (Function.update (centerStar c) u T)) u v := by
    exact_mod_cast pos_distinct hc hv
  rw [if_neg hv]
  by_cases h : v = c
  · rw [if_pos (Or.inr h)]
    unfold paid
    split <;> push_cast <;> linarith
  rw [if_neg (not_or.mpr ⟨hu, h⟩)]
  unfold paid
  split
  next => push_cast; linarith
  next hmiss =>
    have hna : ¬ graph (Function.update (centerStar c) u T) u v := by
      simp [graph, centerStar, hmiss, Ne.symm hv, h]
    rw [add_zero]
    exact_mod_cast two_of_nonadjacent hc hv hna

/-- The star in which the centre buys every edge is a strict Nash equilibrium for α > 1. -/
theorem centerStar_strict (c : V) {α : ℝ} (ha : 1 < α) : strictNE (centerStar c) α := by
  refine ⟨centerStar_valid c, centerStar_conn c, ?_⟩
  intro u T ht hdiff hc
  by_cases hu : u = c
  · subst u
    exact (hdiff (center_fixed c T ht hc)).elim
  have he : centerStar c u = ∅ := by simp [centerStar, hu]
  rw [he] at hdiff
  have hp : (0:ℝ) < T.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hdiff)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun v _ => leaf_gains hu T hc v)
  rw [Finset.sum_add_distrib, sum_paid] at hl
  simp only [cost, he, card_empty, Nat.cast_zero, mul_zero, zero_add, Function.update_self, sigma]
  linarith only [hl, mul_lt_mul_of_pos_right ha hp]

end
end NCG
