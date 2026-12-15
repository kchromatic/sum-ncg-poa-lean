import NCG.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Choosing the payers, simultaneously for all potential new edges

We use a finite sum over all bit strings. For a fixed player only distinct
coordinates of the string matter. The correction in the exponent makes
each factor have average at most one. A violation makes one product
strictly larger than the total number of constraints, so a string whose
total potential is at most this number works for all constraints.
-/

open scoped Classical
open Finset Real

namespace NCG

noncomputable section

/-- Summing a product of factors on distinct coordinates of a bit string.
Each factor has average at most one. Unused bits can be arbitrary. -/
private theorem bitProduct {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (e : I → J) (he : Function.Injective e)
    (g : I → Bool → ℝ) (hg : ∀ i b, 0 ≤ g i b)
    (hb : ∀ i, g i true + g i false ≤ 2) :
    (∑ x : J → Bool, ∏ i, g i (x (e i))) ≤ (Fintype.card (J → Bool) : ℝ) := by
  let G := Function.extend e g (fun _ _ => (1 : ℝ))
  have ge (i : I) : G (e i) = g i := he.extend_apply _ _ _
  have ge' (j : J) (h : j ∉ Set.range e) : G j = fun _ => 1 :=
    Function.extend_apply' _ _ _ h
  have H (j : J) : 0 ≤ (∑ b, G j b) ∧ (∑ b, G j b) ≤ 2 := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [ge, Fintype.sum_bool]
      exact ⟨add_nonneg (hg _ _) (hg _ _), hb i⟩
    · rw [ge' j hj, Fintype.sum_bool]
      norm_num
  calc
    _ = ∑ x : J → Bool, ∏ j, G j (x j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      apply Fintype.prod_of_injective e he
      · intro j hj
        rw [ge' j hj]
      · intro i
        rw [ge]
    _ = ∏ j, ∑ b, G j b := (Fintype.prod_sum G).symm
    _ ≤ ∏ _j : J, (2 : ℝ) :=
      Finset.prod_le_prod (fun j _ => (H j).1) (fun j _ => (H j).2)
    _ = _ := by simp

/-- The centred exponent for the cost contribution of a single coin. -/
private def payerScore (t a : ℝ) (b : Bool) : ℝ :=
  t * ((if b then a else 0) - a / 2) - t^2 / 8 * a^2

private theorem score_bound (t a : ℝ) :
    exp (payerScore t a true) + exp (payerScore t a false) ≤ 2 := by
  let x := t * a / 2
  have ht : payerScore t a true = x - x^2 / 2 := by
    simp [payerScore, x]
    ring
  have hf : payerScore t a false = -x - x^2 / 2 := by
    simp [payerScore, x]
    ring
  rw [ht, hf, exp_sub, exp_sub, ← add_div, div_le_iff₀ (exp_pos _)]
  have HC := Real.cosh_le_exp_half_sq x
  rw [Real.cosh_eq] at HC
  linarith

/-- One normalised load above 5/8 forces the corresponding exponential
potential above the number of ordered pairs. -/
private theorem score_large {V : Type} [Fintype V] (w : V → ℝ) (ρ : ℝ)
    (hp : 0 < ρ) (hr : 200 * ρ * log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (wn : ∀ v, 0 ≤ w v) (wb : ∀ v, w v ≤ ρ)
    (ws : ∑ v, w v ≤ 1 + 2/(40:ℝ))
    (f : V → Bool) (bad : 5/8 < ∑ v, if f v then w v else 0) :
    (Fintype.card (V × V) : ℝ) < exp (∑ v, payerScore (1/(5*ρ)) (w v) (f v)) := by
  have hw : ∑ v, (w v)^2 ≤ 2 * ρ := by
    calc
      _ ≤ ∑ v, w v * ρ := Finset.sum_le_sum fun v _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (wb v) (wn v)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have gap : 1/10 < (∑ v, if f v then w v else 0) - (∑ v, w v) / 2 := by
    linarith
  let t := 1 / (5*ρ)
  have ht : 0 < t := by unfold t; positivity
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  rw [Fintype.card_prod, Nat.cast_mul, ← exp_log hn', ← exp_add, exp_lt_exp]
  calc
    _ ≤ 1 / (100 * ρ) := by
      apply (le_div_iff₀ (by positivity : 0 < 100 * ρ)).2
      linarith
    _ = t * (1/10) - t^2 / 8 * (2*ρ) := by
      unfold t
      field_simp
      ring
    _ < t * ((∑ v, if f v then w v else 0) - (∑ v, w v) / 2)
          - t^2 / 8 * (∑ v, (w v)^2) := by
      linarith only [mul_lt_mul_of_pos_left gap ht,
        mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ t^2 / 8)]
    _ = _ := by
      simp only [payerScore, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rfl

/-- Lemma 2.3 in weighted form. For fixed u,z the weight of the incident
edge uv is the fraction of a private set that z can recover, measured in
units of P. Zero weights encode pairs that need no constraint. -/
theorem choosePayers {V : Type} [Fintype V] (w : V → V → V → ℝ) (ρ : ℝ)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (_w0 : ∀ u z, w u z u = 0) (wn : ∀ u z v, 0 ≤ w u z v)
    (wb : ∀ u z v, w u z v ≤ ρ) (ws : ∀ u z, ∑ v, w u z v ≤ 1 + 2/(40:ℝ)) :
    ∃ f : V → V → Bool, (∀ u v, u ≠ v → (f u v = true ↔ f v u = false)) ∧
      ∀ u z, (∑ v, if f u v then w u z v else 0) ≤ 5/8 := by
  -- Sort the endpoints to use one bit per undirected edge.
  let idx := Fintype.equivFin V
  let e (u v : V) := if idx u < idx v then (u, v) else (v, u)
  have he (u : V) : Function.Injective (e u) := by
    intro v v' hv
    unfold e at hv
    split_ifs at hv <;> simp only [Prod.mk.injEq] at hv <;> grind
  let turn (u v : V) (b : Bool) := if idx u < idx v then b else !b
  let pay (x : V × V → Bool) (u v : V) := turn u v (x (e u v))
  have hpay (x : V × V → Bool) (u v : V) (h : u ≠ v) :
      pay x u v = true ↔ pay x v u = false := by
    rcases lt_or_gt_of_ne (idx.injective.ne h) with hlt | hgt
    · simp [pay, turn, e, hlt, hlt.not_gt]
    · simp [pay, turn, e, hgt, hgt.not_gt]
  -- Bound the total potential by summing first over all bit strings.
  let t := 1/(5*ρ)
  let potential (x : V × V → Bool) (p : V × V) :=
    exp (∑ v, payerScore t (w p.1 p.2 v) (pay x p.1 v))
  have avg (p : V × V) :
      ∑ x, potential x p ≤ (Fintype.card (V × V → Bool) : ℝ) := by
    let g (v : V) (b : Bool) := exp (payerScore t (w p.1 p.2 v) (turn p.1 v b))
    have hg (v : V) : g v true + g v false ≤ 2 := by
      by_cases h : idx p.1 < idx v
      · simpa [g, turn, h] using score_bound t (w p.1 p.2 v)
      · simpa [g, turn, h, add_comm] using score_bound t (w p.1 p.2 v)
    simp only [potential, Real.exp_sum]
    exact bitProduct (e p.1) (he _) g (fun _ _ => (exp_pos _).le) hg
  have good : ∃ x, ∑ p, potential x p ≤ (Fintype.card (V × V) : ℝ) := by
    by_contra! h
    have H := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      Finset.univ_nonempty (fun x _ => h x)
    rw [Finset.sum_comm (f := potential)] at H
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun p _ => avg p)
    have h'' := lt_of_lt_of_le H h'
    simp [mul_comm] at h''
  obtain ⟨x, hx⟩ := good
  refine ⟨pay x, hpay x, ?_⟩
  intro u z
  by_contra! h
  have hb : (Fintype.card (V × V) : ℝ) < potential x (u,z) :=
    score_large (w u z) ρ hp hr hn (wn u z) (wb u z) (ws u z) (pay x u) h
  have hle : potential x (u,z) ≤ ∑ p, potential x p :=
    Finset.single_le_sum (f := potential x) (fun p _ => (exp_pos _).le) (Finset.mem_univ _)
  exact (not_lt_of_ge (hle.trans hx)) hb

variable {V : Type} [Fintype V] {G : V → V → Prop} {L : ℕ}

/-- A private target of uv witnesses both that uv is a link and that
the target is in the ball at v. -/
theorem priv_first (hc : conn G) (hL : 0 < L) {u v x : V}
    (hx : x ∈ priv G L u v) : G u v ∧ x ∈ ball G L v := by
  obtain ⟨hd, hu⟩ := (mem_filter.mp hx).2
  have hw := dist_steps hc u x
  rw [hd] at hw
  cases L with
  | zero => omega
  | succ k =>
    rw [steps] at hw
    obtain ⟨z, hz, hz'⟩ := hw
    have hl := Nat.lt_succ_of_le (dist_le hz')
    have he := hu z hz hl
    subst z
    exact ⟨hz, mem_filter.mpr ⟨mem_univ _, hl⟩⟩

/-- Distinct private sets at the same vertex are disjoint. -/
theorem priv_disjoint (hc : conn G) (hL : 0 < L) (u : V) (s : Finset V) :
    (s : Set V).PairwiseDisjoint (priv G L u) := by
  intro v _ w _ hne
  refine Finset.disjoint_left.mpr fun x hv hw => ?_
  obtain ⟨huv, hb⟩ := priv_first hc hL hv
  exact hne ((mem_filter.mp hw).2.2 v huv (mem_filter.mp hb).2)

/-- The disjoint private sets can account for at most one copy of each
target within reach of the prospective new neighbour. -/
theorem priv_inter_le (hc : conn G) (hL : 0 < L) (u z : V) (s : Finset V) :
    (∑ v ∈ s, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ ((ball G L z).card : ℝ) := by
  have hd : (s : Set V).PairwiseDisjoint (fun v => priv G L u v ∩ ball G L z) :=
    (priv_disjoint hc hL u s).mono fun _ => inter_subset_left
  have h : (s.biUnion (priv G L u) ∩ ball G L z).card ≤ (ball G L z).card :=
    card_le_card inter_subset_right
  rw [biUnion_inter, card_biUnion hd] at h
  exact_mod_cast h

/-- Choice of payers for the underlying graph, with one common orientation
for all possible deviations and prices. This sums the intersection sizes
of the individual private sets, which are pairwise disjoint. -/
theorem payerProfile (G : V → V → Prop) (L : ℕ) (ρ P : ℝ)
    (hc : conn G) (hirr : ∀ x, ¬ G x x) (hsym : ∀ x y, G x y → G y x)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (hL : 0 < L) (hP : 0 < P)
    (hB : ∀ z, ((ball G L z).card : ℝ) ≤ (1+2/40)*P)
    (hO : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    ∃ S : V → Finset V, graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      ∀ u z, ¬G u z → (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5*P/8 := by
  let w (u z v : V) :=
    if G u z then (0 : ℝ) else ((priv G L u v ∩ ball G L z).card : ℝ) / P
  have hw (u z v : V) (hu : ¬ G u v) : w u z v = 0 := by
    have h : priv G L u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hu (priv_first hc hL hx).1
    simp [w, h]
  have wn (u z v : V) : 0 ≤ w u z v := by
    unfold w
    split <;> positivity
  have wb (u z v : V) : w u z v ≤ ρ := by
    by_cases hz : G u z
    · simpa [w, hz] using hp.le
    by_cases hv : G u v
    · have hne : v ≠ z := by rintro rfl; exact hz hv
      have hs : priv G L u v ⊆ ball G L v := fun _ hx => (priv_first hc hL hx).2
      rw [show w u z v = _ from if_neg hz, div_le_iff₀ hP]
      refine le_trans ?_ (hO v z hne)
      exact_mod_cast card_le_card (inter_subset_inter hs (Subset.refl (ball G L z)))
    · rw [hw u z v hv]
      exact hp.le
  have ws (u z : V) : ∑ v, w u z v ≤ 1 + 2/(40:ℝ) := by
    by_cases hz : G u z
    · simp [w, hz]
      norm_num
    simp only [w, if_neg hz, ← Finset.sum_div]
    exact (div_le_iff₀ hP).2 ((priv_inter_le hc hL u z univ).trans (hB z))
  obtain ⟨f, hf, hb⟩ :=
    choosePayers w ρ hp hr hn (fun u z => hw u z u (hirr u)) wn wb ws
  let S (u : V) := (univ.filter fun v => f u v = true).filter (G u)
  have hS (u v : V) : v ∈ S u ↔ f u v = true ∧ G u v := by simp [S]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · funext u v
    apply propext
    rw [graph, hS, hS]
    constructor
    · rintro (⟨_, h⟩|⟨_, h⟩)
      · exact h
      · exact hsym _ _ h
    · intro h
      have hne : u ≠ v := by rintro rfl; exact hirr u h
      cases hbit : f v u with
      | false => exact Or.inl ⟨(hf u v hne).2 hbit, h⟩
      | true => exact Or.inr ⟨rfl, hsym _ _ h⟩
  · intro u hu
    exact hirr u ((hS u u).mp hu).2
  · intro u v huv hvu
    obtain ⟨ha, he⟩ := (hS u v).mp huv
    have hne : u ≠ v := by rintro rfl; exact hirr u he
    have hfalse := (hf u v hne).1 ha
    exact Bool.false_ne_true (hfalse.symm.trans ((hS v u).mp hvu).1)
  · intro u z hz
    have h : ∑ v ∈ S u, w u z v ≤ 5/8 := by
      refine le_trans ?_ (hb u z)
      rw [← Finset.sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => wn u z v)
    simp only [w, if_neg hz, ← Finset.sum_div] at h
    linarith only [(div_le_iff₀ hP).mp h]

end
end NCG
