import NCG.Buyers
import NCG.BudgetDefs

/-!
# Choosing orientations when each bit selects a pair of contributions

A cycle orientation determines one of two possible contributions to each
constraint. This file proves the simultaneous bound for an arbitrary
finite family of such binary choices. As in the original buyer argument
all probabilities are evaluated by finite sums.
-/

open scoped Classical
open Finset Real

namespace NCG
noncomputable section

private def cycleScore (t : ℝ) (a : Bool → ℝ) (b : Bool) : ℝ :=
  t * (a b - (a true + a false) / 2) - t^2 / 8 * (a true - a false)^2

private theorem cycleScore_bound (t : ℝ) (a : Bool → ℝ) :
    (∑ b, exp (cycleScore t a b)) ≤ 2 := by
  let x := t * (a true - a false) / 2
  have ht : cycleScore t a true = x - x^2 / 2 := by unfold cycleScore x; ring
  have hf : cycleScore t a false = -x - x^2 / 2 := by unfold cycleScore x; ring
  rw [Fintype.sum_bool, ht, hf, exp_sub, exp_sub, ← add_div, div_le_iff₀ (exp_pos _)]
  have HC := Real.cosh_le_exp_half_sq x
  rw [Real.cosh_eq] at HC
  linarith

variable {I V : Type} [Fintype I] [Fintype V]

private theorem cycleScore_large (a : I → Bool → ℝ) (ρ : ℝ)
    (hp : 0 < ρ) (hr : 200 * ρ * log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (ha : ∀ i b, 0 ≤ a i b ∧ a i b ≤ ρ)
    (hs : ∑ i, (a i true + a i false) ≤ 1 + 2/(40:ℝ))
    (f : I → Bool) (bad : 5/8 < ∑ i, a i (f i)) :
    (Fintype.card (V × V) : ℝ) < exp (∑ i, cycleScore (1/(5*ρ)) (a i) (f i)) := by
  have hw : ∑ i, (a i true - a i false)^2 ≤ 2 * ρ := by
    calc
      _ ≤ ∑ i, (a i true + a i false) * ρ := Finset.sum_le_sum fun i _ => by
        obtain ⟨hl, hu⟩ := ha i true
        obtain ⟨hl', hu'⟩ := ha i false
        nlinarith [mul_nonneg hl hl']
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have gap : 1/10 < (∑ i, a i (f i)) - (∑ i, (a i true + a i false)) / 2 := by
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
    _ < t * ((∑ i, a i (f i)) - (∑ i, (a i true + a i false)) / 2)
          - t^2 / 8 * (∑ i, (a i true - a i false)^2) := by
      linarith only [mul_lt_mul_of_pos_left gap ht,
        mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ t^2 / 8)]
    _ = _ := by
      simp only [cycleScore, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rfl

/-- The two values of each bit may produce different nonnegative loads,
both subject to the same cap. The sum constraint counts both available
values, before any orientation is chosen. -/
theorem chooseCycleBits (a : V → V → I → Bool → ℝ) (ρ : ℝ)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (ha : ∀ u z i b, 0 ≤ a u z i b ∧ a u z i b ≤ ρ)
    (hs : ∀ u z, ∑ i, (a u z i true + a u z i false) ≤ 1 + 2/(40:ℝ)) :
    ∃ f : I → Bool, ∀ u z, (∑ i, a u z i (f i)) ≤ 5/8 := by
  let t := 1/(5*ρ)
  let pot (f : I → Bool) (p : V × V) :=
    exp (∑ i, cycleScore t (a p.1 p.2 i) (f i))
  have avg (p : V × V) : ∑ f, pot f p ≤ (Fintype.card (I → Bool) : ℝ) := by
    let g (i : I) (b : Bool) := exp (cycleScore t (a p.1 p.2 i) b)
    simp only [pot, Real.exp_sum]
    calc
      _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
      _ ≤ ∏ _i : I, (2:ℝ) := Finset.prod_le_prod
        (fun i _ => Finset.sum_nonneg fun b _ => (exp_pos _).le)
        (fun i _ => cycleScore_bound _ _)
      _ = _ := by simp
  have good : ∃ f, ∑ p, pot f p ≤ (Fintype.card (V × V) : ℝ) := by
    by_contra! h
    have H := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      Finset.univ_nonempty (fun f _ => h f)
    rw [Finset.sum_comm (f := pot)] at H
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun p _ => avg p)
    have h'' := lt_of_lt_of_le H h'
    simp [mul_comm] at h''
  obtain ⟨f, hf⟩ := good
  refine ⟨f, ?_⟩
  intro u z
  by_contra! h
  have hb : (Fintype.card (V × V) : ℝ) < pot f (u,z) :=
    cycleScore_large (a u z) ρ hp hr hn (ha u z) (hs u z) f h
  have hle : pot f (u,z) ≤ ∑ p, pot f p :=
    Finset.single_le_sum (f := pot f) (fun p _ => (exp_pos _).le) (Finset.mem_univ _)
  exact (not_lt_of_ge (hle.trans hf)) hb

/-- Apply the binary choice bound to one bit per orientable piece of
the decomposition. The weight associated with each choice is a sum
over at most one neighbour of the fixed vertex. -/
theorem balancedBuyerProfile_of_decomposition (G : V → V → Prop) (L : ℕ) (ρ P : ℝ)
    (hc : conn G) (hD : Decomposition G)
    (hp : 0 < ρ) (hr : 200*ρ*Real.log (Fintype.card V) ≤ 1) (hn : 2 ≤ Fintype.card V)
    (hL : 0 < L) (hP : 0 < P)
    (hB : ∀ z, ((ball G L z).card : ℝ) ≤ (1+2/40)*P)
    (hO : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ*P) :
    ∃ S : V → Finset V, graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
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
  have ws (u z : V) : ∑ v ∈ nbr G u, w u z v ≤ 1 + 2/(40:ℝ) := by
    by_cases hz : G u z
    · simp [w, hz]
      norm_num
    simp only [w, if_neg hz, ← Finset.sum_div]
    exact (div_le_iff₀ hP).2 ((priv_inter_le hc hL u z (nbr G u)).trans (hB z))
  obtain ⟨n, E, hcard, hsum, hdecomp⟩ := hD
  let a (u z : V) (i : Fin n) (b : Bool) := ∑ v ∈ E i u b, w u z v
  have ha (u z : V) (i : Fin n) (b : Bool) : 0 ≤ a u z i b ∧ a u z i b ≤ ρ := by
    refine ⟨Finset.sum_nonneg fun v _ => wn u z v, ?_⟩
    calc
      a u z i b ≤ ∑ _v ∈ E i u b, ρ := Finset.sum_le_sum fun v _ => wb u z v
      _ = ((E i u b).card : ℝ) * ρ := by simp
      _ ≤ ρ := mul_le_of_le_one_left hp.le (by exact_mod_cast hcard i u b)
  have ht (u z : V) : ∑ i, (a u z i true + a u z i false) ≤ 1 + 2/(40:ℝ) :=
    (hsum u (w u z)).trans_le (ws u z)
  obtain ⟨f, hf⟩ := chooseCycleBits a ρ hp hr hn ha ht
  let S := fun u => univ.biUnion (fun i => E i u (f i))
  obtain ⟨he, hv, hu, hb, hw'⟩ := hdecomp f
  refine ⟨S, he, hv, hu, hb, ?_⟩
  intro u z hz
  have h : ∑ v ∈ S u, w u z v ≤ 5/8 := (hw' u (w u z)).trans_le (hf u z)
  simp only [w, if_neg hz, ← Finset.sum_div] at h
  linarith only [(div_le_iff₀ hP).mp h]

end
end NCG
