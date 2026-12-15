import NCG.Welfare

/-!
# An arbitrary graph satisfying the two estimates

This states Proposition 2.2 before specializing to the folded flag graphs.
The integer diameter bound need not be even. In particular, the social
cost estimate here retains the dependence on the actual degree cap.
-/

namespace NCG
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : V → V → Prop} {d L : ℕ}

/-- The ball with strict radius L contains at most (1 + 2/d) d^(L-1)
vertices. Only connectivity and the degree bound are needed. -/
theorem ball_size_sharp (hc : conn G) (hdeg : ∀ x, (nbr G x).card ≤ d)
    (hd : 2 ≤ d) (hL : 0 < L) (u : V) :
    ((ball G L u).card : ℝ) ≤ (1 + 2 / (d : ℝ)) * (d : ℝ)^(L-1) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  cases L with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel]
    cases n with
    | zero =>
      have h := ball_succ_le hc hdeg 0 u
      rw [show ball G 0 u = ∅ by simp [ball], card_empty, zero_add, pow_zero] at h
      rw [pow_zero, mul_one]
      exact le_add_of_le_of_nonneg (by exact_mod_cast h) (by positivity)
    | succ n =>
      have h : (ball G (n+1+1) u).card ≤ 2*d^n+d^(n+1) :=
        (ball_succ_le hc hdeg (n+1) u).trans
          (Nat.add_le_add_right (ball_le_two hc hdeg hd n u) _)
      calc
        _ ≤ 2*(d:ℝ)^n+(d:ℝ)^(n+1) := by exact_mod_cast h
        _ = _ := by rw [pow_succ]; field_simp; ring

/-- The nonempty-private-target condition ensures the diameter is attained.
Connectivity and the presence of two distinct players give at least one edge. -/
theorem diameter_from_private (hc : conn G) (hn : 2 ≤ Fintype.card V)
    {P : ℝ} (hP : 0 < P)
    (hpr : ∀ u v, G u v → 15 / 16 * P ≤ ((priv G L u v).card : ℝ)) :
    ∃ u v, dist G u v = L := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨n, hp⟩ := hc x y
  cases n with
  | zero => rw [steps] at hp; exact (hxy hp).elim
  | succ n =>
    rw [steps] at hp
    obtain ⟨z, hxz, _⟩ := hp
    have hpos : (0 : ℝ) < (priv G L x z).card := lt_of_lt_of_le (by positivity) (hpr x z hxz)
    obtain ⟨v, hv⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨x, v, (mem_filter.mp hv).2.1⟩

private theorem overlap_fraction {n : ℕ} {ρ : ℝ} (hn : 2 ≤ n) (hp : 0 < ρ)
    (hr : 200 * ρ * Real.log n ≤ 1) : ρ ≤ 5 / 8 := by
  have hlog : (1:ℝ)/2 ≤ Real.log n := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn))
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  linarith only [mul_le_mul_of_nonneg_left hlog hp.le, hr]


/-- Proposition 2.2, including the same payers for the entire price
interval and the social cost estimate for all ownership assignments. -/
theorem sufficient (G : V → V → Prop) (L d : ℕ) (ρ : ℝ)
    (hn : 2 ≤ Fintype.card V) (hc : conn G)
    (hirr : ∀ u, ¬ G u u) (hsym : ∀ u v, G u v → G v u)
    (hdeg : ∀ u, (nbr G u).card ≤ d) (hd : 40 ≤ d)
    (hL : 2 ≤ L) (hdiam : ∀ u v, dist G u v ≤ L)
    (hp : 0 < ρ) (hr : 200 * ρ * Real.log (Fintype.card V) ≤ 1)
    (hpr : ∀ u v, G u v → 15 / 16 * (d : ℝ)^(L-1) ≤ ((priv G L u v).card : ℝ))
    (hO : ∀ v z, v ≠ z →
      ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ * (d : ℝ)^(L-1)) :
    let P := (d : ℝ)^(L-1)
    ((∀ u v, dist G u v ≤ L) ∧ ∃ u v, dist G u v = L) ∧
    strictSwap G ∧
    (∃ S : V → Finset V, graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
      ∀ α, 8 * P / d ≤ α → α ≤ 5 / 6 * P → strictNE S α) ∧
    (∀ S : V → Finset V, graph S = G → ∀ α, 0 ≤ α →
      (Fintype.card V : ℝ) * (L * ((Fintype.card V : ℝ) - (1 + 2 / (d : ℝ)) * P))
        ≤ social S α) := by
  intro P
  have hd' : (40 : ℝ) ≤ d := by exact_mod_cast hd
  have hL' : 0 < L := by omega
  have hP : 0 < P := pow_pos (by linarith : 0 < (d : ℝ)) _
  have hs := savings_le hc hdeg hd (L-1)
  have hB (z : V) : ((ball G L z).card : ℝ) ≤ (1+2/40)*P := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ L by omega)] using ball_le hc hdeg hd (L-1) z
  refine ⟨⟨hdiam, diameter_from_private hc hn hP hpr⟩, ?_, ?_, ?_⟩
  · apply strictSwap_of_overlap hc hL' hdiam hd' hP hpr hs
    intro v z hne
    exact (hO v z hne).trans (mul_le_mul_of_nonneg_right (overlap_fraction hn hp hr) hP.le)
  · obtain ⟨S, he, hv, hu, hpay⟩ :=
      payerProfile G L ρ P hc hirr hsym hp hr hn hL' hP hB hO
    refine ⟨S, he, hv, hu, ?_⟩
    intro α lo hi
    refine strictNE_of_payers hc hL' hdiam hd' hP hpr hs he hv hu ?_ lo hi
    intro u z _ hno
    simpa only [div_mul_eq_mul_div] using hpay u z hno
  · intro S he α hα
    exact social_lower hα he (ball_size_sharp hc hdeg (by omega : 2 ≤ d) hL')

end NCG

