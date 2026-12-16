import NCG.Savings
import NCG.Geometry
import NCG.Results
import NCG.Deviations
import NCG.Star

/-! From the estimates on a folded graph to the strict profile
and its quantitative welfare bound. -/
namespace NCG
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G R : V → V → Prop} {k q : ℕ}

theorem social_lower {S : V → Finset V} {α : ℝ} (hα : 0 ≤ α) (he : graph S = G)
    {L : ℕ} {B : ℝ} (hb : ∀ u, ((ball G L u).card : ℝ) ≤ B) :
    (Fintype.card V : ℝ) * (L * ((Fintype.card V : ℝ) - B)) ≤ social S α := by
  have one (u : V) : L * ((Fintype.card V : ℝ) - B) ≤ cost S α u := by
    have h : (∑ x : V, (L:ℝ)) ≤ sigma G u + (ball G L u).card * (L:ℝ) := by
      calc
        _ ≤ ∑ x, ((dist G u x : ℝ) + if dist G u x < L then (L:ℝ) else 0) := by
          refine sum_le_sum fun x _ => ?_
          split
          · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
          · rw [add_zero]; exact_mod_cast le_of_not_gt (by assumption)
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          simp only [sigma, ball, sum_const, nsmul_eq_mul]
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    rw [cost, he]
    nlinarith [mul_le_mul_of_nonneg_right (hb u) (Nat.cast_nonneg (α := ℝ) L),
      mul_nonneg hα (Nat.cast_nonneg (α := ℝ) (S u).card)]
  simpa only [sum_const, nsmul_eq_mul, card_univ, social] using
    sum_le_sum (s := univ) (fun u _ => one u)

theorem erased_degree (hg : Geometry R k q) (u : V) :
    (nbr (eraseLoops R) u).card ≤ (q+1)^k := by
  rw [← hg.degree u]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩

/-- Margins for the whole interval and for the comparison with the star. -/
theorem margins {d : ℕ} (hk : 2 ≤ k) (hd : 40 ≤ d) :
    2 ≤ 8*((d:ℝ)^(2*k-1))/d ∧
    8*((d:ℝ)^(2*k-1))/d ≤ 5/6*((d:ℝ)^(2*k-1)) := by
  have hd' : (40:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have h : (d:ℝ) ≤ (d:ℝ)^(2*k-1) := le_self_pow₀ (by linarith) (by omega)
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hd' (show (0:ℝ) ≤ (d:ℝ)^(2*k-1) by positivity)]

theorem estimate_size (hk : 2 ≤ k) (h : Estimates G k q) :
    2 ≤ Fintype.card V ∧
    3/4 * ((((q+1)^k:ℕ) : ℝ)^(2*k-1) * ((q+1)^k:ℕ)) ≤ Fintype.card V := by
  have hd : (40:ℝ) ≤ ((q+1)^k:ℕ) := by exact_mod_cast h.large
  have hp : (1:ℝ) ≤ (((q+1)^k:ℕ):ℝ)^(2*k-1) := one_le_pow₀ (by linarith)
  have he := h.big
  rw [← Nat.sub_add_cancel (show 1 ≤ 2*k by omega), pow_succ] at he
  refine ⟨?_, he⟩
  have : (2:ℝ) ≤ Fintype.card V := by nlinarith
  exact_mod_cast this

private theorem ratio_calc {α n P d C : ℝ} (hd : 40 ≤ d) (hn : 2 ≤ n) (_hp : 0 < P)
    (hsize : 3/4*(P*d) ≤ n) (ha : 2 ≤ α) (hi : α ≤ 5/6*P)
    (hc : n*(2*(k:ℝ)*(n-(1+2/40)*P)) ≤ C) :
    (k:ℝ)*(1-3/d) ≤ C/((n-1)*(α+2*n-2)) := by
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hr : 0 ≤ 1-3/d := sub_nonneg.mpr (by rw [div_le_iff₀ hd0]; linarith)
  have ho : 0 < (n-1)*(α+2*n-2) := mul_pos (by linarith) (by linarith)
  rw [le_div_iff₀ ho]
  have hstar : (n-1)*(α+2*n-2) ≤ n*(P+2*n) := by
    gcongr <;> linarith
  have ht : (1-3/d)*(P+2*n) ≤ 2*(n-(1+2/40)*P) := by
    field_simp
    linarith
  calc
    _ ≤ k*(1-3/d)*(n*(P+2*n)) := mul_le_mul_of_nonneg_left hstar (mul_nonneg hk0 hr)
    _ = n*k*((1-3/d)*(P+2*n)) := by ring
    _ ≤ n*k*(2*(n-(1+2/40)*P)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = n*(2*k*(n-(1+2/40)*P)) := by ring
    _ ≤ _ := hc

theorem ball_for_game {d : ℕ} (hk : 2 ≤ k) (hc : conn G)
    (hd : ∀ u, (nbr G u).card ≤ d) (hd' : 40 ≤ d) (u : V) :
    ((ball G (2*k) u).card : ℝ) ≤ (1+2/40)*(d:ℝ)^(2*k-1) := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ 2*k by omega)] using
    ball_le hc hd hd' (2*k-1) u

theorem exact_diameter {d : ℕ} (hk : 2 ≤ k) (hc : conn G)
    (hd : ∀ u, (nbr G u).card ≤ d) (hd' : 40 ≤ d)
    (hn : 2 ≤ Fintype.card V) (hs : 3/4 * ((d:ℝ)^(2*k-1)*d) ≤ Fintype.card V)
    (hu : ∀ u v, dist G u v ≤ 2*k) :
    ∃ u v, dist G u v = 2*k := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  by_contra! h
  have he : ball G (2*k) u = univ := by
    ext x; simp [ball, lt_of_le_of_ne (hu u x) (h u x)]
  have hb := ball_for_game hk hc hd hd' u
  rw [he, card_univ] at hb
  have h40 : (40:ℝ) ≤ d := by exact_mod_cast hd'
  have : 0 < d := by omega
  nlinarith [show 0 < (d:ℝ)^(2*k-1) by positivity]

/-- One oriented profile, including a direct comparison with a verified optimum
at every price in the closed interval. -/
def ProfileResult (S : V → Finset V) (k d : ℕ) : Prop :=
  (∀ u, (nbr (graph S) u).card ≤ d) ∧
  ((∀ u v, dist (graph S) u v ≤ 2*k) ∧ ∃ u v, dist (graph S) u v = 2*k) ∧
  strictSwap (graph S) ∧
  ∀ α : ℝ, 8*(d:ℝ)^(2*k-1)/d ≤ α → α ≤ 5/6*(d:ℝ)^(2*k-1) →
    strictNE S α ∧ ∃ T : V → Finset V, valid T ∧ conn (graph T) ∧
      (∀ U : V → Finset V, valid U → conn (graph U) → social T α ≤ social U α) ∧
      0 < social T α ∧ (k:ℝ)*(1-3/(d:ℝ)) ≤ social S α / social T α

/-- The diameter, swap and welfare conclusions can be shared by different
proofs of equilibrium. The new construction supplies strictness via (9). -/
theorem profileResult_of_strict {S : V → Finset V} (hk : 2 ≤ k) (h : Estimates G k q)
    (hd : ∀ u, (nbr G u).card ≤ (q+1)^k)
    (he : graph S = G)
    (hstrict : ∀ α : ℝ, 8*((((q+1)^k:ℕ):ℝ)^(2*k-1))/((q+1)^k:ℕ) ≤ α →
        α ≤ 5/6*((((q+1)^k:ℕ):ℝ)^(2*k-1)) → strictNE S α) :
    ProfileResult S k ((q+1)^k) := by
  let d := (q+1)^k
  let P := (d:ℝ)^(2*k-1)
  have hc := h.connected
  have hd' : (40:ℝ) ≤ d := by exact_mod_cast h.large
  have hp : 0 < P := pow_pos (by linarith : 0 < (d:ℝ)) _
  have hL : 0 < 2*k := by omega
  obtain ⟨hn,hs⟩ := estimate_size hk h
  have hb := ball_for_game hk hc hd h.large
  have hsave := savings_le hc hd h.large (2*k-1)
  unfold ProfileResult
  rw [he]
  refine ⟨hd, ⟨h.diameter, exact_diameter hk hc hd h.large hn hs h.diameter⟩, ?_, ?_⟩
  · apply strictSwap_of_overlap hc hL h.diameter hd' hp h.private_lb hsave
    intro v z hvz
    exact (h.overlap v z hvz).trans (mul_le_mul_of_nonneg_right h.small hp.le)
  intro α lo hi
  have ha := (margins hk h.large).1.trans lo
  have hne := hstrict α lo hi
  obtain ⟨⟨T, ht, ht', htc⟩, hopt⟩ := starOptimal hn ha
  refine ⟨hne, T, ht, ht', ?_, ?_, ?_⟩
  · rw [htc]; exact hopt
  · rw [htc, starCost]
    have hn' : 2 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) (by linarith)
  · rw [htc, starCost]
    apply ratio_calc hd' (by exact_mod_cast hn) hp hs ha hi
    have hh := social_lower (by linarith : 0 ≤ α) he hb
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    exact hh

theorem profileResult {S : V → Finset V} (hk : 2 ≤ k) (h : Estimates G k q)
    (hd : ∀ u, (nbr G u).card ≤ (q+1)^k)
    (he : graph S = G) (hv : valid S) (ho : ∀ u v, v ∈ S u → u ∉ S v)
    (hpay : ∀ u z, ¬G u z →
      (∑ v ∈ S u, ((priv G (2*k) u v ∩ ball G (2*k) z).card : ℝ)) ≤
        5*((((q+1)^k:ℕ):ℝ)^(2*k-1))/8) :
    ProfileResult S k ((q+1)^k) := by
  let d := (q+1)^k
  let P := (d:ℝ)^(2*k-1)
  have hc := h.connected
  have hd' : (40:ℝ) ≤ d := by exact_mod_cast h.large
  have hp : 0 < P := pow_pos (by linarith : 0 < (d:ℝ)) _
  have hL : 0 < 2*k := by omega
  apply profileResult_of_strict hk h hd he
  intro α lo hi
  have hsave := savings_le hc hd h.large (2*k-1)
  exact strictNE_of_payers hc hL h.diameter hd' hp h.private_lb hsave he hv ho
    (by intro u z _ hz; rw [div_mul_eq_mul_div]; exact hpay u z hz) lo hi

/-- The equilibrium profile for any relation meeting the geometric conditions.
No geometric hypothesis is left in the final finite theorem. -/
theorem obtainProfile (hk : 2 ≤ k) (hq : 0 < q) (hg : Geometry R k q)
    (h : Estimates (eraseLoops R) k q) :
    ∃ S : V → Finset V, graph S = eraseLoops R ∧ ProfileResult S k ((q+1)^k) := by
  have hd := erased_degree hg
  have hs : ∀ x y, eraseLoops R x y → eraseLoops R y x :=
    fun x y hxy => ⟨hg.symm x y hxy.1, hxy.2.symm⟩
  have hk0 : 0 < k := by omega
  obtain ⟨S, he, hv, ho, hp⟩ := payerProfile (eraseLoops R) (2*k) (3*(k:ℝ)^2/q)
    ((((q+1)^k:ℕ):ℝ)^(2*k-1)) h.connected (fun _ hx => hx.2 rfl) hs
    (by positivity) h.sparse (estimate_size hk h).1 (by omega) (by positivity)
    (ball_for_game hk h.connected hd h.large) h.overlap
  exact ⟨S, he, profileResult hk h hd he hv ho hp⟩

end NCG
