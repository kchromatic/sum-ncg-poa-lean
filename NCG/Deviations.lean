import NCG.Buyers
import NCG.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Unilateral deviations in the SUM game

The accounting argument is stated for arbitrary changes to the edges incident
to one vertex. This also covers swaps in the game without buyers (including deletions).
The set of new neighbours excludes duplicate purchases, but we retain their
full contribution in the separate purchase count.
-/

open Finset
open scoped Classical
noncomputable section

namespace NCG

/-! ## The strict inequalities, including both endpoints of the price interval -/

private theorem nash_balance {s t P d α Δ c : ℝ}
    (hd : 40 ≤ d) (hP : 0 < P) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (lo : 8 * P / d ≤ α) (hi : α ≤ 5 / 6 * P)
    (ha : max 0 (t * (15 / 16 * P) - s * (5 / 8 * P)) ≤ Δ + s * (2 * P / d))
    (hcard : s - t ≤ c) (hchanged : s = 0 → t = 0 → 0 < c) :
    0 < α * c + Δ := by
  have hd' : 0 < d := by linarith
  have hp : 0 < 2 * P / d := by positivity
  rw [show 8 * P / d = 4 * (2 * P / d) by ring] at lo
  have hα : 0 < α := by linarith only [lo, hp]
  have hsave : 0 < α / 3 - 2 * P / d := by linarith only [lo, hp]
  have hc := mul_le_mul_of_nonneg_left hcard hα.le
  obtain ⟨hl, hr⟩ := max_le_iff.mp ha
  by_cases h : 3 * t ≤ 2 * s
  · rcases hs.eq_or_lt with hzero | hpos
    · have ht0 : t = 0 := by linarith only [h, ht, hzero]
      have hcg := mul_pos hα (hchanged hzero.symm ht0)
      rw [← hzero, zero_mul] at hl
      linarith only [hl, hcg]
    have h1 := mul_pos hpos hsave
    have h2 := mul_le_mul_of_nonneg_left h hα.le
    linarith only [h1, h2, hc, hl]
  · have h1 := mul_nonneg hs hsave.le
    have h2 : 0 < 5 / 16 * P - α / 3 := by linarith only [hi, hP]
    have h3 := mul_pos (sub_pos.mpr (not_le.mp h)) h2
    linarith only [h1, h3, hc, hr]

private theorem swap_balance {s P d Δ : ℝ}
    (hd : 40 ≤ d) (hP : 0 < P) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : max 0 (1 * (15 / 16 * P) - s * (5 / 8 * P)) ≤ Δ + s * (2 * P / d)) :
    0 < Δ := by
  have hd' : 0 < d := by linarith
  have hsav : 2 * P / d ≤ P / 20 := by
    rw [div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_left hd hP.le]
  have h1 := mul_le_mul_of_nonneg_left hsav hs
  have h2 := mul_le_mul_of_nonneg_right hs1 hP.le
  linarith only [(max_le_iff.mp ha).2, hP, h1, h2]

variable {V : Type}

/-- Count only targets that *cannot* be restored. All potentially restored
targets are charged to the union of the new balls, allowing overcount. -/
private theorem unrepaired_card {D A : Finset V} {f B : V → Finset V} {P : ℝ}
    (hdj : (D : Set V).PairwiseDisjoint f)
    (hpr : ∀ v ∈ D, 15 / 16 * P ≤ ((f v).card : ℝ))
    (hrep : ∀ z ∈ A, ((D.biUnion f ∩ B z).card : ℝ) ≤ 5 / 8 * P) :
    max 0 (D.card * (15 / 16 * P) - A.card * (5 / 8 * P)) ≤
      ((D.biUnion f \ A.biUnion B).card : ℝ) := by
  have hD : D.card * (15 / 16 * P) ≤ ((D.biUnion f).card : ℝ) := by
    rw [card_biUnion hdj, Nat.cast_sum]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hpr
  let R := fun z => D.biUnion f ∩ B z
  have hsub : D.biUnion f ∩ A.biUnion B ⊆ A.biUnion R := by
    intro x hx
    obtain ⟨hxd, hxa⟩ := mem_inter.mp hx
    obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hxa
    exact mem_biUnion.mpr ⟨z, hz, mem_inter.mpr ⟨hxd, hxz⟩⟩
  have hA : ((D.biUnion f ∩ A.biUnion B).card : ℝ) ≤ A.card * (5 / 8 * P) := by
    have hn : (D.biUnion f ∩ A.biUnion B).card ≤ ∑ z ∈ A, (R z).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hr : ((D.biUnion f ∩ A.biUnion B).card : ℝ) ≤ ∑ z ∈ A, ((R z).card : ℝ) := by
      exact_mod_cast hn
    exact hr.trans (by simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hrep)
  have he : ((D.biUnion f \ A.biUnion B).card : ℝ) +
      ((D.biUnion f ∩ A.biUnion B).card : ℝ) = ((D.biUnion f).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_inter (D.biUnion f) (A.biUnion B)
  exact max_le (by positivity) (by linarith only [hD, hA, he])


/-- Distinguish genuinely new neighbours from links for which the other
endpoint was already paying. The latter can only raise purchase cost. -/
private theorem purchase_counts {S T A : Finset V}
    (hsub : A ⊆ T \ S) (hneq : T ≠ S) :
    (A.card : ℝ) - (S \ T).card ≤ (T.card : ℝ) - S.card ∧
    ((A.card : ℝ) = 0 → ((S \ T).card : ℝ) = 0 → 0 < (T.card : ℝ) - S.card) := by
  constructor
  · have hc : A.card + S.card ≤ T.card + (S \ T).card := by
      have h := Nat.add_le_add_right (card_le_card hsub) S.card
      rwa [card_sdiff_add_card, union_comm, ← card_sdiff_add_card, add_comm (S \ T).card] at h
    have hc' : (A.card : ℝ) + S.card ≤ T.card + ((S \ T).card : ℝ) := by exact_mod_cast hc
    linarith
  · intro _ hD
    have he : S \ T = ∅ := card_eq_zero.mp (by exact_mod_cast hD)
    have hst : S ⊆ T := sdiff_eq_empty_iff_subset.mp he
    have hlt : S.card < T.card := card_lt_card ⟨hst, fun h => hneq (Subset.antisymm h hst)⟩
    exact sub_pos.mpr (by exact_mod_cast hlt)

/-- Intersections with potential replacement balls only need to be bounded
for the whole set of edges that could be dropped, never for individual deviations. -/
private theorem buyer_transfer {D S B : Finset V} {f : V → Finset V} {c : ℝ}
    (hsub : D ⊆ S)
    (hpay : ∑ v ∈ S, ((f v ∩ B).card : ℝ) ≤ c) :
    ((D.biUnion f ∩ B).card : ℝ) ≤ c := by
  have hsub' : D.biUnion f ∩ B ⊆ S.biUnion fun v => f v ∩ B := by
    intro x hx
    obtain ⟨hxd, hxb⟩ := mem_inter.mp hx
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hxd
    exact mem_biUnion.mpr ⟨v, hsub hv, mem_inter.mpr ⟨hxv, hxb⟩⟩
  have hn : (D.biUnion f ∩ B).card ≤ ∑ v ∈ S, (f v ∩ B).card :=
    (card_le_card hsub').trans card_biUnion_le
  exact le_trans (by exact_mod_cast hn) hpay


/-! ## Paths after a deviation -/

variable {G H : V → V → Prop} {u x : V} {L : ℕ} {d P : ℝ}

/-- If an edge of the altered graph between vertices other than the agent
is still an old edge, any walk shorter than the new distance from the agent
to its endpoint consists entirely of old edges. A visit to the agent would
leave a shorter walk to the endpoint. -/
private theorem short_suffix
    (hsame : ∀ a b, a ≠ u → b ≠ u → H a b → G a b)
    {n : ℕ} {z : V} (hp : steps H n z x) (hn : n < dist H u x) :
    steps G n z x := by
  induction n generalizing z with
  | zero => simpa only [steps] using hp
  | succ n ih =>
    have hz : z ≠ u := fun h => (Nat.not_le_of_lt hn) (dist_le (h ▸ hp))
    rw [steps] at hp ⊢
    obtain ⟨y, hzy, hyx⟩ := hp
    have hn' := Nat.lt_of_succ_lt hn
    have hy : y ≠ u := fun h => (Nat.not_le_of_lt hn') (dist_le (h ▸ hyx))
    exact ⟨y, hsame z y hz hy hzy, ih hyx hn'⟩

/-- Drop the first edge of any shortest new route. Its suffix is an old walk. -/
private theorem first_after_change
    (hc' : conn H) (hsame : ∀ a b, a ≠ u → b ≠ u → H a b → G a b)
    (hx : u ≠ x) :
    ∃ z, H u z ∧ dist G z x + 1 ≤ dist H u x := by
  have hp := dist_steps hc' u x
  cases hd : dist H u x with
  | zero =>
    rw [hd, steps] at hp
    exact (hx hp).elim
  | succ n =>
    rw [hd, steps] at hp
    obtain ⟨z, huz, hzx⟩ := hp
    have htail := short_suffix hsame hzx (by omega)
    exact ⟨z, huz, Nat.succ_le_succ (dist_le htail)⟩

variable [Fintype V] {D A : Finset V}

/-- A private target of a dropped edge not covered by a new ball gets at
least one hop farther away. -/
private theorem distance_loss (hc' : conn H) (hL : 0 < L)
    (hsame : ∀ a b, a ≠ u → b ≠ u → H a b → G a b)
    (hdrop : ∀ v ∈ D, ¬ H u v) (hadd : ∀ z, H u z → ¬ G u z → z ∈ A)
    (hx : x ∈ D.biUnion (priv G L u) \ A.biUnion (ball G L)) :
    dist G u x + 1 ≤ dist H u x := by
  obtain ⟨hd, ha⟩ := mem_sdiff.mp hx
  obtain ⟨v, hv, hprivate⟩ := mem_biUnion.mp hd
  obtain ⟨hdist, hfirst⟩ := (mem_filter.mp hprivate).2
  have hue : u ≠ x := by
    intro he
    rw [he, dist_self] at hdist
    omega
  by_contra! hbad
  obtain ⟨z, hz, hzdist⟩ := first_after_change hc' hsame hue
  have hzlt : dist G z x < L := by omega
  by_cases hold : G u z
  · have he := hfirst z hold hzlt
    exact hdrop v hv (he ▸ hz)
  · exact ha (mem_biUnion.mpr ⟨z, hadd z hz hold, mem_filter.mpr ⟨mem_univ _, hzlt⟩⟩)

omit [Fintype V] in
/-- The positive part of any saving is paid for by a new link. -/
private theorem distance_saving (hc : conn G) (hc' : conn H)
    (hdiam : ∀ a b, dist G a b ≤ L)
    (hsame : ∀ a b, a ≠ u → b ≠ u → H a b → G a b)
    (hadd : ∀ z, H u z → ¬ G u z → z ∈ A) (x : V) :
    (dist G u x : ℝ) ≤ dist H u x + ∑ z ∈ A, ((L - 1 - dist G z x : ℕ) : ℝ) := by
  by_cases h : dist G u x ≤ dist H u x
  · exact le_add_of_le_of_nonneg (by exact_mod_cast h) (by positivity)
  have hue : u ≠ x := by
    intro he
    rw [he, dist_self] at h
    omega
  obtain ⟨z, hz, hzdist⟩ := first_after_change hc' hsame hue
  have hzA : z ∈ A := by
    apply hadd z hz
    intro hold
    have hp : steps G (dist G z x + 1) u x := by
      rw [steps]
      exact ⟨z, hold, dist_steps hc z x⟩
    exact h ((dist_le hp).trans hzdist)
  have hsum : ((L - 1 - dist G z x : ℕ) : ℝ) ≤
      ∑ y ∈ A, ((L - 1 - dist G y x : ℕ) : ℝ) :=
    single_le_sum (f := fun y => ((L - 1 - dist G y x : ℕ) : ℝ)) (by intros; positivity) hzA
  have hnat : dist G u x ≤ dist H u x + (L - 1 - dist G z x) := by
    have := hdiam u x
    omega
  exact le_trans (by exact_mod_cast hnat) (add_le_add_right hsum _)


/-- Simultaneous accounting for all distances. The same edge may repair a
private target and also contribute to savings. Counting both is conservative. -/
theorem incident_change_account
    (hc : conn G) (hc' : conn H) (hL : 0 < L)
    (hdiam : ∀ a b, dist G a b ≤ L)
    (hpr : ∀ a b, G a b → 15 / 16 * P ≤ ((priv G L a b).card : ℝ))
    (hsave : ∀ z, (∑ x, ((L - 1 - dist G z x : ℕ) : ℝ)) ≤ 2 * P / d)
    (hsame : ∀ a b, a ≠ u → b ≠ u → H a b → G a b)
    (hdrop : ∀ v ∈ D, G u v ∧ ¬ H u v)
    (hadd : ∀ z, H u z → ¬ G u z → z ∈ A)
    (hrep : ∀ z ∈ A, ((D.biUnion (priv G L u) ∩ ball G L z).card : ℝ) ≤ 5 / 8 * P) :
    max 0 (D.card * (15 / 16 * P) - A.card * (5 / 8 * P)) ≤
      sigma H u - sigma G u + A.card * (2 * P / d) := by
  let U := D.biUnion (priv G L u) \ A.biUnion (ball G L)
  let f (z x : V) := ((L - 1 - dist G z x : ℕ) : ℝ)
  have hcU : max 0 (D.card * (15 / 16 * P) - A.card * (5 / 8 * P)) ≤ (U.card : ℝ) :=
    unrepaired_card (priv_disjoint hc hL u D)
      (fun v hv => hpr u v (hdrop v hv).1) hrep
  have hp (x : V) : (if x ∈ U then (1:ℝ) else 0) ≤
      (dist H u x : ℝ) - dist G u x + ∑ z ∈ A, f z x := by
    by_cases hx : x ∈ U
    · rw [if_pos hx]
      have h := distance_loss hc' hL hsame (fun v hv => (hdrop v hv).2) hadd hx
      have h' : (dist G u x : ℝ) + 1 ≤ dist H u x := by exact_mod_cast h
      have h0 : 0 ≤ ∑ z ∈ A, f z x := by unfold f; positivity
      linarith only [h', h0]
    · rw [if_neg hx]
      unfold f
      linarith only [distance_saving hc hc' hdiam hsame hadd x]
  have hsum := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, sum_add_distrib,
    sum_sub_distrib, sum_comm (s := univ) (t := A)] at hsum
  have hs : (∑ z ∈ A, ∑ x, f z x) ≤ A.card * (2 * P / d) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := A) (fun z _ => hsave z)
  exact hcU.trans (hsum.trans (add_le_add_right hs _))


/-- Proposition 2.2, strict Nash part. One profile serves the whole
closed price interval. The tests include arbitrary replacements, including
an empty set, buying an already-present edge and combinations thereof. -/
theorem strictNE_of_buyers {S : V → Finset V} {α : ℝ}
    (hc : conn G) (hL : 0 < L) (hdiam : ∀ a b, dist G a b ≤ L)
    (hd : 40 ≤ d) (hP : 0 < P)
    (hpr : ∀ a b, G a b → 15 / 16 * P ≤ ((priv G L a b).card : ℝ))
    (hsave : ∀ z, (∑ x, ((L - 1 - dist G z x : ℕ) : ℝ)) ≤ 2 * P / d)
    (he : graph S = G) (hv : valid S)
    (huniq : ∀ a b, b ∈ S a → a ∉ S b)
    (hpay : ∀ a z, a ≠ z → ¬G a z →
      (∑ v ∈ S a, ((priv G L a v ∩ ball G L z).card : ℝ)) ≤ 5 / 8 * P)
    (lo : 8 * P / d ≤ α) (hi : α ≤ 5 / 6 * P) :
    strictNE S α := by
  refine ⟨hv, he.symm ▸ hc, ?_⟩
  intro u T hT hneq hc'
  let H := graph (Function.update S u T)
  let D := S u \ T
  let A := T.filter (fun z => ¬G u z)
  have hsame (a b : V) (ha : a ≠ u) (hb : b ≠ u) : H a b → G a b := by
    rw [← he]
    simp only [H, graph, Function.update_of_ne ha, Function.update_of_ne hb, imp_self]
  have hdrop (v : V) (hvD : v ∈ D) : G u v ∧ ¬H u v := by
    obtain ⟨hbuy, hdel⟩ := mem_sdiff.mp hvD
    have hne : v ≠ u := fun h => hv u (h ▸ hbuy)
    constructor
    · rw [← he]
      exact Or.inl hbuy
    · simp [H, graph, Function.update_of_ne hne, hdel, huniq u v hbuy]
  have hadd (z : V) (hz : H u z) (hno : ¬G u z) : z ∈ A := by
    refine mem_filter.mpr ⟨?_, hno⟩
    rcases hz with hbuy | hother
    · simpa only [Function.update_self] using hbuy
    · by_cases h : z = u
      · subst z
        simpa only [Function.update_self] using hother
      · exfalso
        apply hno
        rw [← he]
        exact Or.inr (by simpa only [Function.update_of_ne h] using hother)
  have hrep (z : V) (hz : z ∈ A) :
      ((D.biUnion (priv G L u) ∩ ball G L z).card : ℝ) ≤ 5 / 8 * P := by
    obtain ⟨hzt, hno⟩ := mem_filter.mp hz
    have hne : u ≠ z := fun h => hT (h.symm ▸ hzt)
    exact buyer_transfer sdiff_subset (hpay u z hne hno)
  have hsub : A ⊆ T \ S u := by
    intro z hz
    obtain ⟨hzt, hno⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzt, fun h => hno ?_⟩
    rw [← he]
    exact Or.inl h
  have ha := incident_change_account hc hc' hL hdiam hpr hsave hsame hdrop hadd hrep
  obtain ⟨hcard, hchanged⟩ := purchase_counts hsub hneq
  have hb := nash_balance hd hP (by positivity) (by positivity) lo hi ha hcard hchanged
  unfold cost
  rw [he, Function.update_self]
  linarith only [hb]


/-- Proposition 2.2, strict swap part. If one edge is dropped, then its
private set lies in its endpoint's ball. Hence the ordinary two-ball
overlap estimate suffices, regardless of which endpoints buy the edges. -/
theorem strictSwap_of_overlap
    (hc : conn G) (hL : 0 < L) (hdiam : ∀ a b, dist G a b ≤ L)
    (hd : 40 ≤ d) (hP : 0 < P)
    (hpr : ∀ a b, G a b → 15 / 16 * P ≤ ((priv G L a b).card : ℝ))
    (hsave : ∀ z, (∑ x, ((L - 1 - dist G z x : ℕ) : ℝ)) ≤ 2 * P / d)
    (hov : ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ 5 / 8 * P) :
    strictSwap G := by
  refine ⟨hc, ?_⟩
  intro u v huv
  have one (H : V → V → Prop) (A : Finset V) (hc' : conn H)
      (hsame : ∀ a b, a ≠ u → b ≠ u → H a b → G a b)
      (hdel : ¬ H u v) (hadd : ∀ z, H u z → ¬ G u z → z ∈ A)
      (hnot : v ∉ A) (hn : A.card ≤ 1) : sigma G u < sigma H u := by
    have hdrop : ∀ w ∈ ({v} : Finset V), G u w ∧ ¬ H u w := by
      simpa using And.intro huv hdel
    have hrep (z : V) (hz : z ∈ A) :
        ((({v} : Finset V).biUnion (priv G L u) ∩ ball G L z).card : ℝ) ≤ 5 / 8 * P := by
      rw [singleton_biUnion]
      have hsub : priv G L u v ∩ ball G L z ⊆ ball G L v ∩ ball G L z := by
        intro x hx
        obtain ⟨hp, hb⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨(priv_first hc hL hp).2, hb⟩
      have hne : v ≠ z := fun e => hnot (e.symm ▸ hz)
      exact le_trans (by exact_mod_cast card_le_card hsub) (hov v z hne)
    have ha := incident_change_account hc hc' hL hdiam hpr hsave hsame hdrop hadd hrep
    rw [card_singleton, Nat.cast_one] at ha
    exact sub_pos.mp (swap_balance hd hP (by positivity) (by exact_mod_cast hn) ha)
  constructor
  · intro hc'
    apply one (delete G u v) ∅ hc'
    · exact fun _ _ _ _ h => h.1
    · exact fun h => h.2.1 ⟨rfl, rfl⟩
    · exact fun _ hz hnot => False.elim (hnot hz.1)
    · exact notMem_empty v
    · simp
  · intro z hzu hzv _ hc'
    apply one (swap G u v z) {z} hc'
    · intro a b ha hb h
      rcases h with h | h | h
      · exact h.1
      · exact (ha h.1).elim
      · exact (hb h.2).elim
    · intro h
      rcases h with h | h | h
      · exact h.2.1 ⟨rfl, rfl⟩
      · exact hzv h.2.symm
      · exact hzu h.1.symm
    · intro w hw hno
      rcases hw with h | h | h
      · exact (hno h.1).elim
      · exact mem_singleton.mpr h.2
      · exact (hzu h.1.symm).elim
    · exact fun h => hzv (mem_singleton.mp h).symm
    · exact (card_singleton _).le

end NCG
