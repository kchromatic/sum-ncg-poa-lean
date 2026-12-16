import NCG.DeviationsSuff
import NCG.DeviationsBridge
import NCG.PayerAlgorithm
import Mathlib.Data.Finset.SymmDiff

/-!
# Quantitative deviation bound

We use the shortest-path accounting lemma for arbitrary changes of incident
edges. Only the player who deviates has to pass the repair test. New
purchases include duplicates, which cost money but create no new routes.
The last step counts a fraction of a hop per unrepaired private target.
-/

namespace NCG
open Finset
open scoped Classical symmDiff

/-! ## Valuing a lost target -/

/-- The pricing inequality for an arbitrary credit `p` per dropped edge.
Here `t` purchases are dropped, `s` are made, and only `a ≤ s` of those
create new neighbours. `Δ` is the change in distance cost. -/
theorem fractional_credit {t s a Δ P d α p : ℝ}
    (hP : 0 < P) (hα : 0 ≤ α) (lo : 8 * P / d ≤ α)
    (hp : 0 ≤ p) (hcap : p ≤ 15 / 16 * P)
    (ha : 0 ≤ a) (has : a ≤ s)
    (haccount : max 0 (t * (15 / 16 * P) - a * (5 / 8 * P)) ≤ Δ + a * (2 * P / d)) :
    t * (p - α) + s * (3 / 4 * α - 2 / 3 * p) ≤ α * (s - t) + Δ := by
  let w := p / (15 / 16 * P)
  have hw : 0 ≤ w := by unfold w; positivity
  have hw1 : w ≤ 1 := (div_le_one (by positivity : 0 < 15 / 16 * P)).mpr hcap
  have he : w * (15 / 16 * P) = p := div_mul_cancel₀ _ (by positivity)
  let x := t * (15 / 16 * P) - a * (5 / 8 * P)
  have hcredit : w * x ≤ max 0 x :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 x) hw).trans
      (mul_le_of_le_one_left (le_max_left 0 x) hw1)
  have hchar : w * x = t * p - 2 / 3 * a * p := by
    unfold x
    rw [← he]
    ring
  rw [hchar] at hcredit
  have hl : 2 * P / d ≤ α / 4 := by
    rw [show 8 * P / d = 4 * (2 * P / d) by ring] at lo
    linarith only [lo]
  have hsav := (mul_le_mul_of_nonneg_left hl ha).trans
    (mul_le_mul_of_nonneg_right has (by positivity))
  linarith only [hcredit.trans haccount, hsav, mul_le_mul_of_nonneg_right has hp]

variable {V : Type} [Fintype V] {G : V → V → Prop} {L d : ℕ}
    {S : V → Finset V} {u : V} {T : Finset V} {α p : ℝ}

/-- The repair test at a single player. The intersection counts the union
of private targets over *all* purchases by this player. -/
def RepairTest (G : V → V → Prop) (L d : ℕ) (S : V → Finset V) (u : V) : Prop :=
  ∀ z, u ≠ z → ¬G u z →
    (((S u).biUnion (priv G L u) ∩ ball G L z).card : ℝ) ≤ 5 / 8 * (d : ℝ)^(L-1)

/-- The general price inequality for every connected replacement. The
cardinality of `T \ S u` includes purchases of links already paid for by
the opposite endpoint. -/
theorem prices_of_payers
    (hc : conn G) (hL : 0 < L) (hdiam : ∀ a b, dist G a b ≤ L)
    (hdeg : ∀ x, (nbr G x).card ≤ d) (hd : 40 ≤ d)
    (hpr : ∀ a b, G a b → 15 / 16 * (d : ℝ)^(L-1) ≤ ((priv G L a b).card : ℝ))
    (he : graph S = G) (hv : valid S) (huniq : ∀ a b, b ∈ S a → a ∉ S b)
    (hpay : RepairTest G L d S u)
    (lo : 8 * (d : ℝ)^(L-1) / d ≤ α)
    (hp : 0 ≤ p) (hcap : p ≤ 15 / 16 * (d : ℝ)^(L-1))
    (hT : u ∉ T) (hc' : conn (graph (Function.update S u T))) :
    ((S u \ T).card : ℝ) * (p - α) + ((T \ S u).card : ℝ) * (3 / 4 * α - 2 / 3 * p) ≤
      cost (Function.update S u T) α u - cost S α u := by
  let P := (d : ℝ)^(L-1)
  have hdpos : 0 < d := by omega
  have hP : 0 < P := by unfold P; positivity
  have hα : 0 ≤ α := le_trans (by positivity) lo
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
    apply le_trans _ (hpay z hne hno)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hxd, hxb⟩ := mem_inter.mp hx
    obtain ⟨v, hD, hxv⟩ := mem_biUnion.mp hxd
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨v, (mem_sdiff.mp hD).1, hxv⟩, hxb⟩
  have hsub : A ⊆ T \ S u := by
    intro z hz
    obtain ⟨hzt, hno⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzt, fun h => hno ?_⟩
    rw [← he]
    exact Or.inl h
  have ha := incident_change_account hc hc' hL hdiam hpr (savings_le hc hdeg hd (L-1))
    hsame hdrop hadd hrep
  have has : (A.card : ℝ) ≤ (T \ S u).card := by exact_mod_cast card_le_card hsub
  have hh := fractional_credit hP hα lo hp hcap (by positivity) has ha
  have hn : (T \ S u).card + (S u).card = D.card + T.card := by
    unfold D
    rw [card_sdiff_add_card, card_sdiff_add_card, union_comm]
  have hnr : ((T \ S u).card : ℝ) + (S u).card = (D.card : ℝ) + T.card := by
    exact_mod_cast hn
  have hcst : α * (((T \ S u).card : ℝ) - D.card) = α * T.card - α * (S u).card := by
    rw [← mul_sub]
    congr 1
    linarith only [hnr]
  rw [hcst] at hh
  unfold cost
  rw [he, Function.update_self]
  change (D.card : ℝ) * (p - α) + ((T \ S u).card : ℝ) * (3 / 4 * α - 2 / 3 * p) ≤
    α * T.card + sigma H u - (α * (S u).card + sigma G u)
  linarith only [hh]

/-- Equating the two coefficients gives the margin `α/20` per changed
purchase. This real-cost statement requires connectedness after the move. -/
theorem margin_connected
    (hc : conn G) (hL : 0 < L) (hdiam : ∀ a b, dist G a b ≤ L)
    (hdeg : ∀ x, (nbr G x).card ≤ d) (hd : 40 ≤ d)
    (hpr : ∀ a b, G a b → 15 / 16 * (d : ℝ)^(L-1) ≤ ((priv G L a b).card : ℝ))
    (he : graph S = G) (hv : valid S) (huniq : ∀ a b, b ∈ S a → a ∉ S b)
    (hpay : RepairTest G L d S u)
    (lo : 8 * (d : ℝ)^(L-1) / d ≤ α) (hi : α ≤ 5 / 6 * (d : ℝ)^(L-1))
    (hT : u ∉ T) (hc' : conn (graph (Function.update S u T))) :
    α / 20 * ((T ∆ S u).card : ℝ) ≤ cost (Function.update S u T) α u - cost S α u := by
  have hα : 0 ≤ α := le_trans (by positivity) lo
  have hcap : 21 / 20 * α ≤ 15 / 16 * (d : ℝ)^(L-1) := by linarith only [hα, hi]
  have h := prices_of_payers hc hL hdiam hdeg hd hpr he hv huniq hpay lo
    (by positivity) hcap hT hc'
  have hdis : Disjoint (T \ S u) (S u \ T) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hdis, Nat.cast_add]
  linarith only [h]

/-- Equation (9) with Mathlib extended distances. The inequality includes
unchanged purchases, duplicate purchases, and disconnected replacements. -/
theorem margin_of_payers
    (hc : conn G) (hL : 0 < L) (hdiam : ∀ a b, dist G a b ≤ L)
    (hdeg : ∀ x, (nbr G x).card ≤ d) (hd : 40 ≤ d)
    (hpr : ∀ a b, G a b → 15 / 16 * (d : ℝ)^(L-1) ≤ ((priv G L a b).card : ℝ))
    (he : graph S = G) (hv : valid S) (huniq : ∀ a b, b ∈ S a → a ∉ S b)
    (hpay : RepairTest G L d S u)
    (lo : 8 * (d : ℝ)^(L-1) / d ≤ α) (hi : α ≤ 5 / 6 * (d : ℝ)^(L-1))
    (hT : u ∉ T) :
    MathlibGame.playerCost S α u + ENNReal.ofReal (α / 20 * ((T ∆ S u).card : ℝ)) ≤
      MathlibGame.playerCost (Function.update S u T) α u := by
  have hα : 0 ≤ α := le_trans (by positivity) lo
  have hvalid := MathlibGame.valid_update hv hT
  by_cases hc' : conn (graph (Function.update S u T))
  · have hh := margin_connected hc hL hdiam hdeg hd hpr he hv huniq hpay lo hi hT hc'
    have hnonneg : 0 ≤ cost S α u := by unfold cost sigma; positivity
    rw [MathlibGame.playerCost_eq hv (he.symm ▸ hc) hα,
        MathlibGame.playerCost_eq hvalid hc' hα,
        ← ENNReal.ofReal_add hnonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hh])
  · rw [MathlibGame.playerCost_infinite hvalid hc']
    exact le_top

/-- All prices in the closed interval, all players, and all legal purchases. -/
def UniformMargin (S : V → Finset V) (L d : ℕ) : Prop :=
  let P := (d : ℝ)^(L-1)
  ∀ α : ℝ, 8 * P / d ≤ α → α ≤ 5 / 6 * P → ∀ u (T : Finset V), u ∉ T →
    MathlibGame.playerCost S α u + ENNReal.ofReal (α / 20 * ((T ∆ S u).card : ℝ)) ≤
      MathlibGame.playerCost (Function.update S u T) α u

/-- The sum used in choosing the payers is exactly the union count because
private rows for distinct first steps are disjoint. -/
theorem repairTest_of_sum (hc : conn G) (hL : 0 < L)
    (hpay : ∀ z, ¬G u z →
      (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5 * (d : ℝ)^(L-1) / 8) :
    RepairTest G L d S u := by
  intro z _ hno
  have hdis : (S u : Set V).PairwiseDisjoint (fun v => priv G L u v ∩ ball G L z) :=
    (priv_disjoint hc hL u (S u)).mono fun _ => inter_subset_left
  rw [biUnion_inter, card_biUnion hdis, Nat.cast_sum, div_mul_eq_mul_div]
  exact hpay z hno

theorem uniformMargin_of_payers
    (hc : conn G) (hL : 0 < L) (hdiam : ∀ a b, dist G a b ≤ L)
    (hdeg : ∀ x, (nbr G x).card ≤ d) (hd : 40 ≤ d)
    (hpr : ∀ a b, G a b → 15 / 16 * (d : ℝ)^(L-1) ≤ ((priv G L a b).card : ℝ))
    (he : graph S = G) (hv : valid S) (huniq : ∀ a b, b ∈ S a → a ∉ S b)
    (hpay : ∀ u z, ¬G u z →
      (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5 * (d : ℝ)^(L-1) / 8) :
    UniformMargin S L d := by
  intro α lo hi u T hT
  exact margin_of_payers hc hL hdiam hdeg hd hpr he hv huniq
    (repairTest_of_sum hc hL (hpay u)) lo hi hT

/-- The output of a balanced payer assignment, before prices are chosen. -/
def BalancedTest (G : V → V → Prop) (L d : ℕ) (S : V → Finset V) : Prop :=
  graph S = G ∧ valid S ∧ (∀ u v, v ∈ S u → u ∉ S v) ∧
  (∀ u, (nbr G u).card ≤ 2*(S u).card+1 ∧ 2*(S u).card ≤ (nbr G u).card+1) ∧
  ∀ u z, ¬G u z →
    (∑ v ∈ S u, ((priv G L u v ∩ ball G L z).card : ℝ)) ≤ 5 * (d : ℝ)^(L-1) / 8

/-- For distinct strategies the symmetric difference is nonempty. Hence the
quantitative inequality directly implies strict equilibrium. -/
theorem UniformMargin.strictNE (h : UniformMargin S L d)
    (hv : valid S) (hc : conn (graph S)) (hd : 0 < d)
    (lo : 8 * (d : ℝ)^(L-1) / d ≤ α) (hi : α ≤ 5 / 6 * (d : ℝ)^(L-1)) :
    NCG.strictNE S α := by
  have hα : 0 < α := lt_of_lt_of_le (by positivity) lo
  refine ⟨hv, hc, ?_⟩
  intro u T hT hne hc'
  have hcst := h α lo hi u T hT
  have hn : 0 < (T ∆ S u).card := card_pos.mpr (Finset.symmDiff_nonempty.mpr hne)
  have hgain : 0 < α / 20 * ((T ∆ S u).card : ℝ) := by positivity
  have hnonneg : 0 ≤ cost S α u := by unfold cost sigma; positivity
  have hnonneg' : 0 ≤ cost (Function.update S u T) α u := by unfold cost sigma; positivity
  rw [MathlibGame.playerCost_eq hv hc hα.le,
    MathlibGame.playerCost_eq (MathlibGame.valid_update hv hT) hc' hα.le,
    ← ENNReal.ofReal_add hnonneg hgain.le, ENNReal.ofReal_le_ofReal_iff hnonneg'] at hcst
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hgain) hcst

/-- The sufficient conditions with a specified choice of balanced payers.
This formulation accepts any procedure that supplies the test and balance. -/
theorem sufficientWithMargin_of_balanced
    (hn : 2 ≤ Fintype.card V) (hc : conn G)
    (hdeg : ∀ u, (nbr G u).card ≤ d) (hd : 40 ≤ d)
    (hL : 2 ≤ L) (hdiam : ∀ u v, dist G u v ≤ L)
    (hpr : ∀ u v, G u v → 15 / 16 * (d : ℝ)^(L-1) ≤ ((priv G L u v).card : ℝ))
    (hO : ∀ v z, v ≠ z →
      ((ball G L v ∩ ball G L z).card : ℝ) ≤ 5 / 8 * (d : ℝ)^(L-1))
    (hb : BalancedTest G L d S) :
    let P := (d : ℝ)^(L-1)
    ((∀ u v, dist G u v ≤ L) ∧ ∃ u v, dist G u v = L) ∧
    strictSwap G ∧ UniformMargin S L d ∧
    (∀ α, 8 * P / d ≤ α → α ≤ 5 / 6 * P → strictNE S α) ∧
    (∀ S' : V → Finset V, graph S' = G → ∀ α, 0 ≤ α →
      (Fintype.card V : ℝ) * (L * ((Fintype.card V : ℝ) - (1 + 2 / (d : ℝ)) * P))
        ≤ social S' α) := by
  intro P
  have hdpos : 0 < d := by omega
  have hP : 0 < P := by unfold P; positivity
  have hL' : 0 < L := by omega
  obtain ⟨he,hv,ho,_,hp⟩ := hb
  have hm := uniformMargin_of_payers hc hL' hdiam hdeg hd hpr he hv ho hp
  refine ⟨⟨hdiam, diameter_from_private hc hn hP hpr⟩, ?_, hm, ?_, ?_⟩
  · exact strictSwap_of_overlap hc hL' hdiam (by exact_mod_cast hd : (40 : ℝ) ≤ d)
      hP hpr (savings_le hc hdeg hd (L-1)) hO
  · exact fun _ => hm.strictNE hv (he.symm ▸ hc) hdpos
  · exact fun _ he' _ hα => social_lower hα he' (ball_size_sharp hc hdeg (by omega) hL')

/-- Proposition 2.2 with balanced purchases, the full margin and strict
equilibrium for the very same assignment over the entire interval. -/
theorem sufficientWithMargin (G : V → V → Prop) (L d : ℕ) (ρ : ℝ)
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
    (∃ S : V → Finset V, BalancedTest G L d S ∧ UniformMargin S L d ∧
      ∀ α, 8 * P / d ≤ α → α ≤ 5 / 6 * P → strictNE S α) ∧
    (∀ S : V → Finset V, graph S = G → ∀ α, 0 ≤ α →
      (Fintype.card V : ℝ) * (L * ((Fintype.card V : ℝ) - (1 + 2 / (d : ℝ)) * P))
        ≤ social S α) := by
  intro P
  have hdpos : 0 < d := by omega
  have hP : 0 < P := by unfold P; positivity
  have hB (z : V) : ((ball G L z).card : ℝ) ≤ (1+2/40)*P := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ L by omega)] using ball_le hc hdeg hd (L-1) z
  have hlog : (1:ℝ)/2 ≤ Real.log (Fintype.card V) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn))
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hr' : ρ ≤ 5 / 8 := by
    linarith only [mul_le_mul_of_nonneg_left hlog hp.le, hr]
  obtain ⟨S,hb⟩ := Deterministic.exists_assigned G L ρ P hc hirr hsym hp hr hn (by omega) hP hB hO
  obtain ⟨hD,hS,hm,hne,hw⟩ := sufficientWithMargin_of_balanced hn hc hdeg hd hL hdiam hpr
    (fun v z hne => (hO v z hne).trans (mul_le_mul_of_nonneg_right hr' hP.le))
    (show BalancedTest G L d S from hb)
  exact ⟨hD,hS,⟨S,hb,hm,hne⟩,hw⟩

end NCG
