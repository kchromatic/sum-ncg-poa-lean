import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NCG.Counts
import NCG.TransferWalk
import NCG.TransferNumerics

/-!
# Exact walk endpoints, private targets and the sharper metric bounds

Lemma 3.2 and Lemma 5.1. The identities apply to symmetric relations with
possible loops. The distance function belongs to the graph after erasing loops.
The input to the cardinality argument is the exact count in Lemma 4.5.
-/

open Finset
open scoped Classical

namespace NCG.Transfer

variable {V : Type} [Fintype V] {R : V → V → Prop} {k q : ℕ}

/-- The set Nᵢ(v) of endpoints of walks of exactly i steps, including stays
whenever the relation has a loop. At i = T this is Wᵥ. -/
noncomputable def endpoints (R : V → V → Prop) (i : ℕ) (v : V) : Finset V :=
  univ.filter (steps R i v)

@[simp] theorem mem_endpoints {u x : V} {i : ℕ} :
    x ∈ endpoints R i u ↔ steps R i u x := by simp [endpoints]

/-- Lemma 3.2, first identity in (11). The parameter of ball is an
exclusive cutoff, so T+1 represents radius T. -/
theorem ball_eq_endpoints (hs : ∀ a b, R a b → R b a) (hc : conn (eraseLoops R))
    {u : V} (hu : 0 < (nbr R u).card) (T : ℕ) :
    ball (eraseLoops R) (T+1) u = endpoints R T u ∪ endpoints R (T-1) u := by
  ext x
  simp only [ball, mem_filter, mem_univ, true_and, mem_union, mem_endpoints]
  constructor
  · intro hm
    obtain ⟨y, hy⟩ := card_pos.mp hu
    have h := (mem_filter.mp hy).2
    rcases pad h (hs _ _ h) (Nat.le_of_lt_succ hm)
        (restore_loops (dist_steps hc u x)) with hx | ⟨s, rfl, hx⟩
    · exact .inl hx
    · exact .inr hx
  · rintro (hx | hx)
    · obtain ⟨m, hm, hm'⟩ := drop_loops hx
      exact Nat.lt_succ_of_le ((dist_le hm').trans hm)
    · obtain ⟨m, hm, hm'⟩ := drop_loops hx
      exact Nat.lt_succ_of_le ((dist_le hm').trans (hm.trans (Nat.sub_le _ _)))

/-- The shorter exact-length endpoints occur in every candidate class. -/
theorem shorter_in_every_class (hs : ∀ a b, R a b → R b a)
    {u w : V} (hw : R u w) {T : ℕ} (ht : 1 ≤ T) :
    endpoints R (T-1) u ⊆ endpoints R T w := by
  intro x hx
  rw [mem_endpoints, ← Nat.sub_add_cancel ht, steps]
  exact ⟨u, hs _ _ hw, mem_endpoints.mp hx⟩

/-- Lemma 3.2, second identity in (11). The set filtered by exclusive
is Cᵤᵥ. A stay is a competing first step but never a genuine game edge. -/
theorem private_eq_exclusive (hs : ∀ a b, R a b → R b a)
    (hc : conn (eraseLoops R)) {u v : V} (huv : eraseLoops R u v)
    (hu : 2 ≤ (nbr R u).card) (T : ℕ) :
    priv (eraseLoops R) (T+1) u v =
      (univ.filter (exclusive R T u v)) \ endpoints R T u := by
  ext x
  simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_endpoints]
  constructor
  · intro hx
    obtain ⟨he, hfirst⟩ := (mem_filter.mp hx).2
    have hlong : ¬ steps R T u x := by
      intro hw
      obtain ⟨m, hm, hm'⟩ := drop_loops hw
      have := dist_le hm'
      omega
    refine ⟨⟨?_, ?_⟩, hlong⟩
    · have hp := dist_steps hc u x
      rw [he, steps] at hp
      obtain ⟨y, hy, hx'⟩ := hp
      have hy' := hfirst y hy (Nat.lt_succ_of_le (dist_le hx'))
      exact hy' ▸ restore_loops hx'
    · intro w hw hw'
      have hne : u ≠ w := fun e => hlong (e.symm ▸ hw')
      obtain ⟨m, hm, hm'⟩ := drop_loops hw'
      exact hfirst w ⟨hw, hne⟩ (Nat.lt_succ_of_le ((dist_le hm').trans hm))
  · rintro ⟨he, hnot⟩
    exact exclusive_private hs hc huv.1 hu he hnot

/-- The four walk properties and the exact first-step count. This formulation
does not assume a lower bound on the number of flags or the action of any
automorphism group. -/
structure ExactWalkData (R : V → V → Prop) (k q : ℕ) : Prop where
  symm : ∀ a b, R a b → R b a
  degree : ∀ u, (nbr R u).card = (q+1)^k
  cover : ∀ u x, steps R (2*k) u x
  overlap : ∀ v z, v ≠ z →
    (univ.filter (fun x => steps R (2*k-1) v x ∧ steps R (2*k-1) z x)).card * (q+1) ≤
    k*(2*k-1)*((q+1)^k)^(2*k-1)
  exactCount : ∀ u v, R u v →
    Nat.card {x // exclusive R (2*k-1) u v x} = q^(k*(2*k-1))

/-- A direct use of the first identity. A ball adds at most one class
of walks of length T−1 to Wᵥ. -/
theorem ball_inter_sharp (hk : 2 ≤ k) (h : ExactWalkData R k q) (hc : conn (eraseLoops R))
    (hd : 2 ≤ (q+1)^k) (v z : V) :
    (ball (eraseLoops R) (2*k) v ∩ ball (eraseLoops R) (2*k) z).card ≤
      (univ.filter (fun x => steps R (2*k-1) v x ∧ steps R (2*k-1) z x)).card +
      2*((q+1)^k)^(2*k-1-1) := by
  let T := 2*k-1
  let W := univ.filter (fun x => steps R T v x ∧ steps R T z x)
  let G := eraseLoops R
  let S := endpoints R (T-1)
  have he (u) : ball G (2*k) u = endpoints R T u ∪ S u := by
    have Hb := ball_eq_endpoints h.symm hc (u := u) (by rw [h.degree]; omega) T
    rw [show T+1 = 2*k by unfold T; omega] at Hb
    exact Hb
  have sub : ball G (2*k) v ∩ ball G (2*k) z ⊆ W ∪ (S v ∪ S z) := by
    rw [he v, he z]
    intro x hx
    obtain ⟨hv, hz⟩ := mem_inter.mp hx
    rcases mem_union.mp hv with h1 | h1
    · rcases mem_union.mp hz with h2 | h2
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_univ _, mem_endpoints.mp h1, mem_endpoints.mp h2⟩)
      · exact mem_union_right _ (mem_union_right _ h2)
    · exact mem_union_right _ (mem_union_left _ h1)
  have hb (u : V) : (S u).card ≤ ((q+1)^k)^(T-1) :=
    card_steps_le (G := R) (fun y => (h.degree y).le) _ _
  refine le_trans (card_le_card sub) (le_trans (card_union_le _ _) (Nat.add_le_add_left ?_ _))
  rw [two_mul]
  exact le_trans (card_union_le _ _) (Nat.add_le_add (hb v) (hb z))

/-- Summing the disjoint sets Cᵤᵥ over all d possible first steps gives
a lower bound on the number of vertices. -/
theorem order_from_exclusive {T m : ℕ} (u : V)
    (he : ∀ v, R u v → Nat.card {x // exclusive R T u v x} = m) :
    (nbr R u).card * m ≤ Fintype.card V := by
  let C := fun v => univ.filter (exclusive R T u v)
  have hd : (nbr R u : Set V).PairwiseDisjoint C := by
    intro v _ w hw hne
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact hne ((mem_filter.mp hx).2.2 w (mem_filter.mp hw).2 (mem_filter.mp hy).2.1).symm
  have hc (v) (hv : v ∈ nbr R u) : (C v).card = m := by
    have := he v (mem_filter.mp hv).2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  have h := card_le_univ ((nbr R u).biUnion C)
  rw [card_biUnion hd, sum_congr rfl hc, sum_const, smul_eq_mul] at h
  exact h

/-- Lemma 5.1 before numerical specialization. The integer lower bound is
obtained by adding up the disjoint exclusive sets for a single source. -/
theorem sharpBounds [Nonempty V] (hk : 2 ≤ k) (hq : 2 ≤ q) (h : ExactWalkData R k q) :
    let G := eraseLoops R
    let d := (q+1)^k
    let P := (d:ℝ)^(2*k-1)
    let η := 2*(k:ℝ)^2/q
    q^(2*k^2) ≤ Fintype.card V ∧ Fintype.card V ≤ d^(2*k) ∧
    (1-η) * (d:ℝ)^(2*k) ≤ (Fintype.card V:ℝ) ∧
    (∀ u v, G u v → (1-2*η)*P ≤ ((priv G (2*k) u v).card : ℝ)) ∧
    (∀ v z, v ≠ z → ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
      (η + 2/d)*P) := by
  intro G d P η
  have hd : 2 ≤ d := hq.trans (Numeric.degree_ge_q hk q)
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hqp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ht : 2*k-1+1 = 2*k := by omega
  have hc : conn G := by
    intro u v
    obtain ⟨m, _, hm⟩ := drop_loops (h.cover u v)
    exact ⟨m, hm⟩
  let W := fun v z => (univ.filter (fun x => steps R (2*k-1) v x ∧ steps R (2*k-1) z x)).card
  have hw (v z : V) (hne : v ≠ z) : (W v z:ℝ) ≤ η*P := by
    unfold η P
    rw [div_mul_eq_mul_div, le_div_iff₀ hqp]
    have hn' : W v z * q ≤ 2*k^2*d^(2*k-1) := Numeric.overlap_nat (h.overlap _ _ hne)
    exact_mod_cast hn'
  let E := q^(k*(2*k-1))
  have hbase : q^(2*k^2) ≤ d * E := by
    have hexp : 2*k^2 = k + k*(2*k-1) := by
      calc
        _ = k*(1 + (2*k-1)) := by rw [show 1+(2*k-1)=2*k by omega]; ring
        _ = _ := by ring
    rw [hexp,pow_add]
    exact Nat.mul_le_mul_right E (Nat.pow_le_pow_left (Nat.le_succ q) k)
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have htotal : d * E ≤ Fintype.card V := by
    have hh := order_from_exclusive u₀ (h.exactCount u₀)
    rw [h.degree] at hh
    exact hh
  have hn := hbase.trans htotal
  have hu : Fintype.card V ≤ d^(2*k) := by
    have := card_steps_le (G := R) (fun x => (h.degree x).le) (2*k) u₀
    simpa [h.cover] using this
  -- Apply Bernoulli to dE ≥ q^(2k²), then cancel d.
  have hex : (1-η)*P ≤ (E:ℝ) := by
    have ha := Numeric.order_lower (by omega : 0 < q) hbase
    rw [Nat.cast_mul] at ha
    apply (mul_le_mul_iff_right₀ hp).mp
    have hpow : (d:ℝ)^(2*k) = (d:ℝ)*P := by unfold P; rw [← pow_succ', ht]
    calc
      _ = (1-η)*(d:ℝ)^(2*k) := by rw [hpow]; ring
      _ ≤ _ := ha
  refine ⟨hn, hu, Numeric.order_lower (by omega) hn, ?_, ?_⟩
  · intro u v huv
    have hcover : E ≤ (priv G (2*k) u v).card + W v u := by
      have hh := private_eq_exclusive h.symm hc huv (by rw [h.degree]; exact hd) (2*k-1)
      rw [ht] at hh
      unfold E G
      rw [hh, ← h.exactCount u v huv.1, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro x hx
      by_cases hux : steps R (2*k-1) u x
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1, hux⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, mt mem_endpoints.mp hux⟩)
    have hcover' : (E:ℝ) ≤ ((priv G (2*k) u v).card:ℝ) + (W v u:ℝ) := by
      exact_mod_cast hcover
    linarith only [hcover', hex, hw v u huv.2.symm]
  · intro v z hne
    have hi : ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
        (W v z : ℝ) + 2*(d:ℝ)^(2*k-1-1) := by
      exact_mod_cast (show (ball G (2*k) v ∩ ball G (2*k) z).card ≤
        W v z + 2*d^(2*k-1-1) from ball_inter_sharp hk h hc hd v z)
    refine hi.trans ?_
    have hP : P = (d:ℝ)^(2*k-1-1)*d := by
      rw [← pow_succ, show 2*k-1-1+1 = 2*k-1 by omega]
    rw [add_mul]
    refine add_le_add (hw _ _ hne) ?_
    rw [hP]
    exact le_of_eq (by field_simp)

/-- A convenient specialization for the existing folded relation interface.
Only nonemptiness is read from the previous order estimate. -/
theorem sharpFirstStepsAndBalls (hk : 2 ≤ k) (hq : 2 ≤ q) (h : Geometry R k q)
    (hexact : ∀ u v, R u v →
      Nat.card {x // exclusive R (2*k-1) u v x} = q^(k*(2*k-1))) :
    let G := eraseLoops R
    let d := (q+1)^k
    let P := (d:ℝ)^(2*k-1)
    let η := 2*(k:ℝ)^2/q
    q^(2*k^2) ≤ Fintype.card V ∧ Fintype.card V ≤ d^(2*k) ∧
    (1-η) * (d:ℝ)^(2*k) ≤ (Fintype.card V:ℝ) ∧
    (∀ u v, G u v → (1-2*η)*P ≤ ((priv G (2*k) u v).card : ℝ)) ∧
    (∀ v z, v ≠ z → ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
      (η + 2/d)*P) := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp
    ((pow_pos (show 0 < q by omega) _).trans_le h.size)
  exact sharpBounds hk hq ⟨h.symm, h.degree, h.cover, h.overlap, hexact⟩

/-- The fifth-root estimate in Section 5.1. The coding condition has
slack even at the smallest admissible field size. -/
theorem log_bound_sharp {n : ℕ} (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q)
    (hn : 0 < n) (hu : n ≤ ((q+1)^k)^(2*k)) :
    200 * (3*(k:ℝ)^2/q) * Real.log n ≤ 3600/4096 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hq' : (2:ℝ)^15 * (k:ℝ)^5 ≤ q := by exact_mod_cast hq
  have hq40 := (Numeric.scale hk hq).1
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqp : (0:ℝ) < q := lt_of_lt_of_le zero_lt_one h1
  let x := (q:ℝ)^((5:ℝ)⁻¹)
  have hx : 0 < x := by unfold x; positivity
  have hxq : x^5 = q := by
    simpa using Real.rpow_inv_natCast_pow hqp.le (by decide : (5:ℕ) ≠ 0)
  have hkx : 8*(k:ℝ) ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) hx.le (by decide : (5:ℕ) ≠ 0)).mp
    rw [hxq]
    rw [mul_pow, show (8:ℝ)^5 = 2^15 by norm_num]
    exact hq'
  have hlog : Real.log ((q:ℝ)+1) ≤ 3*x := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < x/2)
    rw [Real.log_div hx.ne' (by norm_num)] at hh
    calc
      _ ≤ Real.log (2*(q:ℝ)) := Real.log_le_log (by positivity) (by linarith only [h1])
      _ = Real.log 2 + 5*Real.log x := by
        rw [Real.log_mul (by norm_num) hqp.ne', ← hxq, Real.log_pow]
        norm_num
      _ ≤ _ := by linarith only [hh,h2,hkx,hk']
  have hu' : (n:ℝ) ≤ (((q:ℝ)+1)^k) ^ (2*k) := by exact_mod_cast hu
  have hn' := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast hn) hu'
  rw [Real.log_pow, Real.log_pow] at hn'
  push_cast at hn'
  have hratio : (k:ℝ)/x ≤ 1/8 := (div_le_iff₀ hx).mpr (by linarith only [hkx])
  calc
    _ ≤ 200 * (3*(k:ℝ)^2/q) * (2*k * (k*Real.log ((q:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    _ = 1200*(k:ℝ)^4*Real.log ((q:ℝ)+1)/q := by ring
    _ ≤ 1200*(k:ℝ)^4*(3*x)/q := by gcongr
    _ = 3600*((k:ℝ)/x)^4 := by rw [← hxq]; field_simp; ring
    _ ≤ 3600*((1:ℝ)/8)^4 := by gcongr
    _ = 3600/4096 := by norm_num


/-- At the field-size threshold the sharper bounds imply the estimates used
by the equilibrium argument. -/
theorem estimates_of_walk_data [Nonempty V] (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q)
    (h : ExactWalkData R k q) : Estimates (eraseLoops R) k q := by
  obtain ⟨hq40, hfrac⟩ := Numeric.scale hk hq
  have hqp : 0 < q := by omega
  have hdq := Numeric.degree_ge_q hk q
  obtain ⟨hl, hu, hn, hp', hb⟩ := sharpBounds hk (by omega) h
  have hp := lt_of_lt_of_le (pow_pos hqp _) hl
  have hc : conn (eraseLoops R) := by
    intro x y
    obtain ⟨m, _, hm⟩ := drop_loops (h.cover x y)
    exact ⟨m, hm⟩
  refine ⟨hc, ?_, hu, ?_, hq40.trans hdq, (log_bound_sharp hk hq hp hu).trans (by norm_num), ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨m, hm, hy⟩ := drop_loops (h.cover x y)
    exact (dist_le hy).trans hm
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hn
    rw [mul_div_assoc]
    linarith only [hfrac]
  · rw [mul_div_assoc]
    linarith only [hfrac]
  · intro u v huv
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hp' u v huv)
    rw [mul_div_assoc]
    linarith only [hfrac]
  · intro v z hvz
    refine le_trans (hb v z hvz) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hq' : (0:ℝ) < q := by exact_mod_cast hqp
    have hdiv : (2:ℝ)/((↑((q+1)^k : ℕ) : ℝ)) ≤ 2/q :=
      div_le_div_of_nonneg_left (by norm_num) hq' (by exact_mod_cast hdq)
    have hk2 : (2:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show 2 ≤ k^2 by nlinarith)
    have hdiv' := div_le_div_of_nonneg_right hk2 hq'.le
    rw [mul_div_assoc, mul_div_assoc]
    linarith only [hdiv,hdiv']

/-- The same numerical specialization using the full geometry interface. -/
theorem sharpEstimates (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q) (h : Geometry R k q)
    (hexact : ∀ u v, R u v →
      Nat.card {x // exclusive R (2*k-1) u v x} = q^(k*(2*k-1))) :
    Estimates (eraseLoops R) k q := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp
    ((pow_pos (show 0 < q from (by omega : 0 < 40).trans_le (Numeric.scale hk hq).1) _).trans_le
      h.size)
  exact estimates_of_walk_data hk hq ⟨h.symm, h.degree, h.cover, h.overlap, hexact⟩

end NCG.Transfer
