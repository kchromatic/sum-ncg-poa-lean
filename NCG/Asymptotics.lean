import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Numerical consequences of the finite construction.  The argument is deliberately
independent of how the graphs are represented.  A single instance of `Good k n a b r d`
must witness the entire price interval [a,b] with the same profile.
-/

open Filter Asymptotics
open scoped Topology
noncomputable section

namespace NCG

abbrev IntervalClaim := ℕ → ℕ → ℝ → ℝ → ℝ → ℕ → Prop

/-- All the quantitative data used from Theorems 1.1 and 1.4. -/
def AsymptoticInput (Good : IntervalClaim) : Prop :=
  ∀ k q : ℕ, 2 ≤ k → IsPrimePow q → 2^15*k^5 ≤ q →
    let d : ℕ := (q+1)^k
    let P : ℕ := d^(2*k-1)
    ∃ n : ℕ, q^(2*k^2) ≤ n ∧ n ≤ d^(2*k) ∧
      Good k n (8*(P:ℝ)/d) (5/6*(P:ℝ)) (k*(1-3/(d:ℝ))) d

namespace SumAsymptotics

/-- The order chosen in Corollary 1.2. -/
def qSeq (k : ℕ) : ℕ := 2 ^ Nat.clog 2 (2^15*k^5)
def dSeq (k : ℕ) : ℕ := (qSeq k+1)^k
def pSeq (k : ℕ) : ℕ := dSeq k ^ (2*k-1)
def lower (k : ℕ) : ℝ := 8*(pSeq k:ℝ)/dSeq k
def upper (k : ℕ) : ℝ := 5/6*(pSeq k:ℝ)
def relativeError (k : ℕ) : ℝ := 3/(dSeq k:ℝ)

/-- The chosen power of two is minimal even among powers with exponent zero. -/
theorem qSeq_minimal (k : ℕ) :
    2^15*k^5 ≤ qSeq k ∧ ∀ m : ℕ, 2^15*k^5 ≤ 2^m → qSeq k ≤ 2^m := by
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) _, fun m hm => ?_⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_le_of_le_pow hm)

private theorem qSeq_bounds {k : ℕ} (hk : 2 ≤ k) :
    IsPrimePow (qSeq k) ∧ 2^15*k^5 ≤ qSeq k ∧ qSeq k < 2^16*k^5 := by
  have hk5 : k ≤ k^5 := le_self_pow₀ (by omega) (by decide)
  have ht : 1 < 2^15*k^5 := by omega
  have hc := Nat.clog_pos (by decide : 1 < 2) ht
  refine ⟨Nat.prime_two.isPrimePow.pow hc.ne', (qSeq_minimal k).1, ?_⟩
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) ht
  calc
    qSeq k = 2^(Nat.clog 2 (2^15*k^5)-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hc]; rfl
    _ < 2^15*k^5 * 2 := Nat.mul_lt_mul_of_pos_right h (by decide)
    _ = 2^16*k^5 := by ring

private theorem k_le_q {k q : ℕ} (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q) :
    k ≤ q ∧ 40 ≤ q ∧ 4*k^2 ≤ q := by
  have h1 : k ≤ k^2 := le_self_pow₀ (by omega) (by decide)
  have h2 : k^2 ≤ k^5 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

private theorem q_le_n {k q n : ℕ} (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q)
    (hn : q^(2*k^2) ≤ n) : q ≤ n := by
  have := (k_le_q hk hq).1
  exact (le_self_pow₀ (by omega : 1 ≤ q) (by positivity : 2*k^2 ≠ 0)).trans hn

private theorem q_le_d {k q : ℕ} (hk : 2 ≤ k) : q ≤ (q+1)^k :=
  (Nat.le_succ q).trans (le_self_pow₀ (by omega) (by omega))

/-- The count bounds in the finite theorem alone suffice to compare n and d^(2k).
We lose a factor of two, harmless throughout the asymptotic arguments. -/
private theorem size_two {k q n : ℕ} (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q)
    (hn : q^(2*k^2) ≤ n) : (((q+1)^k : ℕ) : ℝ)^(2*k) ≤ 2*(n:ℝ) := by
  have hq40 := (k_le_q hk hq).2.1
  have hq4 : 4*(k:ℝ)^2 ≤ q := by exact_mod_cast (k_le_q hk hq).2.2
  have hqp : 0 < (q:ℝ) := by positivity
  have hq1 : (1:ℝ) ≤ q + 1 := by simp
  have ht : (1:ℝ)/2 ≤ ((q:ℝ)/(q+1))^(2*k^2) := by
    have h := one_add_mul_le_pow (a := -(1/((q:ℝ)+1)))
      (by have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hq1; norm_num at this ⊢; linarith) (2*k^2)
    rw [show (1:ℝ) + -(1/((q:ℝ)+1)) = q/(q+1:ℝ) by field_simp; ring] at h
    apply le_trans _ h
    push_cast
    field_simp
    linarith
  rw [div_pow] at ht
  have hl : (q:ℝ)^(2*k^2) ≤ n := by exact_mod_cast hn
  have hg := (le_div_iff₀ (by positivity : 0 < ((q:ℝ)+1)^(2*k^2))).1 ht
  push_cast
  rw [← pow_mul, show k*(2*k) = 2*k^2 by ring]
  linarith

/-- Simultaneous quantitative bounds, uniform in the price. -/
private theorem price_estimates {k q n d : ℕ} {a : ℝ}
    (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q)
    (hd : d = (q+1)^k) (hn : q^(2*k^2) ≤ n) (hu : n ≤ d^(2*k))
    (ha : 8*(↑(d^(2*k-1):ℕ):ℝ)/d ≤ a) (hb : a ≤ 5/6*(↑(d^(2*k-1):ℕ):ℝ)) :
    0 ≤ a/n ∧ a/n ≤ 2/(d:ℝ) ∧
    1-1/(k:ℝ) ≤ Real.log a / Real.log n ∧ Real.log a / Real.log n ≤ 1 := by
  have hqn := q_le_n hk hq hn
  have hqd : q ≤ d := hd.symm ▸ q_le_d hk
  have hq40 := (k_le_q hk hq).2.1
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hd1 : (1:ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hkp : (0:ℝ) < k := by positivity
  have hdp : (0:ℝ) < d := by linarith
  have hnp : (0:ℝ) < n := by linarith
  push_cast at ha hb
  have hsmall : a/n ≤ 2/(d:ℝ) := by
    rw [div_le_div_iff₀ hnp hdp]
    calc
      a*d ≤ (d:ℝ)^(2*k-1)*d := by
        have hP : (0:ℝ) ≤ (d:ℝ)^(2*k-1) := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) hdp.le
      _ = (d:ℝ)^(2*k) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ 2*n := hd.symm ▸ size_two hk hq hn
  have hlow : (d:ℝ)^(2*k-2) ≤ a := by
    apply le_trans _ ha
    rw [le_div_iff₀ hdp, ← pow_succ, show 2*k-2+1 = 2*k-1 by omega]
    linarith [show (0:ℝ) ≤ (d:ℝ)^(2*k-1) by positivity]
  have hap : 0 < a := lt_of_lt_of_le (by positivity) hlow
  have hlogn := Real.log_pos hn1
  refine ⟨by positivity, hsmall, ?_, ?_⟩
  · have hlogA := Real.log_le_log (by positivity) hlow
    have hlogN := Real.log_le_log hnp (show (n:ℝ) ≤ (d:ℝ)^(2*k) by exact_mod_cast hu)
    rw [Real.log_pow, Nat.cast_sub (by omega)] at hlogA
    rw [Real.log_pow] at hlogN
    push_cast at hlogA hlogN
    rw [le_div_iff₀ hlogn]
    have h1 : (0:ℝ) ≤ 1-1/(k:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by exact_mod_cast (by omega : 1 ≤ k)) |>.trans (by norm_num))
    refine (mul_le_mul_of_nonneg_left hlogN h1).trans (le_trans ?_ hlogA)
    apply le_of_eq
    field_simp
  · rw [div_le_iff₀ hlogn, one_mul]
    apply Real.log_le_log hap
    have h2 : 2/(d:ℝ) ≤ 1 := by
      rw [div_le_iff₀ hdp, one_mul]
      exact_mod_cast (by omega : 2 ≤ d)
    simpa using (div_le_iff₀ hnp).1 (hsmall.trans h2)

/-- Explicit constants give the asserted asymptotic diameter scale. -/
private theorem scale_estimates {k n : ℕ} (hk : 2 ≤ k) (hklog : 1 ≤ Real.log k)
    (hn : (qSeq k)^(2*k^2) ≤ n) (hu : n ≤ (dSeq k)^(2*k)) :
    let s := Real.sqrt (Real.log n / Real.log (Real.log n))
    (k:ℝ) ≤ 3*s ∧ s ≤ 7*k := by
  obtain ⟨_, hq, huq⟩ := qSeq_bounds hk
  have hqk := (k_le_q hk hq).1
  have hkn := hqk.trans (q_le_n hk hq hn)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hl : 2*(k:ℝ)^2*Real.log k ≤ Real.log n := by
    have h : k^(2*k^2) ≤ n := (Nat.pow_le_pow_left hqk _).trans hn
    have hh := Real.log_le_log (by positivity) (show (k:ℝ)^(2*k^2) ≤ n by exact_mod_cast h)
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hu' : Real.log n ≤ 42*(k:ℝ)^2*Real.log k := by
    have hc : qSeq k+1 ≤ k^21 := calc
      _ ≤ 2^16*k^5 := huq
      _ ≤ k^16*k^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
      _ = k^21 := by ring
    have hm : n ≤ k^(42*k^2) := calc
      _ ≤ dSeq k^(2*k) := hu
      _ ≤ ((k^21)^k)^(2*k) := by
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hc _) _
      _ = k^(42*k^2) := by rw [← pow_mul, ← pow_mul]; ring_nf
    have hh := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (show (n:ℝ) ≤ (k:ℝ)^(42*k^2) by exact_mod_cast hm)
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hLn : (k:ℝ) ≤ Real.log n := by
    apply le_trans _ hl
    nlinarith [mul_le_mul_of_nonneg_left hklog (sq_nonneg (k:ℝ))]
  have hLogL := Real.log_le_log hkp hLn
  have hLogLp : 0 < Real.log (Real.log n) := by linarith
  have hLogU : Real.log (Real.log n) ≤ 9 * Real.log k := by
    have h6 : (42:ℝ) ≤ (k:ℝ)^6 :=
      (show (42:ℝ) ≤ 2^6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk2 _)
    have h9 : Real.log n ≤ (k:ℝ)^9 := calc
      _ ≤ 42 * (k:ℝ)^2 * Real.log k := hu'
      _ ≤ (k:ℝ)^6 * (k:ℝ)^2 * k := by
        have hle : Real.log k ≤ k := by linarith [Real.log_le_sub_one_of_pos hkp]
        have hlog0 : 0 ≤ Real.log k := by linarith
        gcongr
      _ = (k:ℝ)^9 := by ring
    have := Real.log_le_log (hkp.trans_le hLn) h9
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  dsimp only
  constructor
  · rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hLogLp]
    have := mul_le_mul_of_nonneg_left hLogU (sq_nonneg (k:ℝ))
    linarith [mul_nonneg (sq_nonneg (k:ℝ)) (by linarith : 0 ≤ Real.log k)]
  · rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hLogLp]
    have := mul_le_mul_of_nonneg_left hLogL (sq_nonneg (k:ℝ))
    linarith [mul_nonneg (sq_nonneg (k:ℝ)) (by linarith : 0 ≤ Real.log k)]

theorem dSeq_tendsto : Tendsto (fun k => (dSeq k:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  exact_mod_cast ((k_le_q hk (qSeq_minimal k).1).1.trans (q_le_d hk))

theorem error_tendsto : Tendsto relativeError atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop dSeq_tendsto

theorem interval_nonempty {k : ℕ} (hk : 2 ≤ k) :
    0 < lower k ∧ lower k ≤ upper k := by
  have hd : 40 ≤ dSeq k := (k_le_q hk (qSeq_minimal k).1).2.1.trans (q_le_d hk)
  have hP : 0 < pSeq k := by unfold pSeq; positivity
  have hd' : (40:ℝ) ≤ dSeq k := by exact_mod_cast hd
  refine ⟨by unfold lower; positivity, ?_⟩
  unfold lower upper
  rw [div_le_iff₀ (by positivity : 0 < (dSeq k:ℝ))]
  linarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) (pSeq k)),
    Nat.cast_nonneg (α := ℝ) (pSeq k)]

private theorem theta_scale {n : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ k → (qSeq k)^(2*k^2) ≤ n k ∧ n k ≤ dSeq k^(2*k)) :
    (fun k : ℕ => (k:ℝ)) =Θ[atTop]
      (fun k => Real.sqrt (Real.log (n k) / Real.log (Real.log (n k)))) := by
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · apply isBigO_iff.mpr
    refine ⟨3, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 1)] with k hk hl
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (scale_estimates hk hl (hn k hk).1 (hn k hk).2).1
  · apply isBigO_iff.mpr
    refine ⟨7, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 1)] with k hk hl
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (scale_estimates hk hl (hn k hk).1 (hn k hk).2).2

private theorem uniform_prices {n : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ k → (qSeq k)^(2*k^2) ≤ n k ∧ n k ≤ dSeq k^(2*k))
    (a : ℕ → ℝ) (ha : ∀ᶠ k in atTop, lower k ≤ a k ∧ a k ≤ upper k) :
    Tendsto (fun k => a k / (n k:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun k => Real.log (a k) / Real.log (n k)) atTop (𝓝 1) := by
  have h : ∀ᶠ k in atTop,
      0 ≤ a k/(n k:ℝ) ∧ a k/(n k:ℝ) ≤ 2/(dSeq k:ℝ) ∧
      1-1/(k:ℝ) ≤ Real.log (a k)/Real.log (n k) ∧ Real.log (a k)/Real.log (n k) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2, ha] with k hk hab
    exact price_estimates hk (qSeq_minimal k).1 rfl (hn k hk).1 (hn k hk).2 hab.1 hab.2
  have htop : Tendsto (fun k => 2/(dSeq k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop dSeq_tendsto
  have hbot : Tendsto (fun k : ℕ => 1-1/(k:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  exact ⟨tendsto_const_nhds.squeeze' htop (h.mono fun _ hk => hk.1) (h.mono fun _ hk => hk.2.1),
    hbot.squeeze' tendsto_const_nhds (h.mono fun _ hk => hk.2.2.1) (h.mono fun _ hk => hk.2.2.2)⟩

end SumAsymptotics
open SumAsymptotics

/-- Corollary 1.2. The same profile serves an entire interval at each index.
The limits hold for every choice of prices eventually in those intervals. -/
theorem asymptoticSeries {Good : IntervalClaim} (H : AsymptoticInput Good) :
    ∃ n : ℕ → ℕ,
      (∀ k, 2 ≤ k →
        (qSeq k)^(2*k^2) ≤ n k ∧ n k ≤ dSeq k^(2*k) ∧
        0 < lower k ∧ lower k ≤ upper k ∧
        Good k (n k) (lower k) (upper k) (k*(1-relativeError k)) (dSeq k)) ∧
      Tendsto n atTop atTop ∧
      Tendsto relativeError atTop (𝓝 0) ∧
      ((fun k : ℕ => (k:ℝ)) =Θ[atTop]
        (fun k => Real.sqrt (Real.log (n k) / Real.log (Real.log (n k))))) ∧
      (∀ a : ℕ → ℝ, (∀ᶠ k in atTop, lower k ≤ a k ∧ a k ≤ upper k) →
        Tendsto (fun k => a k / (n k:ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k => Real.log (a k) / Real.log (n k)) atTop (𝓝 1)) := by
  have h : ∀ k : ℕ, ∃ n : ℕ, 2 ≤ k →
      (qSeq k)^(2*k^2) ≤ n ∧ n ≤ dSeq k^(2*k) ∧
      Good k n (lower k) (upper k) (k*(1-relativeError k)) (dSeq k) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨n, hn⟩ := H k (qSeq k) hk (qSeq_bounds hk).1 (qSeq_minimal k).1
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose n hn using h
  have hh : ∀ k, 2 ≤ k → (qSeq k)^(2*k^2) ≤ n k ∧ n k ≤ dSeq k^(2*k) :=
    fun k hk => ⟨(hn k hk).1, (hn k hk).2.1⟩
  refine ⟨n, fun k hk => ⟨(hh k hk).1, (hh k hk).2, (interval_nonempty hk).1,
    (interval_nonempty hk).2, (hn k hk).2.2⟩, ?_, error_tendsto, theta_scale hh, uniform_prices hh⟩
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  exact (k_le_q hk (qSeq_minimal k).1).1.trans (q_le_n hk (qSeq_minimal k).1 (hh k hk).1)

/-- Arbitrarily large ratios are witnessed at arbitrarily large population sizes. -/
theorem unboundedPriceOfAnarchy {Good : IntervalClaim} (H : AsymptoticInput Good) :
    ∀ r : ℝ, ∃ᶠ n : ℕ in atTop,
      ∃ k lo hi R d, Good k n lo hi R d ∧ 0 < lo ∧ lo ≤ hi ∧ r < R := by
  obtain ⟨n, hn, ht, he, _⟩ := asymptoticSeries H
  intro r
  rw [frequently_atTop]
  intro B
  have hc : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hB, hR, hE⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((ht.eventually (eventually_ge_atTop B)).and ((hc.eventually (eventually_gt_atTop (2*r))).and
      (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))))).exists
  obtain ⟨_, _, hl, hu, hg⟩ := hn k hk
  refine ⟨n k, hB, k, _, _, _, _, hg, hl, hu, ?_⟩
  change 2*r < (k:ℝ) at hR
  change relativeError k < 1/2 at hE
  nlinarith [mul_le_mul_of_nonneg_left hE.le (Nat.cast_nonneg (α := ℝ) k)]

namespace SumAsymptotics

/-- Handles in particular the case when 1/e is integral. -/
private theorem exponent_size {e : ℝ} (he : 0 < e) (he' : e < 1/2) :
    let k := ⌈1/e⌉₊ - 1
    2 ≤ k ∧ 0 < 2-2*(k:ℝ)*e ∧ 0 < 2*(k:ℝ)*e-1 := by
  let k := ⌈1/e⌉₊ - 1
  have hr : 2 < 1/e := (lt_div_iff₀ he).mpr (by linarith)
  have hc := Nat.le_ceil (1/e)
  have h2 : (2:ℕ) < ⌈1/e⌉₊ := by exact_mod_cast hr.trans_le hc
  have hk : 2 ≤ k := by unfold k; omega
  have hcast : (k:ℝ) = (⌈1/e⌉₊:ℝ)-1 := by
    unfold k
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlt : (k:ℝ) < 1/e := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/e)]
  have hue : 1/e < 2*(k:ℝ) := by
    linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  exact ⟨hk, by linarith [(lt_div_iff₀ he).mp hlt], by linarith [(div_lt_iff₀ he).mp hue]⟩

/-- Logarithmic comparison with both endpoints of the interval. -/
private theorem fixed_interval {k q n d : ℕ} {e : ℝ}
    (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q) (he : 0 < e) (he' : e < 1/2)
    (hd : d = (q+1)^k) (hn : q^(2*k^2) ≤ n) (hu : n ≤ d^(2*k))
    (hl : Real.log 8 + Real.log 2 ≤ (2-2*(k:ℝ)*e)*Real.log d)
    (hh : -Real.log (5/6) ≤ (2*(k:ℝ)*e-1)*Real.log d) :
    8*(↑(d^(2*k-1):ℕ):ℝ)/d ≤ (n:ℝ)^(1-e) ∧
    (n:ℝ)^(1-e) ≤ 5/6*(↑(d^(2*k-1):ℕ):ℝ) := by
  have hqn := q_le_n hk hq hn
  have hqd : q ≤ d := hd.symm ▸ q_le_d hk
  have hq40 := (k_le_q hk hq).2.1
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n : (d:ℝ)^(2*k) ≤ 2*(n:ℝ) := hd.symm ▸ size_two hk hq hn
  have hpow : 0 < (d:ℝ)^(2*k-1) := by positivity
  have hlow := Real.log_le_log (by positivity) h2n
  have hhigh := Real.log_le_log hnp (show (n:ℝ) ≤ (d:ℝ)^(2*k) by exact_mod_cast hu)
  rw [Real.log_pow, Real.log_mul (by norm_num) hnp.ne'] at hlow
  rw [Real.log_pow] at hhigh
  push_cast at hlow hhigh ⊢
  have hm : 0 ≤ 1-e := by linarith
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hnp _),
      Real.log_rpow hnp, Real.log_div (by positivity) hdp.ne',
      Real.log_mul (by norm_num) hpow.ne', Real.log_pow, Nat.cast_sub (by omega)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlow hm,
      mul_nonneg he.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hnp _) (by positivity),
      Real.log_rpow hnp, Real.log_mul (by norm_num) hpow.ne', Real.log_pow,
      Nat.cast_sub (by omega)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hhigh hm]

private theorem qSeq_tendsto : Tendsto qSeq atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (k_le_q hk (qSeq_minimal k).1).1

end SumAsymptotics

/-- The fixed-exponent price enters the finite interval for every sufficiently
large field order and for every allowable size, including reciprocal exponents. -/
theorem fixedExponentEventually {e : ℝ} (he : 0 < e) (he' : e < 1/2)
    (r : ℝ) (hr : r < (⌈1/e⌉₊:ℝ)-1) :
    let k := ⌈1/e⌉₊-1
    ∀ᶠ q : ℕ in atTop,
      let d := (q+1)^k
      let P := d^(2*k-1)
      2^15*k^5 ≤ q ∧ ∀ n : ℕ, q^(2*k^2) ≤ n → n ≤ d^(2*k) →
        8*(P:ℝ)/d ≤ (n:ℝ)^(1-e) ∧ (n:ℝ)^(1-e) ≤ 5/6*(P:ℝ) ∧
        r < k*(1-3/(d:ℝ)) := by
  let k := ⌈1/e⌉₊-1
  obtain ⟨hk, hl, hh⟩ := exponent_size he he'
  change 2 ≤ k at hk
  have hr' : r < (k:ℝ) := by
    have hc : 1 ≤ ⌈1/e⌉₊ := by unfold k at hk; omega
    unfold k
    rwa [Nat.cast_sub hc, Nat.cast_one]
  let d : ℕ → ℕ := fun m => (m + 1)^k
  have htD : Tendsto (fun m => (d m:ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono ?_ (tendsto_id (α := ℕ)))
    exact fun m => q_le_d hk
  have htL : Tendsto (fun m => Real.log (d m)) atTop atTop := Real.tendsto_log_atTop.comp htD
  have hterr : Tendsto (fun m => 3/(d m:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop htD
  have htR : Tendsto (fun m => k*(1-3/(d m:ℝ))) atTop (𝓝 (k:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (k:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hterr)
  filter_upwards [eventually_ge_atTop (2^15*k^5),
    (htL.const_mul_atTop hl).eventually (eventually_ge_atTop (Real.log 8 + Real.log 2)),
    (htL.const_mul_atTop hh).eventually (eventually_ge_atTop (-Real.log (5/6))),
    htR.eventually (lt_mem_nhds hr')] with q hQ h1 h2 h3
  refine ⟨hQ, fun n hn hu => ?_⟩
  obtain ⟨ha, hb⟩ := fixed_interval hk hQ he he' rfl hn hu h1 h2
  exact ⟨ha, hb, h3⟩

/-- Corollary 1.3, in the strict-threshold formulation of a lower bound on
the limit superior. For every smaller target, a witness above the target
exists at arbitrarily large population sizes and at the exact price. -/
theorem fixedExponentFrequently {Good : IntervalClaim} (H : AsymptoticInput Good)
    {e : ℝ} (he : 0 < e) (he' : e < 1/2) :
    ∀ r : ℝ, r < (⌈1/e⌉₊:ℝ)-1 →
      ∃ᶠ n : ℕ in atTop, ∃ lo hi R d,
        Good (⌈1/e⌉₊-1) n lo hi R d ∧
        lo ≤ (n:ℝ)^(1-e) ∧ (n:ℝ)^(1-e) ≤ hi ∧ r < R := by
  intro r hr
  let k := ⌈1/e⌉₊-1
  have hk : 2 ≤ k := (exponent_size he he').1
  rw [frequently_atTop]
  intro B
  obtain ⟨m, hm, hB, hQ, hF⟩ := ((eventually_ge_atTop 2).and
    ((qSeq_tendsto.eventually (eventually_ge_atTop B)).and
      (qSeq_tendsto.eventually (fixedExponentEventually he he' r hr)))).exists
  obtain ⟨n, hn, hu, hg⟩ := H k (qSeq m) hk (qSeq_bounds hm).1 hQ
  exact ⟨n, hB.trans (q_le_n hk hQ hn), _, _, _, _, hg, hF n hn hu⟩

/-- Uniform in the price with the tolerance quantified before the price.
This holds for *every* sequence of sizes satisfying the finite theorem. -/
theorem pricesUniform {n : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ k → (qSeq k)^(2*k^2) ≤ n k ∧ n k ≤ dSeq k^(2*k))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ a : ℝ, lower k ≤ a → a ≤ upper k →
      |a/(n k:ℝ)| < δ ∧ |Real.log a/Real.log (n k)-1| < δ := by
  have hd : Tendsto (fun k => 2/(dSeq k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop dSeq_tendsto
  have ht := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  filter_upwards [eventually_ge_atTop 2, hd.eventually (gt_mem_nhds hδ),
    ht.eventually (gt_mem_nhds hδ)] with k hk h1 h2
  intro a ha hb
  obtain ⟨hl, hh, h3, h4⟩ :=
    price_estimates hk (qSeq_minimal k).1 rfl (hn k hk).1 (hn k hk).2 ha hb
  change 1/(k:ℝ) < δ at h2
  rw [abs_of_nonneg hl, abs_of_nonpos (sub_nonpos.mpr h4)]
  exact ⟨hh.trans_lt h1, by linarith⟩

/-- Explicit constants for the abstract and the last part of Theorem 1.4.
The population sizes are unbounded, and the same networks achieve the
diameter scale and the lower bound on the ratio over the entire interval. -/
theorem sharpScaleFrequently {Good : IntervalClaim} (H : AsymptoticInput Good) :
    ∃ᶠ n : ℕ in atTop,
      let s := Real.sqrt (Real.log n / Real.log (Real.log n))
      ∃ k lo hi R d, Good k n lo hi R d ∧ 0 < lo ∧ lo ≤ hi ∧
        s/14 ≤ R ∧ 2*s/7 ≤ 2*(k:ℝ) ∧ 2*(k:ℝ) ≤ 6*s := by
  obtain ⟨n, hn, ht, he, _⟩ := asymptoticSeries H
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 1),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k hk hL hE
  obtain ⟨h1, h2, hl, hu, hg⟩ := hn k hk
  obtain ⟨h3, h4⟩ := scale_estimates hk hL h1 h2
  change relativeError k < 1/2 at hE
  refine ⟨k, _, _, _, _, hg, hl, hu, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hE.le (Nat.cast_nonneg (α := ℝ) k)]
  · linarith
  · linarith

end NCG
