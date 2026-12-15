import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Numerical inequalities for the logarithmic coding bound, near-Moore order
and the transfer from walk endpoints to metric balls.
-/

namespace NCG

namespace Numeric

variable {k q n : ℕ}

theorem order_lower (hq : 0 < q) (hn : q^(2*k^2) ≤ n) :
    (1 - 2*(k:ℝ)^2/q) * ((↑((q+1)^k : ℕ) : ℝ)^(2*k)) ≤ n := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < (q:ℝ)+1 := by positivity
  have hr : -1 ≤ (q : ℝ) / (q + 1) := by
    exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
  have bernoulli := one_add_mul_sub_le_pow hr (2*k^2)
  push_cast at bernoulli ⊢
  rw [← pow_mul, show k * (2*k) = 2*k^2 by ring]
  refine le_trans ?_ (show (q:ℝ)^(2*k^2) ≤ n by exact_mod_cast hn)
  apply (le_div_iff₀ (pow_pos hp' (2*k^2))).mp
  rw [← div_pow]
  refine le_trans ?_ bernoulli
  have h : 2*(k:ℝ)^2 / (q+1) ≤ 2*(k:ℝ)^2 / q :=
    div_le_div_of_nonneg_left (by positivity) hp (by linarith)
  calc
    _ ≤ 1 - 2*(k:ℝ)^2 / (q+1) := sub_le_sub_left h _
    _ = _ := by field_simp; ring

/-- A direct logarithmic estimate using log(r) ≤ r - 1 at the ratio between
the given q and its lower bound. -/
private theorem log_estimate {k q : ℝ} (hk : 2 ≤ k) (hq : 2^15 * k^5 ≤ q) :
    1200 * k^4 * Real.log (q+1) ≤ q := by
  have hk0 : 0 < k := by linarith
  have hq1 : 1 ≤ q := by
    have tmp : (2:ℝ)^15 * 1^5 ≤ 2^15*k^5 := by gcongr; linarith
    linarith
  have hq0 : 0 < q := by linarith
  let r := q / (2^15*k^5)
  have hr : 1 ≤ r := (le_div_iff₀ (by positivity)).mpr (by simpa using hq)
  have hr0 : 0 < r := by linarith
  have hqeq : q = 2^15 * k^5 * r := by unfold r; field_simp
  have hlog : Real.log (q+1) ≤ 13 * k * r := by
    calc
      _ ≤ Real.log (2*q) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log (2^16 * k^5 * r) := by
        congr 1
        calc
          _ = 2 * (2^15 * k^5 * r) := congrArg (2 * ·) hqeq
          _ = _ := by ring
      _ = 16 * Real.log 2 + 5 * Real.log k + Real.log r := by
        rw [Real.log_mul (by positivity) hr0.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        norm_num
      _ ≤ _ := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        have h2 := Real.log_le_sub_one_of_pos hk0
        have h3 := Real.log_le_sub_one_of_pos hr0
        nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hr)]
  refine le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) ?_
  calc
    _ = 15600 * k^5 * r := by ring
    _ ≤ 2^15 * k^5 * r := by gcongr; norm_num
    _ = _ := hqeq.symm

theorem log_bound (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q)
    (hn : 0 < n) (hu : n ≤ ((q+1)^k)^(2*k)) :
    200 * (3*(k:ℝ)^2/q) * Real.log n ≤ 1 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hq' : (2:ℝ)^15 * (k:ℝ)^5 ≤ q := by exact_mod_cast hq
  have hk0 : (0:ℝ) < k := by linarith
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  have hu' : (n:ℝ) ≤ (((q:ℝ)+1)^k) ^ (2*k) := by
    exact_mod_cast hu
  have hlog := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast hn) hu'
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  refine le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) ?_
  field_simp
  linarith only [log_estimate hk' hq']


theorem scale (hk : 2 ≤ k) (hq : 2^15*k^5 ≤ q) :
    40 ≤ q ∧ (k:ℝ)^2/q ≤ 1/96 := by
  have h96 : 96 * k^2 ≤ q :=
    le_trans (Nat.mul_le_mul (by decide : 96 ≤ 2^15)
      (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 5))) hq
  have h4 : 4 ≤ k^2 := by simpa using Nat.pow_le_pow_left hk 2
  have h40 : 40 ≤ q := by omega
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨h40, (div_le_iff₀ hp).mpr ?_⟩
  have h96' : 96 * (k:ℝ)^2 ≤ q := by exact_mod_cast h96
  linarith

theorem degree_ge_q (hk : 2 ≤ k) (q : ℕ) : q ≤ (q+1)^k := by
  have h1 : (q+1)^1 ≤ (q+1)^k := Nat.pow_le_pow_right (by omega) (by omega)
  simpa using (Nat.le_succ q).trans (by simpa using h1 : q+1 ≤ (q+1)^k)

theorem overlap_nat {P w : ℕ} (h : w * (q+1) ≤ k*(2*k-1)*P) :
    w * q ≤ 2*k^2*P := by
  calc
    _ ≤ w * (q+1) := Nat.mul_le_mul_left _ (Nat.le_succ q)
    _ ≤ _ := h
    _ ≤ k * (2*k) * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by ring

theorem private_enough {d P w e a : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hkq : (k:ℝ)^2/q ≤ 1/96)
    (hn : (1 - 2*(k:ℝ)^2/q) * ((d:ℝ)*P) ≤ n)
    (hc : 2*n ≤ d*P + d*e) (hw : w*q ≤ 2*k^2*P) (he : e ≤ a + w) :
    15/16 * (P:ℝ) ≤ a := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he' : (e:ℝ) ≤ a + (w:ℝ) := by exact_mod_cast he
  have hw' : (w:ℝ) * q ≤ 2*(k:ℝ)^2*P := by exact_mod_cast hw
  have hc' : 2*(n:ℝ) ≤ (d:ℝ)*P + (d:ℝ)*e := by exact_mod_cast hc
  have ht : 2*(k:ℝ)^2/q ≤ 1/48 := by rw [mul_div_assoc]; linarith only [hkq]
  have hw'' : (w:ℝ) ≤ 1/48 * P := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P))
    rw [div_mul_eq_mul_div, le_div_iff₀ hq']
    exact hw'
  have hn' : 47/48 * ((d:ℝ)*P) ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)) hn
  have he'' : 23/24 * (P:ℝ) ≤ e := by
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith only [hn', hc']
  linarith only [he', he'', hw'']

theorem overlap_enough {d T w b : ℕ} (hk : 2 ≤ k) (hq : 0 < q)
    (hd : q ≤ d) (hT : 1 ≤ T)
    (hw : w*q ≤ 2*k^2*d^T) (hb : b ≤ w + 4*d^(T-1)) :
    (b:ℝ) ≤ (3*(k:ℝ)^2/q) * (d:ℝ)^T := by
  have h4 : 4 ≤ k^2 := by simpa using Nat.pow_le_pow_left hk 2
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hleft : 4*d^(T-1)*q ≤ k^2*d^T := by
    calc
      _ ≤ k^2*d^(T-1)*d := Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) hd
      _ = k^2*d^T := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hT]
  have htot : b*q ≤ 3*k^2*d^T := by
    calc
      _ ≤ (w + 4*d^(T-1))*q := Nat.mul_le_mul_right _ hb
      _ ≤ 2*k^2*d^T + k^2*d^T := by rw [add_mul]; exact Nat.add_le_add hw hleft
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hq']
  exact_mod_cast htot

end Numeric

end NCG
