import NCG.Counts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Geometric ball and shortcut estimates. Summing the indicators of nested
balls counts the maximum saving once for each unit of distance saved. -/
namespace NCG
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : V → V → Prop} {d : ℕ}

theorem ball_le (hc : conn G) (hd : ∀ x, (nbr G x).card ≤ d)
    (h40 : 40 ≤ d) (n : ℕ) (u : V) :
    ((ball G (n+1) u).card : ℝ) ≤ (1+2/40)*(d:ℝ)^n := by
  have h : 40*(ball G (n+1) u).card ≤ 42*d^n := by
    cases n with
    | zero =>
      have h := ball_succ_le hc hd 0 u
      simp only [show ball G 0 u = ∅ by simp [ball], card_empty, zero_add, pow_zero] at h
      simp only [pow_zero, zero_add]
      omega
    | succ n =>
      have h := ball_succ_le hc hd (n+1) u
      have h' := ball_le_two hc hd (by omega) n u
      have h'' : 40*d^n ≤ d^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ h40
      omega
  have hr : (40:ℝ)*(ball G (n+1) u).card ≤ 42*(d:ℝ)^n := by exact_mod_cast h
  linarith

theorem savings_le (hc : conn G) (hd : ∀ x, (nbr G x).card ≤ d)
    (h40 : 40 ≤ d) (n : ℕ) (u : V) :
    (∑ x, ((n - dist G u x : ℕ) : ℝ)) ≤ 2*(d:ℝ)^n/d := by
  have h40' : (40:ℝ) ≤ d := by exact_mod_cast h40
  have hdpos : (0:ℝ) < d := by linarith
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    have step : ∀ x, ((n+1 - dist G u x : ℕ) : ℝ) =
        ((n - dist G u x : ℕ) : ℝ) + if dist G u x < n+1 then 1 else 0 := by
      intro x
      split <;> norm_cast <;> omega
    simp_rw [step]
    rw [sum_add_distrib, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hdpos.ne']
    have hh : 2*(d:ℝ)^n/d ≤ (2/40)*(d:ℝ)^n := by
      rw [div_le_iff₀ hdpos]
      nlinarith [mul_le_mul_of_nonneg_right h40' (show 0 ≤ (d:ℝ)^n by positivity)]
    change _ + ((ball G (n+1) u).card : ℝ) ≤ _
    linarith [ball_le hc hd h40 n u, show 0 ≤ (d:ℝ)^n by positivity]

end NCG
