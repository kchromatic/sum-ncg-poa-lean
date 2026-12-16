import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orienting the pieces by exact integer comparisons

Each entry of the input table gives a load for a choice of a bit and a
constraint. At time j all potentials have common denominator (10μ)^j.
We store just the numerators. The function `orient` uses natural numbers
and no logarithms. Comparing the tentative sum for true with the old
sum scaled by 10μ suffices, since the two new sums average to that value.
Ties go to true. Logarithms appear only in the analysis.
-/

namespace NCG.Deterministic
open Finset

/-- Numerator of one multiplier. The bound on loads makes subtraction exact. -/
def factor (μ : ℕ) (a : Bool → ℕ) (b : Bool) : ℕ :=
  10 * μ + a b - a (!b)

variable {C : Type} [Fintype C]

/-- Tentative next vector of potential numerators. -/
def update (μ : ℕ) (a : C → Bool → ℕ) (w : C → ℕ) (b : Bool) (c : C) : ℕ :=
  w c * factor μ (a c) b

/-- Choose true if its total potential does not increase, otherwise false. -/
def bit (μ : ℕ) (a : C → Bool → ℕ) (w : C → ℕ) : Bool :=
  decide ((∑ c, update μ a w true c) ≤ (∑ c, w c) * (10 * μ))

/-- The state consists of the remaining rows of the load table and one
numerator per constraint. The order of rows breaks ties between pieces. -/
def greedy (μ : ℕ) : (m : ℕ) → (Fin m → C → Bool → ℕ) → (C → ℕ) → Fin m → Bool
  | 0, _, _ => Fin.elim0
  | m + 1, a, w =>
    let b := bit μ (a 0) w
    Fin.cons b (greedy μ m (fun i => a i.succ) (update μ (a 0) w b))

/-- One deterministic bit for each row, starting with unit potentials. -/
def orient (μ : ℕ) {m : ℕ} (a : Fin m → C → Bool → ℕ) : Fin m → Bool :=
  greedy μ m a (fun _ => 1)

theorem bit_bound (μ : ℕ) (a : C → Bool → ℕ) (w : C → ℕ)
    (ha : ∀ c b, a c b ≤ μ) :
    (∑ c, update μ a w (bit μ a w) c) ≤ (∑ c, w c) * (10 * μ) := by
  have he : (∑ c, update μ a w true c) + (∑ c, update μ a w false c) =
      (∑ c, w c) * (10 * μ) + (∑ c, w c) * (10 * μ) := by
    rw [← sum_add_distrib, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold update
    rw [← mul_add, ← mul_add]
    have ht := ha c true
    have hf := ha c false
    simp only [factor, Bool.not_true, Bool.not_false]
    congr 1
    omega
  by_cases h : (∑ c, update μ a w true c) ≤ (∑ c, w c) * (10 * μ)
  · simpa only [bit, decide_eq_true h] using h
  · rw [bit, decide_eq_false h]
    omega

/-- Integer invariant for an arbitrary starting vector, over all remaining steps. -/
theorem greedy_bound (μ : ℕ) (m : ℕ) (a : Fin m → C → Bool → ℕ) (w : C → ℕ)
    (ha : ∀ i c b, a i c b ≤ μ) :
    ∑ c, w c * ∏ i, factor μ (a i c) (greedy μ m a w i) ≤ (∑ c, w c) * (10 * μ)^m := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    let w' := update μ (a 0) w (bit μ (a 0) w)
    have h := ih (fun i => a i.succ) w' (fun i => ha i.succ)
    have h' := Nat.mul_le_mul_right ((10 * μ)^m) (bit_bound μ (a 0) w (ha 0))
    rw [pow_succ', ← mul_assoc]
    refine le_trans ?_ h'
    simpa only [Fin.prod_univ_succ, greedy, Fin.cons_zero, Fin.cons_succ,
      ← mul_assoc, w', update] using h

/-- The integer numerator of every potential fits under (11μ)^m. -/
theorem numerator_bound (μ : ℕ) {m : ℕ} (a : Fin m → Bool → ℕ)
    (ha : ∀ i b, a i b ≤ μ) (f : Fin m → Bool) :
    ∏ i, factor μ (a i) (f i) ≤ (11 * μ)^m := by
  calc
    _ ≤ ∏ _i : Fin m, 11 * μ := by
      refine prod_le_prod' fun i _ => ?_
      unfold factor
      have := ha i (f i)
      omega
    _ = _ := by simp

/-- Total potential bound with the common denominator cleared. -/
theorem orient_bound (μ : ℕ) {m : ℕ} (a : Fin m → C → Bool → ℕ)
    (ha : ∀ i c b, a i c b ≤ μ) :
    ∑ c, ∏ i, factor μ (a i c) (orient μ a i) ≤ Fintype.card C * (10 * μ)^m := by
  simpa [orient] using greedy_bound μ m a (fun _ => 1) ha

/-- Bits sufficient to store one numerator or denominator after m rows. -/
def productBits (n m : ℕ) := (Nat.log 2 n + 5)*m + 1

private theorem product_size (n m : ℕ) : (11*n)^m < 2 ^ productBits n m := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
  have h : 11*n ≤ 2 ^ (Nat.log 2 n + 5) := by
    rw [show Nat.log 2 n + 5 = 4 + (Nat.log 2 n).succ by omega, pow_add]
    exact Nat.mul_le_mul (by decide : 11 ≤ 2^4) hn.le
  refine lt_of_le_of_lt (Nat.pow_le_pow_left h m) ?_
  rw [← pow_mul, productBits]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- Explicit bit-size guarantee, including at the empty prefix. -/
theorem product_bits (μ n : ℕ) (hμ : μ ≤ n) {m : ℕ} (a : Fin m → Bool → ℕ)
    (ha : ∀ i b, a i b ≤ μ) (f : Fin m → Bool) :
    (10*μ)^m < 2 ^ productBits n m ∧
      ∏ i, factor μ (a i) (f i) < 2 ^ productBits n m := by
  constructor
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) hμ) m)
      (product_size n m)
  · exact lt_of_le_of_lt ((numerator_bound μ a ha f).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 11 hμ) m)) (product_size n m)

/-- Summing all potential numerators, even for a rejected trial choice,
costs at most two more factors in the size bound. -/
theorem total_bits (μ n : ℕ) (hμ : μ ≤ n) {m : ℕ} (a : Fin m → C → Bool → ℕ)
    (ha : ∀ i c b, a i c b ≤ μ) (hC : Fintype.card C < n*n) (f : Fin m → Bool) :
    ∑ c, ∏ i, factor μ (a i c) (f i) < 2 ^ productBits n (m+2) := by
  calc
    _ ≤ ∑ _c : C, (11*μ)^m :=
      sum_le_sum fun c _ => numerator_bound μ (fun i => a i c) (fun i => ha i c) f
    _ = Fintype.card C * (11*μ)^m := by simp
    _ ≤ (11*n)^(m+2) := by
      rw [add_comm m 2, pow_add, sq]
      exact Nat.mul_le_mul (hC.le.trans (Nat.mul_le_mul (by omega) (by omega)))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 11 hμ) m)
    _ < _ := product_size n (m+2)

open Real

/-- Lower quadratic bound on log(1+x) over the interval used by the paper. -/
private def LowerBound (c : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 1/10 → x - c*x^2 ≤ log (1+x)

private theorem crude_log : LowerBound (10 / 9) := by
  intro x hx
  have hx' := (abs_le.mp hx).1
  have hp : 0 < 1+x := by linarith
  refine le_trans ?_ (one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, ← one_div, div_le_iff₀ hp]
  nlinarith only [mul_nonneg (show 0 ≤ x+1/10 by linarith) (sq_nonneg x)]

/-- Use 2 log(1+x/2) plus a correction, and bound the latter by 1 - 1/y.
This improves the quadratic error coefficient without calculus imports. -/
private theorem halve {c : ℝ} (h : LowerBound c) : LowerBound (c/2 + 5/18) := by
  intro x hx
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1+x/2 := by linarith
  have half := h (x/2) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have he : -(5/18)*x^2 ≤ log ((1+x)/(1+x/2)^2) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm, inv_div, div_le_iff₀ hp]
    nlinarith only [mul_nonneg (show 0 ≤ x+1/10 by linarith) (sq_nonneg x)]
  rw [log_div hp.ne' (by positivity), log_pow, Nat.cast_ofNat] at he
  linarith only [half, he]

/-- The two log inequalities in the proof of Lemma 2.3. -/
theorem log_lower {x : ℝ} (hx : |x| ≤ 1/10) :
    x - |x|/15 ≤ x - 2/3*x^2 ∧ x - 2/3*x^2 ≤ log (1+x) := by
  constructor
  · have h := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
    rw [← sq, sq_abs] at h
    linarith
  · refine le_trans ?_ (halve (halve (halve crude_log)) x hx)
    linarith only [sq_nonneg x]

/-- The real value of the rational potential after choosing the bits. -/
noncomputable def potential (μ : ℕ) {m : ℕ} (a : Fin m → Bool → ℕ)
    (f : Fin m → Bool) : ℝ :=
  ∏ i, ((factor μ (a i) (f i) : ℝ) / (10*μ))

/-- The common-denominator representation used by the integer algorithm.
The numerator is bounded by `numerator_bound` for every prefix table. -/
theorem potential_eq (μ : ℕ) {m : ℕ} (a : Fin m → Bool → ℕ) (f : Fin m → Bool) :
    potential μ a f =
      ((∏ i, factor μ (a i) (f i) : ℕ) : ℝ) / (((10*μ)^m : ℕ) : ℝ) := by
  simp only [potential, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_prod, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

theorem total_potential (μ : ℕ) (hμ : 0 < μ) {m : ℕ} (a : Fin m → C → Bool → ℕ)
    (ha : ∀ i c b, a i c b ≤ μ) :
    ∑ c, potential μ (fun i => a i c) (orient μ a) ≤ (Fintype.card C : ℝ) := by
  simp only [potential, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    ← sum_div]
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast orient_bound μ a ha

/-- With the weight bound, the natural numerator implements exactly
the desired rational multiplier, including for negative differences. -/
theorem factor_formula (μ : ℕ) (hμ : 0 < μ) (a : Bool → ℕ) (ha : ∀ b, a b ≤ μ)
    (b : Bool) : (factor μ a b : ℝ) / (10*μ) = 1 + ((a b : ℝ) - a (!b)) / (10*μ) := by
  have hn : a (!b) ≤ 10*μ + a b := by have := ha (!b); omega
  rw [factor, Nat.cast_sub hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private theorem factor_pos (μ : ℕ) (hμ : 0 < μ) (a : Bool → ℕ) (ha : ∀ b, a b ≤ μ)
    (b : Bool) : 0 < (factor μ a b : ℝ) / (10*μ) := by
  have : 0 < factor μ a b := by unfold factor; have := ha (!b); omega
  positivity

private theorem log_factor (μ : ℕ) (hμ : 0 < μ) (a : Bool → ℕ) (ha : ∀ b, a b ≤ μ)
    (b : Bool) :
    2*(a b : ℝ) - ((a true : ℝ) + a false) - ((a true : ℝ) + a false)/15 ≤
      10*μ * log ((factor μ a b : ℝ) / (10*μ)) := by
  let d := (a b : ℝ) - a (!b)
  let D := 10 * (μ : ℝ)
  have hd : 0 < D := by unfold D; positivity
  have hu : (a b : ℝ) ≤ μ := by exact_mod_cast ha b
  have hv : (a (!b) : ℝ) ≤ μ := by exact_mod_cast ha (!b)
  have hu' : 0 ≤ (a b : ℝ) := by positivity
  have hv' : 0 ≤ (a (!b) : ℝ) := by positivity
  have hm : |d| ≤ (μ : ℝ) := by unfold d; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : |d| ≤ (a b : ℝ) + a (!b) := by
    unfold d
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have small : |d / D| ≤ 1/10 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    unfold D
    linarith
  obtain ⟨h₁,h₂⟩ := log_lower small
  have h := mul_le_mul_of_nonneg_left (h₁.trans h₂) hd.le
  rw [abs_div, abs_of_pos hd, mul_sub, mul_div_cancel₀ _ hd.ne',
    ← mul_div_assoc, mul_div_cancel₀ _ hd.ne'] at h
  rw [factor_formula μ hμ a ha, show (a true : ℝ) + a false = (a b : ℝ) + a (!b) by
    cases b <;> simp [add_comm]]
  refine le_trans ?_ h
  unfold d at *
  linarith only [hab]

/-- Recover the imbalance from the product, with error at most Ω/15. -/
theorem potential_controls (μ : ℕ) (hμ : 0 < μ) {m : ℕ} (a : Fin m → Bool → ℕ)
    (ha : ∀ i b, a i b ≤ μ) (f : Fin m → Bool) :
    2 * (∑ i, (a i (f i) : ℝ)) - (∑ i, ((a i true : ℝ) + a i false)) -
      (∑ i, ((a i true : ℝ) + a i false))/15 ≤ 10*μ * log (potential μ a f) := by
  rw [potential, log_prod (fun i _ => (factor_pos μ hμ (a i) (ha i) (f i)).ne')]
  have h := sum_le_sum (s := univ) (fun i _ => log_factor μ hμ (a i) (ha i) (f i))
  simpa only [sum_sub_distrib, ← mul_sum, ← sum_div] using h

/-- Each final product is positive and less than n². -/
theorem potential_range (μ n : ℕ) (hμ : 0 < μ) {m : ℕ} (a : Fin m → C → Bool → ℕ)
    (ha : ∀ i c b, a i c b ≤ μ) (hC : Fintype.card C < n*n) (c : C) :
    0 < potential μ (fun i => a i c) (orient μ a) ∧
        potential μ (fun i => a i c) (orient μ a) < (n : ℝ) * n := by
  let pot := fun c => potential μ (fun i => a i c) (orient μ a)
  have hp (j : C) : 0 < pot j :=
    prod_pos fun i _ => factor_pos μ hμ (a i j) (ha i j) (orient μ a i)
  have hc : pot c ≤ ∑ j, pot j := single_le_sum (f := pot) (fun j _ => (hp j).le) (mem_univ _)
  exact ⟨hp c, lt_of_le_of_lt (hc.trans (total_potential μ hμ a ha)) (by exact_mod_cast hC)⟩

/-- The selected direction gives load at most 5P/8 for every constraint.
This also covers the degenerate case μ = 0, in which every entry is zero. -/
theorem orient_load (μ n : ℕ) {m : ℕ} (a : Fin m → C → Bool → ℕ) (ρ P : ℝ)
    (hμ : (μ : ℝ) ≤ ρ*P) (ha : ∀ i c b, a i c b ≤ μ)
    (hw : ∀ c, ∑ i, ((a i c true : ℝ) + a i c false) ≤ (1+2/40)*P)
    (hC : Fintype.card C < n*n) (hn : 2 ≤ n) (hr : 200*ρ*log n ≤ 1)
    (hP : 0 < P) (c : C) : ∑ i, (a i c (orient μ a i) : ℝ) ≤ 5*P/8 := by
  by_cases hz : μ = 0
  · have hzero (i : Fin m) : a i c (orient μ a i) = 0 :=
      Nat.eq_zero_of_le_zero ((ha i c _).trans_eq hz)
    simp only [hzero, Nat.cast_zero, sum_const_zero]
    positivity
  have hμ' := Nat.pos_of_ne_zero hz
  obtain ⟨hp,hq⟩ := potential_range μ n hμ' a ha hC c
  have hl := log_le_log hp hq.le
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn'' : (n : ℝ) ≠ 0 := by linarith
  rw [log_mul hn'' hn''] at hl
  have hlog := mul_le_mul_of_nonneg_left hl (show 0 ≤ 10*(μ : ℝ) by positivity)
  have hsize := mul_le_mul_of_nonneg_right hμ (log_nonneg hn')
  have hprice := mul_le_mul_of_nonneg_right hr hP.le
  have imbalance := potential_controls μ hμ' (fun i => a i c) (fun i => ha i c) (orient μ a)
  linarith only [hw c, hP, hlog, hsize, hprice, imbalance]

end NCG.Deterministic
