import NCG.Time.Polynomial

/-!
# A numerical degree certificate

The exponent is computed by a traversal of the syntax, using max for
a sum of costs and addition for a product. In particular it does not
require expanding the polynomial or inspecting an input graph.
-/

namespace NCG.Time
open Polynomial Finset

private theorem deg_add {p q : Polynomial ℕ} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p+q).natDegree ≤ max a b :=
  (natDegree_add_le _ _).trans (max_le_max hp hq)

private theorem deg_mul {p q : Polynomial ℕ} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p*q).natDegree ≤ a+b :=
  natDegree_mul_le.trans (Nat.add_le_add hp hq)

private theorem deg_pow {p : Polynomial ℕ} {a : ℕ}
    (hp : p.natDegree ≤ a) (i : ℕ) :
    (p^i).natDegree ≤ i*a :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left i hp)

def Span.exponent : Span → ℕ
  | .v => 1
  | .e => 2

theorem Span.degree_le (s : Span) : s.polynomial.natDegree ≤ s.exponent := by
  cases s
  · exact natDegree_X.le
  · exact deg_mul natDegree_X.le natDegree_X.le

theorem word_degree_le : wordPolynomial.natDegree ≤ 5 :=
  deg_add (deg_pow (deg_add natDegree_X.le (natDegree_ofNat 3).le) 5) natDegree_one.le

def Ty.exponent : Ty → ℕ
  | .bit => 0
  | .num => 5
  | .prod a b => max a.exponent b.exponent
  | .vec s a => s.exponent + a.exponent

theorem Ty.degree_le (a : Ty) : a.polynomial.natDegree ≤ a.exponent := by
  induction a with
  | bit => exact natDegree_one.le
  | num => exact word_degree_le
  | prod _ _ ih ih' => exact deg_add ih ih'
  | vec s _ ih => exact deg_mul s.degree_le ih

def feeExponent (Γ a : Ty) := 2 * max (max 5 Γ.exponent) a.exponent

theorem fee_degree_le (Γ a : Ty) : (feePolynomial Γ a).natDegree ≤ feeExponent Γ a := by
  have h := deg_mul (p := (64 : Polynomial ℕ)) (natDegree_ofNat 64).le
    (deg_pow (deg_add (deg_add (deg_add word_degree_le Γ.degree_le) a.degree_le)
      natDegree_one.le) 2)
  simpa only [feePolynomial, feeExponent, zero_add, Nat.max_zero] using h

/-- An executable degree bound on the exact cost polynomial. -/
def Term.exponent {Γ a : Ty} (t : Term Γ a) : ℕ :=
  match t with
  | .arg => feeExponent Γ a
  | .num _ => feeExponent Γ a
  | .size => feeExponent Γ a
  | .bool _ => feeExponent Γ a
  | .pair p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .fst p => Nat.max (feeExponent Γ a) p.exponent
  | .snd p => Nat.max (feeExponent Γ a) p.exponent
  | .comp p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .cond b p q => Nat.max (Nat.max (Nat.max (feeExponent Γ a) b.exponent) p.exponent) q.exponent
  | .eq p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .lt p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .le p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .and p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .or p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .not p => Nat.max (feeExponent Γ a) p.exponent
  | .add p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .mul p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .sub p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .get p q => Nat.max (Nat.max (feeExponent Γ a) p.exponent) q.exponent
  | .tab s p => Nat.max (feeExponent Γ a) (s.exponent + Nat.max (feeExponent Γ a) p.exponent)
  | .any s p => Nat.max (feeExponent Γ a) (s.exponent + Nat.max (feeExponent Γ a) p.exponent)
  | .all s p => Nat.max (feeExponent Γ a) (s.exponent + Nat.max (feeExponent Γ a) p.exponent)
  | .sum s p => Nat.max (feeExponent Γ a) (s.exponent + Nat.max (feeExponent Γ a) p.exponent)
  | .max s p => Nat.max (feeExponent Γ a) (s.exponent + Nat.max (feeExponent Γ a) p.exponent)
  | .first s p => Nat.max (feeExponent Γ a) (s.exponent + Nat.max (feeExponent Γ a) p.exponent)
  | .loop s p q =>
    Nat.max (Nat.max (feeExponent Γ a) p.exponent) (s.exponent + Nat.max (feeExponent Γ a) q.exponent)

namespace Term
variable {Γ a : Ty}

theorem degree_le (p : Term Γ a) : p.polynomial.natDegree ≤ p.exponent := by
  induction p with
  | arg | num | size | bool =>
    rw [polynomial, exponent]
    exact fee_degree_le _ _
  | fst _ ih | snd _ ih | not _ ih =>
    rw [polynomial, exponent]
    exact deg_add (fee_degree_le _ _) ih
  | pair _ _ hp hq | comp _ _ hp hq | eq _ _ hp hq | lt _ _ hp hq | le _ _ hp hq
  | and _ _ hp hq | or _ _ hp hq | add _ _ hp hq | mul _ _ hp hq | sub _ _ hp hq
  | get _ _ hp hq =>
    rw [polynomial, exponent]
    exact deg_add (deg_add (fee_degree_le _ _) hp) hq
  | cond _ _ _ hb hp hq =>
    rw [polynomial, exponent]
    exact deg_add (deg_add (deg_add (fee_degree_le _ _) hb) hp) hq
  | tab s _ hp | any s _ hp | all s _ hp | sum s _ hp | max s _ hp | first s _ hp =>
    rw [polynomial, exponent]
    exact deg_add (fee_degree_le _ _) (deg_mul s.degree_le (deg_add (fee_degree_le _ _) hp))
  | loop s _ _ hp hq =>
    rw [polynomial, exponent]
    exact deg_add (deg_add (fee_degree_le _ _) hp)
      (deg_mul s.degree_le (deg_add (fee_degree_le _ _) hq))

/-- Positive input sizes admit a bound using n itself as the base.
Both the leading constant and the exponent depend only on the program. -/
theorem bill_le_pow (p : Term Γ a) {n : ℕ} (hn : 1 ≤ n) :
    p.bill n ≤ p.bill 1 * n^p.exponent := by
  rw [← polynomial_eval, ← polynomial_eval, eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    ((Nat.le_of_lt_succ (mem_range.mp hi)).trans p.degree_le))

theorem bill_le_succ_pow (p : Term Γ a) (n : ℕ) :
    p.bill n ≤ p.bill 1 * (n+1)^p.exponent := by
  rw [← polynomial_eval p 1]
  exact (p.bill_le n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) p.degree_le))

end Term
end NCG.Time
