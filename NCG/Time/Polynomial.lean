import NCG.Time.Prices
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# An exact cost polynomial for every fixed program

Replace each loop length by X or X², and each register width by its
polynomial in X. This defines a single polynomial with natural coefficients
by recursion on the program, before n or the input graph is known. Evaluation
at n recovers the entire charge, including all instructions inside loops.
-/

namespace NCG.Time

open Polynomial Finset
noncomputable section

def Span.polynomial : Span → Polynomial ℕ
  | .v => X
  | .e => X * X

theorem Span.polynomial_eval (s : Span) (n : ℕ) :
    s.polynomial.eval n = s.len n := by
  cases s <;> simp [Span.polynomial, Span.len]

def wordPolynomial : Polynomial ℕ := (X + 3)^5 + 1

theorem wordPolynomial_eval (n : ℕ) : wordPolynomial.eval n = word n := by
  simp [wordPolynomial, word]

def Ty.polynomial : Ty → Polynomial ℕ
  | .bit => 1
  | .num => wordPolynomial
  | .prod a b => a.polynomial + b.polynomial
  | .vec s a => s.polynomial * a.polynomial

theorem Ty.polynomial_eval (a : Ty) (n : ℕ) :
    a.polynomial.eval n = bits n a := by
  induction a <;> simp [Ty.polynomial, bits, wordPolynomial_eval, Span.polynomial_eval, *]

def feePolynomial (Γ a : Ty) : Polynomial ℕ :=
  64 * (wordPolynomial + Γ.polynomial + a.polynomial + 1)^2

theorem feePolynomial_eval (Γ a : Ty) (n : ℕ) :
    (feePolynomial Γ a).eval n = fee n Γ a := by
  simp [feePolynomial, fee, wordPolynomial_eval, Ty.polynomial_eval]

/-- The symbolic charge of a program. -/
def Term.polynomial {Γ a : Ty} (t : Term Γ a) : Polynomial ℕ :=
  match t with
  | .arg => feePolynomial Γ a
  | .num _ => feePolynomial Γ a
  | .size => feePolynomial Γ a
  | .bool _ => feePolynomial Γ a
  | .pair p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .fst p => feePolynomial Γ a + p.polynomial
  | .snd p => feePolynomial Γ a + p.polynomial
  | .comp p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .cond b p q => feePolynomial Γ a + b.polynomial + p.polynomial + q.polynomial
  | .eq p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .lt p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .le p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .and p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .or p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .not p => feePolynomial Γ a + p.polynomial
  | .add p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .mul p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .sub p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .get p q => feePolynomial Γ a + p.polynomial + q.polynomial
  | .tab s p => feePolynomial Γ a + s.polynomial * (feePolynomial Γ a + p.polynomial)
  | .any s p => feePolynomial Γ a + s.polynomial * (feePolynomial Γ a + p.polynomial)
  | .all s p => feePolynomial Γ a + s.polynomial * (feePolynomial Γ a + p.polynomial)
  | .sum s p => feePolynomial Γ a + s.polynomial * (feePolynomial Γ a + p.polynomial)
  | .max s p => feePolynomial Γ a + s.polynomial * (feePolynomial Γ a + p.polynomial)
  | .first s p => feePolynomial Γ a + s.polynomial * (feePolynomial Γ a + p.polynomial)
  | .loop s p q => feePolynomial Γ a + p.polynomial + s.polynomial * (feePolynomial Γ a + q.polynomial)

namespace Term

variable {Γ a : Ty}

/-- Exact agreement between the operational charge and the polynomial. -/
theorem polynomial_eval (p : Term Γ a) (n : ℕ) :
    p.polynomial.eval n = p.bill n := by
  induction p <;> simp only [polynomial, bill, eval_add, eval_mul, feePolynomial_eval,
    Span.polynomial_eval, *]

theorem bill_polynomial (p : Term Γ a) :
    ∃ P : Polynomial ℕ, ∀ n : ℕ, p.bill n = P.eval n :=
  ⟨p.polynomial, fun n => (p.polynomial_eval n).symm⟩

/-- A uniform monomial upper bound, valid also at n = 0. Its constant
is the sum of all coefficients and its exponent is the polynomial degree. -/
theorem bill_le (p : Term Γ a) (n : ℕ) :
    p.bill n ≤ p.polynomial.eval 1 * (n+1)^p.polynomial.natDegree := by
  rw [← polynomial_eval, eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem bill_poly_bound (p : Term Γ a) :
    ∃ C d : ℕ, ∀ n : ℕ, p.bill n ≤ C*(n+1)^d :=
  ⟨p.polynomial.eval 1, p.polynomial.natDegree, p.bill_le⟩

end Term

end
end NCG.Time
