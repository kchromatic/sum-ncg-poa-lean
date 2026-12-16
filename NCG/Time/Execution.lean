import NCG.Time.Machine
import NCG.Time.Widths
import NCG.Time.Polynomial

/-! Eager operational correctness, register safety and time are simultaneous. -/

namespace NCG.Time.Term
open Finset

variable {Γ a : Ty}

theorem execute_eq (p : Term Γ a) (n : ℕ) (x : Val n Γ) :
    p.execute n x = (p.eval n x, p.bill n) := by
  induction p with
  | loop s init step ih₁ ih₂ =>
    rw [execute, eval, bill]
    simp only [ih₁]
    exact runLoop_spec _ _ _ (fun i y => step.eval n (x,i,y)) (step.bill n)
      (fun i y => ih₂ (x,i,y)) _
  | tab s p ih | any s p ih | all s p ih | sum s p ih | max s p ih | first s p ih =>
    rw [execute, eval, bill]
    refine reduce_spec _ _ _ _ (fun i => p.eval n (x,i.val)) (p.bill n)
      (fun i => ih (x,i.val)) ?_
    first | rfl | exact scanAny_eq _ | exact scanAll_eq _ | exact scanFirst_eq _
          | exact scanMax_eq _ | simp only [scanSum_eq]
  | get p q ih₁ ih₂ => simp only [execute, eval, bill, ih₁, ih₂, scanGet_eq, lookupCharge_eq]
  | _ => simp only [execute, eval, bill, *]

/-- Every input satisfying the machine representation invariant yields
the exact denotation, fits the output shape and incurs a fixed polynomial
charge. No term is supplied by the input. -/
theorem execute_spec (p : Term Γ a) (n : ℕ) (x : Val n Γ) (hx : Fits n Γ x) :
    let r := p.execute n x
    r.1 = p.eval n x ∧ Fits n a r.1 ∧ r.2 = p.polynomial.eval n := by
  rw [execute_eq, polynomial_eval]
  exact ⟨rfl,p.fits n x hx,rfl⟩

end NCG.Time.Term
