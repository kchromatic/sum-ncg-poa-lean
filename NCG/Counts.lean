import NCG.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Walk, ball and shortcut estimates, without geometric series division. -/
namespace NCG
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : V → V → Prop} {d : ℕ}

theorem card_steps_le (hd : ∀ x, (nbr G x).card ≤ d) (n : ℕ) (u : V) :
    (univ.filter (fun x => steps G n u x)).card ≤ d^n := by
  induction n generalizing u with
  | zero =>
    have h : (univ.filter (fun x => steps G 0 u x)) = {u} := by ext x; simp [steps, eq_comm]
    rw [h, card_singleton, pow_zero]
  | succ n ih =>
    let F (z : V) := univ.filter (fun x => steps G n z x)
    have h : univ.filter (fun x => steps G (n+1) u x) = (nbr G u).biUnion F := by
      ext x
      simp [F, nbr, steps]
    rw [h, pow_succ']
    calc
      _ ≤ ∑ z ∈ nbr G u, (F z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ nbr G u, d^n := sum_le_sum (fun z _ => ih z)
      _ = (nbr G u).card * d^n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hd u)

theorem ball_succ_le (hc : conn G) (hd : ∀ x, (nbr G x).card ≤ d)
    (n : ℕ) (u : V) : (ball G (n+1) u).card ≤ (ball G n u).card + d^n := by
  let F := univ.filter (fun x => steps G n u x)
  have sub : ball G (n+1) u ⊆ ball G n u ∪ F := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx') with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h ▸ dist_steps hc u x⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_steps_le hd n u) _))

theorem ball_le_two (hc : conn G) (hd : ∀ x, (nbr G x).card ≤ d)
    (h2 : 2 ≤ d) (n : ℕ) (u : V) : (ball G (n+1) u).card ≤ 2*d^n := by
  induction n with
  | zero => simpa [ball] using (ball_succ_le hc hd 0 u).trans (show (ball G 0 u).card + d^0 ≤ 2*d^0 by simp [ball])
  | succ n ih =>
    have h : 2*d^n ≤ d^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ h2
    exact (ball_succ_le hc hd _ _).trans (by omega)

end NCG
