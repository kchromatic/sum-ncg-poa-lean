import NCG.Construction
import NCG.Extensions

/-!
# Positive budgets, Corollary 5.2

The same profile works for all real disconnected-pair penalties M ≥ n².
This module is independent of the four priced and swap results in Section 1.3.
The joint conclusion is recorded in BudgetWitness below.
-/

namespace NCG
open Finset
open scoped Classical
noncomputable section
namespace Budget.Penalty

variable {V : Type} [Fintype V]

/-- Every unreachable player contributes M, all other distances count hops. -/
def length (M : ℝ) (S : V → Finset V) (x y : V) : ℝ :=
  if ∃ m, steps (graph S) m x y then (dist (graph S) x y : ℝ) else M

def cost (M : ℝ) (S : V → Finset V) (u : V) : ℝ := ∑ v, length M S u v

def strict (M : ℝ) (b : V → ℕ) (S : V → Finset V) : Prop :=
  feasible b S ∧ ∀ u (A : Finset V), u ∉ A → A.card = b u → A ≠ S u →
    cost M S u < cost M (Function.update S u A) u

def nash (M : ℝ) (b : V → ℕ) (S : V → Finset V) : Prop :=
  feasible b S ∧ ∀ u (A : Finset V), u ∉ A → A.card = b u →
    cost M S u ≤ cost M (Function.update S u A) u

theorem strict.nash {M : ℝ} {b : V → ℕ} {S : V → Finset V} (h : strict M b S) :
    nash M b S := by
  refine ⟨h.1, ?_⟩
  intro u A hu ha
  by_cases he : A = S u
  · simp [he]
  · exact (h.2 u A hu ha he).le

theorem le_length {M : ℝ} (hm : (Fintype.card V : ℝ)^2 ≤ M)
    (S : V → Finset V) (x y : V) : (hops S x y : ℝ) ≤ length M S x y := by
  unfold hops length
  split
  · exact le_rfl
  · simpa only [Nat.cast_pow] using hm

theorem length_eq {S : V → Finset V} (hc : conn (graph S))
    (M : ℝ) (x y : V) : length M S x y = ↑(hops S x y) := by
  rw [hops_of_conn hc, length, if_pos (hc x y)]

/-- Increasing the penalty preserves strictness at a connected equilibrium. -/
theorem transfer_strict {M : ℝ} {b : V → ℕ} {S : V → Finset V}
    (hm : (Fintype.card V : ℝ)^2 ≤ M) (hc : conn (graph S))
    (h : Budget.strict b S) : strict M b S := by
  refine ⟨h.1, ?_⟩
  intro u A hu ha hd
  have he : cost M S u = expense S u := by simp only [cost, expense, length_eq hc]
  rw [he]
  exact (h.2 u A hu ha hd).trans_le (sum_le_sum fun v _ => le_length hm _ u v)

variable [Nonempty V]

/-- The social objective is the maximum over all ordered pairs. -/
def diameter (M : ℝ) (S : V → Finset V) : ℝ :=
  univ.sup' univ_nonempty (fun x => univ.sup' univ_nonempty (length M S x))

theorem length_le (M : ℝ) (S : V → Finset V) (x y : V) :
    length M S x y ≤ diameter M S :=
  (le_sup' (length M S x) (mem_univ y)).trans
    (le_sup' (fun z => univ.sup' univ_nonempty (length M S z)) (mem_univ x))

theorem le_diameter {M : ℝ} (hm : (Fintype.card V : ℝ)^2 ≤ M) (S : V → Finset V) :
    (Budget.diameter S : ℝ) ≤ diameter M S := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (univ : Finset V) univ_nonempty
    (fun z => univ.sup (hops S z))
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup (univ : Finset V) univ_nonempty (hops S x)
  rw [Budget.diameter, hx, hy]
  exact (le_length hm S x y).trans (length_le M S x y)

theorem diameter_eq {M : ℝ} {S : V → Finset V} (hm : (Fintype.card V : ℝ)^2 ≤ M)
    (hc : conn (graph S)) : diameter M S = (Budget.diameter S : ℝ) := by
  refine le_antisymm ?_ (le_diameter hm S)
  apply Finset.sup'_le
  intro x _
  apply Finset.sup'_le
  intro y _
  rw [length_eq hc]
  exact Nat.cast_le.mpr (hops_le_diameter S x y)

/-- W is an actual largest-diameter weak equilibrium. T is an actual
diameter minimizer for those budgets. S is the specified strict witness. -/
def Result (M : ℝ) (b : V → ℕ) (S : V → Finset V) (k : ℕ) : Prop :=
  strict M b S ∧ diameter M S = 2*(k : ℝ) ∧
  ∃ T W : V → Finset V,
    feasible b T ∧ diameter M T = 2 ∧
    (∀ U, feasible b U → diameter M T ≤ diameter M U) ∧
    nash M b W ∧ (∀ U, nash M b U → diameter M U ≤ diameter M W) ∧
    (k : ℝ) ≤ diameter M W / diameter M T

theorem uniform {b : V → ℕ} {S : V → Finset V} {k : ℕ}
    (hn : 2 ≤ Fintype.card V) (hc : conn (graph S)) (h : Budget.Conclusion b S k)
    (M : ℝ) (hm : (Fintype.card V : ℝ)^2 ≤ M) : Result M b S k := by
  obtain ⟨_,hs,hd,⟨T,ht,ht2⟩,_⟩ := h
  have htc : conn (graph T) := by
    intro x y
    by_contra he
    have hu := hops_le_diameter T x y
    rw [hops, if_neg he, ht2] at hu
    have := Nat.pow_le_pow_left hn 2
    omega
  have hS := transfer_strict hm hc hs
  have hD : diameter M S = 2*(k : ℝ) := by rw [diameter_eq hm hc, hd]; norm_cast
  let A := univ.filter (fun W : V → Finset V => nash M b W)
  have mem (U : V → Finset V) : U ∈ A ↔ nash M b U := by simp [A]
  have hmem := (mem S).2 hS.nash
  obtain ⟨W,hw,hwmax⟩ := A.exists_max_image (diameter M) ⟨S,hmem⟩
  have hT : diameter M T = 2 := by rw [diameter_eq hm htc, ht2]; norm_cast
  refine ⟨hS,hD,T,W,ht.1,hT,?_,(mem W).1 hw,fun U hu => hwmax U ((mem U).2 hu),?_⟩
  · intro U hu
    rw [diameter_eq hm htc]
    exact (Nat.cast_le.mpr (ht.2 U hu)).trans (le_diameter hm U)
  · rw [hT, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm, ← hD]
    exact hwmax S hmem

end Budget.Penalty
end
end NCG

namespace NCG.Paper
open Finset Fold DegreeDiameter
open scoped Classical

/-- S, its graph and its positive budgets are chosen before the penalty.
The two natural-number divisions are floor((d-1)/2) and ceil(d/2). -/
def BudgetWitness {V : Type} [Fintype V] [Nonempty V] (S : V → Finset V) (k d : ℕ) : Prop :=
  let b := fun u => (S u).card
  ProfileResult S k d ∧
  (∀ u v, v ∈ S u → u ∉ S v) ∧
  (∀ u, 1 ≤ b u ∧ b u < Fintype.card V ∧ (b u = (d-1)/2 ∨ b u = (d+1)/2)) ∧
  (∀ u v, b u ≤ b v + 1) ∧
  ∀ M : ℝ, (Fintype.card V : ℝ)^2 ≤ M → Budget.Penalty.Result M b S k

end NCG.Paper
