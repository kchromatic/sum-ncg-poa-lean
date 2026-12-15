import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Double counting the endpoints of exact walks, without choosing a shortest-path tree.
Every element of the ground set lies in some class. Count its incidences once
in the family of classes and once more in the family of exclusive parts.
-/

open Finset
open scoped Classical

namespace NCG

private theorem incidenceTranspose {I X : Type*} [Fintype X] (s : Finset I)
    (C : I → X → Prop) :
    (∑ x : X, (s.filter fun i => C i x).card) =
      ∑ i ∈ s, Nat.card {x : X // C i x} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- If each class reaches at most `P` elements, and the number of
exclusive elements is the same in every class, that number times the class count
is at least twice the size of the ground set minus the total capacity. -/
theorem exclusive_count_lower {I X : Type*} [Fintype X]
    (s : Finset I) (C E : I → X → Prop) (P : ℕ)
    (hcover : ∀ x, ∃ i ∈ s, C i x)
    (hcap : ∀ i ∈ s, Nat.card {x : X // C i x} ≤ P)
    (he : ∀ i ∈ s, ∀ x, C i x → (∀ j ∈ s, C j x → j = i) → E i x)
    {i₀ : I} (hsym : ∀ i ∈ s, Nat.card {x : X // E i x} = Nat.card {x : X // E i₀ x}) :
    2 * Fintype.card X ≤ s.card * P + s.card * Nat.card {x : X // E i₀ x} := by
  have pointwise (x : X) :
      2 ≤ (s.filter fun i => C i x).card + (s.filter fun i => E i x).card := by
    obtain ⟨i, hi, hix⟩ := hcover x
    have hc : i ∈ s.filter (fun j => C j x) := mem_filter.mpr ⟨hi, hix⟩
    by_cases h : (s.filter fun j => C j x).card ≤ 1
    · have heix := he i hi x hix fun j hj hjx =>
        card_le_one.mp h j (mem_filter.mpr ⟨hj,hjx⟩) i hc
      exact Nat.add_le_add (one_le_card.mpr ⟨i, hc⟩)
        (one_le_card.mpr ⟨i, mem_filter.mpr ⟨hi, heix⟩⟩)
    · omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pointwise x)
  rw [sum_add_distrib, incidenceTranspose s C, incidenceTranspose s E,
    Finset.sum_congr rfl hsym, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_id, Nat.cast_id, Nat.mul_comm (Fintype.card X) 2] at h
  exact h.trans (Nat.add_le_add_right (by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum hcap) _)

end NCG
