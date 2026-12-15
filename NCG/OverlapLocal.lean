import NCG.OverlapSpace
import NCG.OverlapCount
import NCG.OverlapWalk
import DegreeDiameter.CompletionCount

/-!
For a fixed reference space R the exceptional event for a partial flag is
the union of the exceptions at its retained ranks. CK's exact enumeration
of completions supplies all k coordinates for applying the one-step bound.
-/

open Module DegreeDiameter

namespace NCG.FlagCount

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {n p k : ℕ}

def marked (R : Submodule K V) (t : ℕ)
    (P : PartialFlag (K := K) (V := V) (n := n) p) : Prop :=
  ∃ i : Fin (n+1), i.val % 2 = p % 2 ∧ exceptional R t (P.1 i)

def bad (R : Submodule K V) (t : ℕ) : FlagVertex K V n → Prop
  | .inl P => marked R t P
  | .inr Q => marked R t Q

variable [Finite K] [Finite V]

/-- At most one option per rank. -/
theorem one_rank {X : Type} [Finite X] (R : Submodule K V) (t : ℕ)
    (A B : Fin k → Submodule K V) (hab : ∀ i, A i ≤ B i)
    (hr : ∀ i, finrank K (B i) = finrank K (A i) + 2)
    (ha : ∀ i, ¬exceptional R t (A i)) (hb : ∀ i, ¬exceptional R t (B i))
    (e : X → ∀ i, IntermediateSubspace (A i) (B i)) (he : Function.Injective e)
    (p : X → Prop) (hp : ∀ x, p x → ∃ i, exceptional R (t+1) (e x i).space) :
    Nat.card {x // p x} * (Nat.card K+1) ≤ k * (Nat.card K+1)^k := by
  refine tuples (fun i ↦ IntermediateSubspace (A i) (B i))
    (fun i ↦ natCard_intermediate_eq (hab i) (hr i)) e he p
    (fun _ x ↦ exceptional R (t+1) x.space) hp ?_
  intro i x y hx hy
  exact IntermediateSubspace.ext
    ((forced x.lower x.upper x.finrank_space (hr i) (ha i) (hb i) hx).trans
      (forced y.lower y.upper y.finrank_space (hr i) (ha i) (hb i) hy).symm)

theorem odd_marked (R : Submodule K V) (t : ℕ)
    (P : EvenPartialFlag (K := K) (V := V) (n := 2*k+1)) (h : ¬marked R t P) :
    Nat.card {Q // Compatible P Q ∧ marked R (t+1) Q} * (Nat.card K+1) ≤
      k * (Nat.card K+1)^k := by
  have hc := one_rank R t (fun i ↦ P.1 (evenLowerRank k i)) (fun i ↦ P.1 (evenUpperRank k i))
    (evenBoundary_le k P) (evenBoundary_finrank k P)
    (fun i hi ↦ h ⟨_, by simp, hi⟩) (fun i hi ↦ h ⟨_, by simp, hi⟩)
    (evenCompletionCoordinates k P) (evenCompletionCoordinates_injective k P)
    (fun x ↦ marked R (t+1) x.1) (by
      rintro x ⟨i, hi, hx⟩
      have hd := interior hx
      rw [partialFlag_finrank_space_of_mod x.1 i hi, finrank_eq_of_partialFlag P] at hd
      let j : Fin k := ⟨i.val / 2, by omega⟩
      have hij : i = oddMiddleRank k j := by
        apply Fin.ext
        simp [j]
        omega
      refine ⟨j, ?_⟩
      rw [evenCompletionCoordinates_space,
        ofComplete_space_eq_of_mod (completeOfEvenCompatibility_odd k P x) _ (by simp), ← hij]
      exact hx)
  refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩) ?_)) hc
  intro x y heq
  exact Subtype.ext (congrArg (fun z ↦ z.1.1) heq)

theorem even_marked (R : Submodule K V) (t : ℕ)
    (Q : OddPartialFlag (K := K) (V := V) (n := 2*k+1)) (h : ¬marked R t Q) :
    Nat.card {P // Compatible P Q ∧ marked R (t+1) P} * (Nat.card K+1) ≤
      k * (Nat.card K+1)^k := by
  have hc := one_rank R t (fun i ↦ Q.1 (oddLowerRank k i)) (fun i ↦ Q.1 (oddUpperRank k i))
    (oddBoundary_le k Q) (oddBoundary_finrank k Q)
    (fun i hi ↦ h ⟨_, by simp, hi⟩) (fun i hi ↦ h ⟨_, by simp, hi⟩)
    (oddCompletionCoordinates k Q) (oddCompletionCoordinates_injective k Q)
    (fun x ↦ marked R (t+1) x.1) (by
      rintro x ⟨i, hi, hx⟩
      have hd := interior hx
      rw [partialFlag_finrank_space_of_mod x.1 i hi, finrank_eq_of_partialFlag Q] at hd
      let j : Fin k := ⟨i.val / 2 - 1, by omega⟩
      have hij : i = evenMiddleRank k j := by
        apply Fin.ext
        simp [j]
        omega
      refine ⟨j, ?_⟩
      rw [oddCompletionCoordinates_space,
        ofComplete_space_eq_of_mod (completeOfOddCompatibility_even k Q x) _ (by simp), ← hij]
      exact hx)
  refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩) ?_)) hc
  intro x y heq
  exact Subtype.ext (congrArg (fun z ↦ z.1.1) heq)

private theorem side_left {A B : Type} [Finite A] (p : A ⊕ B → Prop)
    (h : ∀ b, ¬ p (.inr b)) :
    Nat.card {x // p x} ≤ Nat.card {a // p (.inl a)} := by
  apply Nat.card_le_card_of_surjective (fun a ↦ ⟨.inl a.1, a.2⟩)
  rintro ⟨a|b, hx⟩
  · exact ⟨⟨a,hx⟩,rfl⟩
  · exact (h b hx).elim

private theorem side_right {A B : Type} [Finite B] (p : A ⊕ B → Prop)
    (h : ∀ a, ¬ p (.inl a)) :
    Nat.card {x // p x} ≤ Nat.card {b // p (.inr b)} := by
  apply Nat.card_le_card_of_surjective (fun b ↦ ⟨.inr b.1, b.2⟩)
  rintro ⟨a|b, hx⟩
  · exact (h a hx).elim
  · exact ⟨⟨b,hx⟩,rfl⟩

theorem degree (X : FlagVertex K V (2*k+1)) :
    Nat.card {Y // flagStep X Y} ≤ (Nat.card K+1)^k := by
  cases X with
  | inl P => exact (side_right _ (fun _ h ↦ h)).trans (natCard_odd_compatible_le k P)
  | inr Q => exact (side_left _ (fun _ h ↦ h)).trans (natCard_even_compatible_le k Q)

theorem local_bound (R : Submodule K V) (t : ℕ) (X : FlagVertex K V (2*k+1))
    (h : ¬bad R t X) :
    Nat.card {Y // flagStep X Y ∧ bad R (t+1) Y} * (Nat.card K+1) ≤
       k * (Nat.card K+1)^k := by
  cases X with
  | inl P =>
    exact (Nat.mul_le_mul_right _ (side_right _ (fun _ h ↦ h.1))).trans (odd_marked R t P h)
  | inr Q =>
    exact (Nat.mul_le_mul_right _ (side_left _ (fun _ h ↦ h.1))).trans (even_marked R t Q h)

end NCG.FlagCount
