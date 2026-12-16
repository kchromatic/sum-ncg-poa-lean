import NCG.Incidence

/-!
# Multiplicity of the possible first steps (Lemma 4.5)

For fixed starting and destination flags, count distinct first steps,
irrespective of how many continuations they have. The incidence condition
is local to each missing rank. Restricting the completion bijection to
the successful tests gives a product with factors either 1 or q+1.
-/

open DegreeDiameter Module
open scoped Classical

namespace NCG.Fold

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite K] [Finite V] {k : ℕ}

/-- An interval of dimension two offers all choices or one. If a middle
space misses X, then X ⊓ C has dimension at most one. Since the dimensions
of X and C sum to the ambient dimension plus one, it is a line. -/
theorem card_hitting_intermediate {A C X : Submodule K V}
    (hac : A ≤ C) (hc : finrank K C = finrank K A + 2)
    (hx : finrank K X + finrank K C = finrank K V + 1) :
    Nat.card {J : IntermediateSubspace A C // X ⊓ J.space ≠ ⊥} =
      if ∀ J : IntermediateSubspace A C, X ⊓ J.space ≠ ⊥ then Nat.card K + 1 else 1 := by
  split
  next hall =>
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).trans (natCard_intermediate_eq hac hc)
  next hmiss =>
    push Not at hmiss
    obtain ⟨B,hB⟩ := hmiss
    have line : finrank K (X ⊓ C : Submodule K V) = 1 := by
      have low := Submodule.finrank_sup_add_finrank_inf_eq X C
      have bound := Submodule.finrank_le (X ⊔ C : Submodule K V)
      have high := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ C) B.space
      rw [inf_assoc, inf_eq_right.mpr B.upper, hB, finrank_bot] at high
      have room := Submodule.finrank_mono
        (show (X ⊓ C) ⊔ B.space ≤ C from sup_le inf_le_right B.upper)
      have := B.finrank_space
      omega
    have nontriv : X ⊓ C ≠ ⊥ := by rw [ne_eq, ← Submodule.finrank_eq_zero, line]; decide
    have outside : ¬ X ⊓ C ≤ A := by
      intro h
      exact nontriv (eq_bot_iff.mpr ((le_inf inf_le_left (h.trans B.lower)).trans hB.le))
    have dim : finrank K (A ⊔ (X ⊓ C) : Submodule K V) = finrank K A + 1 := by
      have strict : A < A ⊔ (X ⊓ C) :=
        lt_of_le_of_ne le_sup_left (fun h => outside (le_sup_right.trans h.ge))
      have low := Submodule.finrank_lt_finrank_of_lt strict
      have high := Submodule.finrank_sup_add_finrank_inf_eq A (X ⊓ C)
      omega
    let J₀ : IntermediateSubspace A C :=
      ⟨A ⊔ (X ⊓ C), le_sup_left, sup_le hac inf_le_right, dim⟩
    have hit : X ⊓ J₀.space ≠ ⊥ := by
      intro h
      exact nontriv (eq_bot_iff.mpr ((le_inf inf_le_left le_sup_right).trans h.le))
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨J₀, hit⟩, ?_⟩
    rintro ⟨J, hj⟩
    have le : X ⊓ J.space ≤ X ⊓ C := inf_le_inf_left _ J.upper
    have pos := mt Submodule.finrank_eq_zero.mp hj
    have hi := Submodule.finrank_mono le
    have eq := Submodule.eq_of_le_of_finrank_eq le (by omega)
    apply Subtype.ext
    apply IntermediateSubspace.ext
    exact (Submodule.eq_of_le_of_finrank_eq
      (sup_le J.lower (eq.ge.trans inf_le_right)) (dim.trans J.finrank_space.symm)).symm

variable (u X : E K k)

/-- The choices at the j-th missing rank between the two spaces of u. -/
abbrev Middle (u : E K k) (j : Fin k) :=
  IntermediateSubspace (u.1 (evenLowerRank k j)) (u.1 (evenUpperRank k j))

/-- The incidence test for this rank uses only one space of X. -/
def hits (j : Fin k) (J : Middle u j) : Prop :=
  X.1 (oddMiddleRank k j).rev ⊓ J.space ≠ ⊥

/-- The indices of the ranks at which all q+1 choices work. -/
noncomputable def freeRanks : Finset (Fin k) :=
  Finset.univ.filter fun j => ∀ J : Middle u j, hits u X j J

theorem hits_iff_reach (hk : 2 ≤ k) (Y : {Y : O K k // Compatible u Y}) :
    (∀ j, hits u X j (evenCompletionEquiv k u Y j)) ↔
      flagReach (.inr Y.val) (2*k-1) (.inl X) := by
  rw [Incidence.reach_iff hk]
  have at_rank (j : Fin k) :
      hits u X j (evenCompletionEquiv k u Y j) ↔
        X.1 (oddMiddleRank k j).rev ⊓ Y.val.1 (oddMiddleRank k j) ≠ ⊥ := by
    change X.1 _ ⊓ (evenCompletionCoordinates k u Y j).space ≠ ⊥ ↔ _
    rw [evenCompletionCoordinates_space,
      ofComplete_space_eq_of_mod (completeOfEvenCompatibility_odd k u Y) _ (by simp)]
  constructor
  · intro test r ho hi
    let j : Fin k := ⟨r.val/2, by omega⟩
    have hr : r = oddMiddleRank k j := Fin.ext (by rw [oddMiddleRank_val]; dsimp [j]; omega)
    rw [hr]
    exact (at_rank j).mp (test j)
  · intro test j
    exact (at_rank j).mpr (test _ (by simp) (by rw [oddMiddleRank_val]; omega))

/-- Compatible odd flags reaching X correspond to independently chosen
middle spaces that meet the complementary spaces of X. -/
noncomputable def successfulChoices (hk : 2 ≤ k) :
    {Y : O K k // Compatible u Y ∧ flagReach (.inr Y) (2*k-1) (.inl X)} ≃
      ((j : Fin k) → {J : Middle u j // hits u X j J}) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (Compatible u)
    (fun Y => flagReach (.inr Y) (2*k-1) (.inl X))).symm.trans
      ((Equiv.subtypeEquiv (evenCompletionEquiv k u)
        (q := fun c => ∀ j, hits u X j (c j))
        (fun Y => (hits_iff_reach u X hk Y).symm)).trans Equiv.subtypePiEquivPi)

/-- If the number of unrestricted odd ranks is a, exactly (q+1)^a first steps work. -/
theorem number_of_first_steps (hk : 2 ≤ k) :
    Nat.card {Y : O K k // Compatible u Y ∧ flagReach (.inr Y) (2*k-1) (.inl X)} =
      (Nat.card K+1)^(freeRanks u X).card := by
  rw [Nat.card_congr (successfulChoices u X hk), Nat.card_pi]
  unfold freeRanks
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  apply card_hitting_intermediate (evenBoundary_le k u j) (evenBoundary_finrank k u j)
  have he : (oddMiddleRank k j).rev.val % 2 = 0 := by
    rw [Fin.val_rev, oddMiddleRank_val]
    omega
  rw [partialFlag_finrank_space_of_mod X _ he,
    partialFlag_finrank_space_of_mod u _ (by simp),
    finrank_eq_of_partialFlag X, Fin.val_rev, oddMiddleRank_val, evenUpperRank_val]
  omega

/-- The same multiplicity on the folded relation. A stay counts once if
it is a permissible and successful first step. -/
theorem number_of_folded_first_steps (hk : 2 ≤ k) :
    Nat.card {v : E K k // R u v ∧ steps R (2*k-1) v X} =
      (Nat.card K+1)^(freeRanks u X).card := by
  rw [← number_of_first_steps u X hk]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (pol K k)
  intro v
  exact and_congr_right (fun _ => (odd_endpoints v X (by omega)).symm)

end NCG.Fold

