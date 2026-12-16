import NCG.CountPrefix

/-! Identification of the enumerated chains with actual even flags satisfying (13). -/

open DegreeDiameter Module

namespace NCG.Fold.LineCount

variable {K : Type} [Field K] {k : ℕ}

def readEntry (X : E K k) (i : ℕ) : Sub K k :=
  if hi : i ≤ k then X.1 ⟨2*i, by omega⟩ else ⊥

theorem readEntry_of (X : E K k) (i : ℕ) (j : Fin (2*k+1+1)) (h : j.val = 2*i) :
    readEntry X i = X.1 j := by
  unfold readEntry
  rw [dif_pos (by omega : i ≤ k)]
  exact congrArg X.1 (Fin.ext h.symm)

variable [Finite K]

theorem readEntry_complete (X : E K k) (G : Plan K k)
    (hG : PartialFlag.ofComplete 0 G = X) (i : ℕ) (hi : i ≤ k) :
    readEntry X i = G ⟨2*i, by omega⟩ := by
  unfold readEntry
  rw [dif_pos hi]
  exact (ofComplete_space_eq_of_mod hG ⟨2*i, by omega⟩ (by simp)).symm

omit [Finite K] in
theorem spaceAt_of (F : Plan K k) (j : ℕ) (h : j ≤ 2*k+1) :
    spaceAt F j = F ⟨j, by omega⟩ :=
  congrArg F (Fin.ext (min_eq_left h))

/-- The order on odd ranks r is reversed when one builds the even flag
from the bottom up.  This is the change of index b = h-r. -/
theorem rank_test (F : Plan K k) (X : E K k)
    (r : Fin (2*k+1+1)) (_hr : r.val < 2*k+1) (i : ℕ) (hi : i < k)
    (hri : r.val + 2*(i+1) = 2*k+1) :
    Next F i (readEntry X i) (readEntry X (i+1)) ↔
      let A := X.1 r.rev ⊓ F ⟨r.val+1, by omega⟩
      finrank K A = 1 ∧ A ≤ F r ∧ ¬ A ≤ F ⟨r.val-1, by omega⟩ := by
  obtain ⟨G,hG⟩ := X.property
  have he : PartialFlag.ofComplete 0 G = X := Subtype.ext hG
  have hm : readEntry X i ≤ readEntry X (i+1) := by
    rw [readEntry_complete X G he i (by omega), readEntry_complete X G he _ (by omega)]
    exact G.strictMono_space.monotone (Fin.le_def.mpr (by simp))
  have hd : finrank K (readEntry X (i+1)) = 2*(i+1) := by
    rw [readEntry_complete X G he _ (by omega), G.finrank_space]
  unfold Next
  simp only [hm, hd, true_and]
  rw [show 2*k+1-2*(i+1) = r.val by omega,
    readEntry_of X _ r.rev (by rw [Fin.val_rev]; omega),
    spaceAt_of F _ (by omega), spaceAt_of F _ (by omega), spaceAt_of F _ (by omega)]

def toSegment (F : Plan K k) (X : {X : E K k // forcedRanks F X}) : Segment F k where
  entry := readEntry X.val
  start := by
    obtain ⟨G,hG⟩ := X.val.property
    have he : PartialFlag.ofComplete 0 G = X.val := Subtype.ext hG
    rw [readEntry_complete _ G he 0 (by omega)]
    exact G.space_zero
  later i hi := dif_neg (by omega)
  step i hi := by
    let r : Fin (2*k+1+1) := ⟨2*k+1-2*(i+1), by omega⟩
    have hr : r.val < 2*k+1 := by dsimp [r]; omega
    apply (rank_test F X.val r hr i hi (by dsimp [r]; omega)).mpr
    exact X.property r (by dsimp [r]; omega) hr

theorem toSegment_injective (F : Plan K k) : Function.Injective (toSegment F) := by
  intro X Y he
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j.val % 2 = 0
  · rw [← readEntry_of X.val (j.val / 2) j (by omega),
        ← readEntry_of Y.val (j.val / 2) j (by omega)]
    exact congrArg (fun s : Segment F k => s.entry (j.val/2)) he
  · rw [partialFlag_space_eq_bot_of_mod_ne X.val j hj,
        partialFlag_space_eq_bot_of_mod_ne Y.val j hj]


/-- Representability introduces no extra multiplicity. For existence,
fill each rank-two interval arbitrarily and use the whole space at the
last odd rank. Forgetting the odd ranks recovers the given segment. -/
theorem segment_completion (F : Plan K k) (s : Segment F k) :
    ∃ X : E K k, ∀ i, readEntry X i = s.entry i := by
  have hex (i : Fin k) : Nonempty (IntermediateSubspace (s.entry i.val) (s.entry (i.val+1))) := by
    have hc : 0 < Nat.card (IntermediateSubspace (s.entry i.val) (s.entry (i.val+1))) := by
      rw [natCard_intermediate_eq (s.step i.val i.isLt).1 (by
        rw [s.rank _ (by omega), s.rank _ (by omega)]
        omega)]
      omega
    exact (Nat.card_pos_iff.mp hc).1
  let M (i : Fin k) := Classical.choice (hex i)
  let B (i : ℕ) : Sub K k := if hi : i < k then (M ⟨i,hi⟩).space else ⊤
  have hlo (i : ℕ) : s.entry i ≤ B i := by
    by_cases hi : i < k
    · unfold B
      rw [dif_pos hi]
      exact (M ⟨i,hi⟩).lower
    · unfold B
      rw [dif_neg hi]
      exact le_top
  have hup (i : ℕ) (hi : i < k) : B i ≤ s.entry (i+1) := by
    unfold B
    rw [dif_pos hi]
    exact (M ⟨i,hi⟩).upper
  have hrank (i : ℕ) (hi : i ≤ k) : finrank K (B i) = 2*i+1 := by
    unfold B
    by_cases hi' : i < k
    · rw [dif_pos hi', (M ⟨i,hi'⟩).finrank_space, s.rank i hi]
    · rw [dif_neg hi', finrank_top]
      simp [Space, show i = k by omega]
  let S (j : Fin (2*k+1+1)) : Sub K k :=
    if j.val % 2 = 0 then s.entry (j.val / 2) else B (j.val / 2)
  have hdim (j : Fin (2*k+1+1)) : finrank K (S j) = j.val := by
    unfold S
    by_cases hj : j.val % 2 = 0
    · rw [if_pos hj, s.rank _ (by omega)]
      omega
    · rw [if_neg hj, hrank _ (by omega)]
      omega
  have hstep (j : Fin (2*k+1)) : S j.castSucc ≤ S j.succ := by
    simp only [S, Fin.val_castSucc, Fin.val_succ]
    by_cases hj : j.val % 2 = 0
    · rw [if_pos hj, if_neg (by omega : (j.val+1)%2 ≠ 0),
        show (j.val+1)/2 = j.val/2 by omega]
      exact hlo _
    · rw [if_neg hj, if_pos (by omega : (j.val+1)%2 = 0),
        show (j.val+1)/2 = j.val/2 + 1 by omega]
      exact hup _ (by omega)
  have hz : S 0 = ⊥ := by simp [S, s.start]
  have hl : S (Fin.last (2*k+1)) = ⊤ := by
    simp only [S, Fin.val_last]
    rw [if_neg (by omega : (2*k+1)%2 ≠ 0), show (2*k+1)/2=k by omega]
    simp [B]
  let G := completeFlagOfRankedSpaces S hdim hstep hz hl
  refine ⟨PartialFlag.ofComplete 0 G, fun i => ?_⟩
  by_cases hi : i ≤ k
  · rw [readEntry_complete _ G rfl i hi]
    change S ⟨2*i, by omega⟩ = _
    simp [S]
  · unfold readEntry
    rw [dif_neg hi, s.later i (by omega)]

theorem toSegment_surjective (F : Plan K k) : Function.Surjective (toSegment F) := by
  intro s
  obtain ⟨X,hX⟩ := segment_completion F s
  have hf : forcedRanks F X := by
    intro r hp hr
    let i := (2*k+1-r.val)/2-1
    have hi : i < k := by unfold i; omega
    apply (rank_test F X r hr i hi (by unfold i; omega)).mp
    rw [hX, hX]
    exact s.step i hi
  exact ⟨⟨X,hf⟩, Segment.ext hX⟩

theorem card_eq_segments (F : Plan K k) :
    Nat.card {X : E K k // forcedRanks F X} = Nat.card (Segment F k) :=
  Nat.card_congr (Equiv.ofBijective (toSegment F)
    ⟨toSegment_injective F, toSegment_surjective F⟩)

end NCG.Fold.LineCount
