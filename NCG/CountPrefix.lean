import NCG.ForcedRanks

/-!
# Counting the prefixes used in Lemma 4.5

The j-th entry of a prefix X is its space of rank 2j.  The entries past
the last chosen rank are set to zero, so that a prefix has no free
coordinates apart from the spaces being counted.  At the end we recover
an actual even flag in the representation used by the rest of the proof.
-/

open DegreeDiameter Module

namespace NCG.Fold.LineCount

variable {K : Type} [Field K] {k : ℕ}

abbrev Plan (K : Type) [Field K] (k : ℕ) :=
  CompleteFlag K (Space K (2*k+1)) (2*k+1)

abbrev Sub (K : Type) [Field K] (k : ℕ) :=
  Submodule K (Space K (2*k+1))

/-- The subspace at rank r. All uses below are within the original range. -/
def spaceAt (F : Plan K k) (r : ℕ) : Sub K k := F ⟨min r (2*k+1), by omega⟩

theorem spaceAt_rank (F : Plan K k) (r : ℕ) (h : r ≤ 2*k+1) :
    finrank K (spaceAt F r) = r := by
  unfold spaceAt
  rw [F.finrank_space]
  exact min_eq_left h

theorem spaceAt_mono (F : Plan K k) : Monotone (spaceAt F) := by
  intro a b hab
  exact F.strictMono_space.monotone (Fin.le_def.mpr (min_le_min_right _ hab))

/-- A legal next space at rank b = 2(j+1), including (13) at r = h-b. -/
def Next (F : Plan K k) (j : ℕ) (U X : Sub K k) : Prop :=
  let b := 2*(j+1)
  let r := 2*k+1-b
  let L := X ⊓ spaceAt F (r+1)
  U ≤ X ∧ finrank K X = b ∧ finrank K L = 1 ∧ L ≤ spaceAt F r ∧
    ¬ L ≤ spaceAt F (r-1)

structure Segment (F : Plan K k) (m : ℕ) where
  entry : ℕ → Sub K k
  start : entry 0 = ⊥
  later : ∀ i, m < i → entry i = ⊥
  step : ∀ i, i < m → Next F i (entry i) (entry (i+1))

namespace Segment

variable {F : Plan K k} {m : ℕ}

@[ext] theorem ext {s t : Segment F m} (h : ∀ i, s.entry i = t.entry i) :
    s = t := by
  have he : s.entry = t.entry := funext h
  cases s
  cases t
  cases he
  rfl

instance [Finite K] : Finite (Segment F m) := by
  letI : Finite (Sub K k) :=
    Finite.of_injective (fun U : Sub K k ↦ (U : Set (Space K (2*k+1))))
      SetLike.coe_injective
  let f (s : Segment F m) (i : Fin (m+1)) := s.entry i.val
  apply Finite.of_injective f
  intro s t he
  apply ext
  intro i
  by_cases hi : i ≤ m
  · exact congrFun he ⟨i, by omega⟩
  · rw [s.later i (by omega), t.later i (by omega)]

instance : Unique (Segment F 0) where
  default := ⟨fun _ => ⊥, rfl, fun _ _ => rfl, fun i hi => by omega⟩
  uniq s := by
    apply ext
    intro i
    change s.entry i = ⊥
    by_cases hi : i = 0
    · rw [hi, s.start]
    · exact s.later i (by omega)

theorem rank (s : Segment F m) (i : ℕ) (hi : i ≤ m) :
    finrank K (s.entry i) = 2*i := by
  cases i with
  | zero => simp [s.start]
  | succ i => exact (s.step i (by omega)).2.1

/-- After one valid extension at rank b, the line missed the preceding
space of rank r-1. Thus X_b has zero intersection with that space. -/
theorem disjoint (s : Segment F m) (hm : m < k) :
    s.entry m ⊓ spaceAt F (2*k+1-2*(m+1)+1) = ⊥ := by
  cases m with
  | zero => rw [s.start, bot_inf_eq]
  | succ j =>
    let r := 2*k+1-2*(j+1)
    have h : 2*k+1-2*(j+1+1)+1 = r-1 := by unfold r; omega
    rw [h]
    have hn := s.step j (by omega)
    let L := s.entry (j+1) ⊓ spaceAt F (r+1)
    have hdim : finrank K L = 1 := hn.2.2.1
    have hnot : ¬ L ≤ spaceAt F (r-1) := hn.2.2.2.2
    have hlt : s.entry (j+1) ⊓ spaceAt F (r-1) < L := by
      refine lt_of_le_of_ne (inf_le_inf_left _ (spaceAt_mono F (by omega : r-1 ≤ r+1))) ?_
      intro he
      exact hnot (he.symm.le.trans inf_le_right)
    exact (Submodule.isAtom_iff_finrank_eq_one.mpr hdim).2 _ hlt

/-- The prefix through rank 2m. -/
def drop (s : Segment F (m+1)) : Segment F m where
  entry i := if i ≤ m then s.entry i else ⊥
  start := by simp [s.start]
  later i hi := if_neg (by omega)
  step i hi := by
    rw [if_pos (by omega : i ≤ m), if_pos (by omega : i+1 ≤ m)]
    exact s.step i (by omega)

def append (s : Segment F m) (X : {X : Sub K k // Next F m (s.entry m) X}) :
    Segment F (m+1) where
  entry i := if i = m+1 then X.1 else s.entry i
  start := by simp [s.start]
  later i hi := by rw [if_neg (by omega : i ≠ m+1), s.later i (by omega)]
  step i hi := by
    rw [if_neg (by omega : i ≠ m+1)]
    by_cases h : i = m
    · subst i
      rw [if_pos rfl]
      exact X.property
    · rw [if_neg (by omega : i+1 ≠ m+1)]
      exact s.step i (by omega)

@[simp] theorem drop_append (s : Segment F m) (X : {X : Sub K k // Next F m (s.entry m) X}) :
    (s.append X).drop = s := by
  apply ext
  intro i
  change (if i ≤ m then (if i = m+1 then X.1 else s.entry i) else ⊥) = _
  by_cases hi : i ≤ m
  · rw [if_pos hi, if_neg (by omega : i ≠ m+1)]
  · rw [if_neg hi, s.later i (by omega)]

private theorem heq_of_extension {s t : Segment F m} (e : s = t)
    {x : {Y : Sub K k // Next F m (s.entry m) Y}}
    {y : {Y : Sub K k // Next F m (t.entry m) Y}}
    (h : x.val = y.val) : HEq x y := by
  subst t
  exact heq_of_eq (Subtype.ext h)

/-- Forgetting the last entry and then restoring it is an exact enumeration. -/
def splitLast (F : Plan K k) (m : ℕ) :
    Segment F (m+1) ≃ Σ s : Segment F m, {X : Sub K k // Next F m (s.entry m) X} where
  toFun s := ⟨s.drop, s.entry (m+1), by
    have he : s.drop.entry m = s.entry m := if_pos le_rfl
    rw [he]
    exact s.step m (by omega)⟩
  invFun z := z.1.append z.2
  left_inv s := by
    apply ext
    intro i
    change (if i = m+1 then s.entry (m+1) else (if i ≤ m then s.entry i else ⊥)) = _
    by_cases hi : i = m+1
    · rw [hi, if_pos rfl]
    rw [if_neg hi]
    by_cases h : i ≤ m
    · rw [if_pos h]
    · rw [if_neg h, s.later i (by omega)]
  right_inv := by
    rintro ⟨s,X⟩
    refine Sigma.ext (drop_append s X) ?_
    apply heq_of_extension (drop_append s X)
    change (if m+1 = m+1 then X.1 else s.entry (m+1)) = X.1
    exact if_pos rfl

end Segment

end NCG.Fold.LineCount

