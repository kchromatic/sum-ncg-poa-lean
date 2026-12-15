import NCG.OverlapSpace
import DegreeDiameter.CompletionCount
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# One-step geometry and steering toward or away from a fixed target

These are direct statements of the two steering lemmas in the manuscript.
The overlap proof uses an equivalent local barrier test in OverlapSpace.
In this file a finite trace records the spaces at both endpoint ranks and
at exactly the retained parity of each time. The update comparisons always
use the two old ranks adjacent to a new one.
-/

open Module DegreeDiameter NCG.FlagCount

namespace NCG.Steering

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {R S A U B : Submodule K V}

theorem distance_range (R U : Submodule K V) :
    Nat.dist (finrank K U) (finrank K R) ≤ delta R U ∧
    delta R U ≤ finrank K V - Nat.dist (finrank K U) (finrank K V - finrank K R) ∧
    (delta R U = finrank K V ↔
      finrank K U = finrank K V - finrank K R ∧ U ⊓ R = ⊥) := by
  have ha := Submodule.finrank_sup_add_finrank_inf_eq U R
  have hb := Submodule.finrank_mono (inf_le_left : U ⊓ R ≤ U)
  have hc := Submodule.finrank_mono (inf_le_right : U ⊓ R ≤ R)
  have hd := (U ⊔ R).finrank_le
  have he := R.finrank_le
  rw [← Submodule.finrank_eq_zero]
  unfold Nat.dist delta
  omega

theorem unit_change (R : Submodule K V) (ha : A ≤ U)
    (hu : finrank K U = finrank K A + 1) :
    Nat.dist (delta R U) (delta R A) = 1 := by
  have ha' := Submodule.finrank_sup_add_finrank_inf_eq A R
  have hu' := Submodule.finrank_sup_add_finrank_inf_eq U R
  have hi := Submodule.finrank_mono (inf_le_inf ha (le_refl R))
  have hs := Submodule.finrank_mono (sup_le_sup ha (le_refl R))
  have hx := Submodule.finrank_mono (show A ⊓ R ≤ A ⊔ R from inf_le_left.trans le_sup_left)
  have hy := Submodule.finrank_mono (show U ⊓ R ≤ U ⊔ R from inf_le_left.trans le_sup_left)
  unfold Nat.dist delta
  omega

/-- At a tie, the forced join is itself a legal intermediate space. -/
theorem join_rank (hab : A ≤ B) (hf : finrank K B = finrank K A + 2)
    (ht : delta R A = delta R B) :
    finrank K ↑(A ⊔ (B ⊓ R)) = finrank K A + 1 := by
  have ha := Submodule.finrank_sup_add_finrank_inf_eq A R
  have hb := Submodule.finrank_sup_add_finrank_inf_eq B R
  have hc := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊓ R)
  rw [← inf_assoc, inf_of_le_left hab] at hc
  have hx := Submodule.finrank_mono (show A ⊓ R ≤ A ⊔ R from inf_le_left.trans le_sup_left)
  have hy := Submodule.finrank_mono (show B ⊓ R ≤ B ⊔ R from inf_le_left.trans le_sup_left)
  unfold delta at ht
  omega

theorem descend_iff (ha : A ≤ U) (hb : U ≤ B) (hu : finrank K U = finrank K A + 1)
    (hf : finrank K B = finrank K A + 2) (ht : delta R A = delta R B) :
    delta R U + 1 = delta R A ↔ U = A ⊔ (B ⊓ R) := by
  have heA := Submodule.finrank_sup_add_finrank_inf_eq A R
  have heB := Submodule.finrank_sup_add_finrank_inf_eq B R
  have heU := Submodule.finrank_sup_add_finrank_inf_eq U R
  have hx := Submodule.finrank_mono (show A ⊓ R ≤ A ⊔ R from inf_le_left.trans le_sup_left)
  have hy := Submodule.finrank_mono (show B ⊓ R ≤ B ⊔ R from inf_le_left.trans le_sup_left)
  have hz := Submodule.finrank_mono (show U ⊓ R ≤ U ⊔ R from inf_le_left.trans le_sup_left)
  have he : delta R U + 1 = delta R A ↔ finrank K ↑(U ⊓ R) = finrank K ↑(B ⊓ R) := by
    unfold delta at ht ⊢
    omega
  rw [he]
  constructor
  · intro hn
    have hu' := Submodule.eq_of_le_of_finrank_eq (inf_le_inf hb (le_refl R)) hn
    have hle : A ⊔ (B ⊓ R) ≤ U := sup_le ha (hu'.symm.le.trans inf_le_left)
    exact (Submodule.eq_of_le_of_finrank_eq hle ((join_rank (ha.trans hb) hf ht).trans hu.symm)).symm
  · intro hj
    have hle : B ⊓ R ≤ U := le_sup_right.trans hj.symm.le
    rw [le_antisymm (inf_le_inf hb (le_refl R)) (le_inf hle inf_le_right)]

/-- Lemma 4.1. The unique lower-distance option is identified explicitly.
All alternatives are at the higher distance. -/
theorem one_step (R : Submodule K V) (hab : A ≤ B)
    (hf : finrank K B = finrank K A + 2) :
    (∀ M : IntermediateSubspace A B,
      Nat.dist (delta R M.space) (delta R A) = 1 ∧
      Nat.dist (delta R M.space) (delta R B) = 1) ∧
    (delta R A = delta R B →
      ∃ M : IntermediateSubspace A B, M.space = A ⊔ (B ⊓ R) ∧
        delta R M.space + 1 = delta R A ∧
        ∀ N : IntermediateSubspace A B, N ≠ M → delta R N.space = delta R A + 1) := by
  constructor
  · intro M
    refine ⟨unit_change R M.lower M.finrank_space, ?_⟩
    rw [Nat.dist_comm]
    exact unit_change R M.upper (by rw [hf,M.finrank_space])
  · intro ht
    let M : IntermediateSubspace A B :=
      ⟨A ⊔ (B ⊓ R), le_sup_left, sup_le hab inf_le_left, join_rank hab hf ht⟩
    refine ⟨M, rfl, (descend_iff M.lower M.upper M.finrank_space hf ht).mpr rfl, ?_⟩
    intro N hne
    have hu := unit_change R N.lower N.finrank_space
    have hh : delta R N.space + 1 ≠ delta R A :=
      fun h ↦ hne (IntermediateSubspace.ext ((descend_iff N.lower N.upper N.finrank_space hf ht).mp h))
    unfold Nat.dist at hu
    omega

/-- Over a finite field the multiplicities of the two distances are 1 and q. -/
theorem option_counts [Finite K] [Finite V] (hab : A ≤ B)
    (hf : finrank K B = finrank K A + 2) (ht : delta R A = delta R B) :
    Nat.card {M : IntermediateSubspace A B // delta R M.space + 1 = delta R A} = 1 ∧
    Nat.card {M : IntermediateSubspace A B // delta R M.space = delta R A + 1} = Nat.card K := by
  classical
  obtain ⟨M,_,hm,halt⟩ := (one_step R hab hf).2 ht
  have h₁ (N : IntermediateSubspace A B) : delta R N.space + 1 = delta R A ↔ N = M := by
    by_cases h : N = M
    · simpa [h] using hm
    · have := halt N h
      exact iff_of_false (by omega) h
  have h₂ (N : IntermediateSubspace A B) : delta R N.space = delta R A + 1 ↔ ¬ N = M := by
    by_cases h : N = M
    · subst N
      exact iff_of_false (by omega) (by simp)
    · exact iff_of_true (halt N h) h
  letI : Fintype (IntermediateSubspace A B) := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.subtypeEquivRight h₁), Nat.card_congr (Equiv.subtypeEquivRight h₂)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_eq,
    Nat.card_eq_fintype_card (α := {N : IntermediateSubspace A B // ¬N = M}),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, natCard_intermediate_eq hab hf]
  simp

/-- Nested target spaces cannot impose conflicting descending choices. -/
theorem nested (hab : A ≤ B) (hf : finrank K B = finrank K A + 2)
    (hrs : R ≤ S) (hr : delta R A = delta R B) (hs : delta S A = delta S B) :
    A ⊔ (B ⊓ R) = A ⊔ (B ⊓ S) :=
  Submodule.eq_of_le_of_finrank_eq (sup_le_sup (le_refl A) (inf_le_inf (le_refl B) hrs))
    ((join_rank hab hf hr).trans (join_rank hab hf hs).symm)


def takes (R A U B : Submodule K V) : Prop :=
  delta R A = delta R B → U = A ⊔ (B ⊓ R)

def avoids (R A U B : Submodule K V) : Prop :=
  delta R A = delta R B → U ≠ A ⊔ (B ⊓ R)

/-- An arbitrary chain of targets can be served simultaneously at each
new rank. If no target imposes a choice, any intermediate space works. -/
theorem joint_choice [Finite K] [Finite V] {ι : Type} (targets : ι → Submodule K V)
    (chain : ∀ i j, targets i ≤ targets j ∨ targets j ≤ targets i)
    (hab : A ≤ B) (hf : finrank K B = finrank K A + 2) :
    ∃ M : IntermediateSubspace A B, ∀ i, takes (targets i) A M.space B := by
  by_cases h : ∃ i, delta (targets i) A = delta (targets i) B
  · obtain ⟨i,hi⟩ := h
    obtain ⟨M,hm,_⟩ := (one_step (targets i) hab hf).2 hi
    refine ⟨M, ?_⟩
    intro j hj
    rcases chain i j with hij|hji
    · exact hm.trans (nested hab hf hij hi hj)
    · exact hm.trans (nested hab hf hji hj hi).symm
  · have hc : 0 < Nat.card (IntermediateSubspace A B) := by
      rw [natCard_intermediate_eq hab hf]
      omega
    obtain ⟨M⟩ := (Nat.card_pos_iff.mp hc).1
    exact ⟨M, fun i hi ↦ (h ⟨i,hi⟩).elim⟩

/-- The two update rules agree when the parent distances differ. -/
theorem updates (R : Submodule K V) (ha : A ≤ U) (hb : U ≤ B)
    (hu : finrank K U = finrank K A + 1) (hf : finrank K B = finrank K A + 2) :
    (takes R A U B → delta R U + 1 = max (delta R A) (delta R B)) ∧
    (avoids R A U B → delta R U = min (delta R A) (delta R B) + 1) := by
  have hx := unit_change R ha hu
  have hy := unit_change R hb (by omega)
  unfold Nat.dist at hx hy
  by_cases ht : delta R A = delta R B
  · constructor
    · intro h
      have := (descend_iff ha hb hu hf ht).mpr (h ht)
      omega
    · intro h
      have hn := mt (descend_iff ha hb hu hf ht).mp (h ht)
      omega
  · constructor <;> intro _ <;> omega

/-- The common recurrence for the two functions f of the paper. -/
theorem recurrence (R : Submodule K V) (ha : A ≤ U) (hb : U ≤ B)
    (hu : finrank K U = finrank K A + 1) (hf : finrank K B = finrank K A + 2) :
    (takes R A U B → delta R U + 1 = max (delta R A) (delta R B)) ∧
    (avoids R A U B → finrank K V - delta R U + 1 =
      max (finrank K V - delta R A) (finrank K V - delta R B)) := by
  have h := updates R ha hb hu hf
  refine ⟨h.1, fun h' ↦ ?_⟩
  have := h.2 h'
  have := (distance_range R U).2.1
  omega

/-- Time zero has parity p (only its residue matters). -/
def interiorRank (h p t j : ℕ) : Prop := 0 < j ∧ j < h ∧ j%2 = (p+t)%2

def retained (h p t j : ℕ) : Prop := j = 0 ∨ j = h ∨ interiorRank h p t j

/-- Alternating partial flags up to an arbitrary finite horizon. Unretained
entries of the array are ignored. Both endpoints are always included. -/
structure Trace (K V : Type) [Field K] [AddCommGroup V] [Module K V] (h p T : ℕ) where
  dim : finrank K V = h
  space : ℕ → ℕ → Submodule K V
  zero : ∀ t, t ≤ T → space t 0 = ⊥
  last : ∀ t, t ≤ T → space t h = ⊤
  rank : ∀ t, t ≤ T → ∀ j, retained h p t j → finrank K (space t j) = j
  chain : ∀ t, t < T → ∀ j, interiorRank h p (t+1) j →
    space t (j-1) ≤ space (t+1) j ∧ space (t+1) j ≤ space t (j+1)

variable {h p T : ℕ}

/-- The requested geometric rule applies to every new interior rank. -/
def Trace.follows (F : Trace K V h p T)
    (rule : Submodule K V → Submodule K V → Submodule K V → Prop) : Prop :=
  ∀ t, t < T → ∀ j, interiorRank h p (t+1) j →
    rule (F.space t (j-1)) (F.space (t+1) j) (F.space t (j+1))

theorem neighbors {t j : ℕ} (hj : interiorRank h p (t+1) j) :
    retained h p t (j-1) ∧ retained h p t (j+1) := by
  unfold retained interiorRank at *
  omega

theorem Trace.update (F : Trace K V h p T) (R : Submodule K V)
    {t j : ℕ} (ht : t < T) (hj : interiorRank h p (t+1) j) :
    (F.follows (takes R) →
      delta R (F.space (t+1) j) + 1 =
      max (delta R (F.space t (j-1))) (delta R (F.space t (j+1)))) ∧
    (F.follows (avoids R) →
      h - delta R (F.space (t+1) j) + 1 =
      max (h - delta R (F.space t (j-1))) (h - delta R (F.space t (j+1)))) := by
  obtain ⟨ha,hb⟩ := F.chain t ht j hj
  obtain ⟨h₁,h₂⟩ := neighbors hj
  have hlo := F.rank t ht.le _ h₁
  have hhi := F.rank t ht.le _ h₂
  have hm := F.rank (t+1) ht j (.inr (.inr hj))
  have hjp := hj.1
  have rules := recurrence R ha hb (by omega) (by omega)
  rw [F.dim] at rules
  exact ⟨fun h ↦ rules.1 (h t ht j hj), fun h ↦ rules.2 (h t ht j hj)⟩

/-- Induction that proves both parts of Lemma 4.2. The rank barrier is
the ordinary absolute difference of two natural numbers. -/
theorem envelope (f : ℕ → ℕ → ℕ) (b c : ℕ) (hb : b ≤ h)
    (hzero : ∀ t ≤ T, f t 0 = b) (hlast : ∀ t ≤ T, f t h = h-b)
    (hint : ∀ j, interiorRank h p 0 j → f 0 j ≤ c)
    (hstep : ∀ t, t < T → ∀ j, interiorRank h p (t+1) j →
      f (t+1) j + 1 = max (f t (j-1)) (f t (j+1))) :
    ∀ t ≤ T, ∀ j, retained h p t j → f t j ≤ max (Nat.dist j b) (c-t) := by
  intro t
  induction t with
  | zero =>
    intro ht j hj
    rcases hj with rfl|rfl|hi
    · rw [hzero _ ht]; simp [Nat.dist]
    · rw [hlast _ ht]; unfold Nat.dist; omega
    · exact (hint j hi).trans (le_max_right _ _)
  | succ t ih =>
    intro ht j hj
    rcases hj with rfl|rfl|hi
    · rw [hzero _ ht]; simp [Nat.dist]
    · rw [hlast _ ht]; unfold Nat.dist; omega
    · have hrec := hstep t ht j hi
      have h₁ := ih (by omega) _ (neighbors hi).1
      have h₂ := ih (by omega) _ (neighbors hi).2
      unfold Nat.dist at h₁ h₂ ⊢
      omega


theorem toward_nat (F : Trace K V h p T) (R : Submodule K V) (c : ℕ)
    (htake : F.follows (takes R))
    (hstart : ∀ j, interiorRank h p 0 j → delta R (F.space 0 j) ≤ c) :
    ∀ t ≤ T, ∀ j, retained h p t j →
      delta R (F.space t j) ≤ max (Nat.dist j (finrank K R)) (c-t) := by
  refine envelope (fun t j ↦ delta R (F.space t j)) (finrank K R) c
    (R.finrank_le.trans F.dim.le) ?_ ?_ hstart ?_
  · intro t ht
    rw [F.zero t ht, delta, bot_sup_eq, bot_inf_eq, finrank_bot, Nat.sub_zero]
  · intro t ht
    rw [F.last t ht, delta, top_sup_eq, top_inf_eq, finrank_top, F.dim]
  · intro t ht j hj
    exact (F.update R ht hj).1 htake

theorem away_nat (F : Trace K V h p T) (R : Submodule K V) (c : ℕ)
    (havoid : F.follows (avoids R))
    (hstart : ∀ j, interiorRank h p 0 j → h-c ≤ delta R (F.space 0 j)) :
    ∀ t ≤ T, ∀ j, retained h p t j →
      h - delta R (F.space t j) ≤ max (Nat.dist j (h - finrank K R)) (c-t) := by
  refine envelope (fun t j ↦ h - delta R (F.space t j)) (h-finrank K R) c
    (Nat.sub_le _ _) ?_ ?_ ?_ ?_
  · intro t ht
    rw [F.zero t ht, delta, bot_sup_eq, bot_inf_eq, finrank_bot, Nat.sub_zero]
  · intro t ht
    rw [F.last t ht, delta, top_sup_eq, top_inf_eq, finrank_top, F.dim]
  · intro j hj
    have := hstart j hj
    omega
  · intro t ht j hj
    exact (F.update R ht hj).2 havoid

private theorem cast_bound {x a t : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ≤ max a (⌊c⌋₊ - t)) : (x : ℝ) ≤ max (a : ℝ) (c-t) := by
  by_cases ha : x ≤ a
  · exact (Nat.cast_le.mpr ha).trans (le_max_left _ _)
  have he : x+t ≤ ⌊c⌋₊ := by omega
  have he' : (x:ℝ) + t ≤ c := by
    rw [← Nat.cast_add]
    exact (Nat.cast_le.mpr he).trans (Nat.floor_le hc)
  exact (le_sub_iff_add_le.mpr he').trans (le_max_right _ _)

/-- Lemma 4.2(a). The constant can be any nonnegative real. -/
theorem toward (F : Trace K V h p T) (R : Submodule K V) {c : ℝ} (hc : 0 ≤ c)
    (htake : F.follows (takes R))
    (hstart : ∀ j, interiorRank h p 0 j → (delta R (F.space 0 j) : ℝ) ≤ c) :
    ∀ t ≤ T, ∀ j, retained h p t j →
      (delta R (F.space t j) : ℝ) ≤ max (Nat.dist j (finrank K R) : ℝ) (c-t) := by
  intro t ht j hj
  exact cast_bound hc (toward_nat F R ⌊c⌋₊ htake (fun i hi ↦ Nat.le_floor (hstart i hi)) t ht j hj)

/-- Lemma 4.2(b). All subtractions involving the constant are real-valued. -/
theorem away (F : Trace K V h p T) (R : Submodule K V) {c : ℝ} (hc : 0 ≤ c)
    (havoid : F.follows (avoids R))
    (hstart : ∀ j, interiorRank h p 0 j → (h:ℝ)-c ≤ delta R (F.space 0 j)) :
    ∀ t ≤ T, ∀ j, retained h p t j →
      (h:ℝ) - max (Nat.dist j (h - finrank K R) : ℝ) (c-t) ≤ delta R (F.space t j) := by
  have hd (t j : ℕ) : delta R (F.space t j) ≤ h :=
    (distance_range R _).2.1.trans ((Nat.sub_le _ _).trans F.dim.le)
  have hi (j : ℕ) (hj : interiorRank h p 0 j) : h-⌊c⌋₊ ≤ delta R (F.space 0 j) := by
    have hh : h - delta R (F.space 0 j) ≤ ⌊c⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (hd 0 j)]
      linarith only [hstart j hj]
    omega
  intro t ht j hj
  have hf := cast_bound hc (away_nat F R ⌊c⌋₊ havoid hi t ht j hj)
  rw [Nat.cast_sub (hd t j)] at hf
  linarith only [hf]

end NCG.Steering
