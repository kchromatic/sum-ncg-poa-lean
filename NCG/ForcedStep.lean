import NCG.ExactCount
import NCG.ForcedRanks
import NCG.Incidence
import NCG.TransferWalk

/-!
# Uniqueness of the first step

Fix a completion F of the starting even flag. A destination can force its
odd part precisely when the test at each rank singles out F's middle
space. We first prove the local statement, then justify changing just one
rank while leaving all the other incidence tests unchanged.
-/

open DegreeDiameter Module

namespace NCG.Fold

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {n k : ℕ}

/-- Only B works between A and C if and only if the intersection in C
is a line contained in B and not contained in A. The forward proof uses
a second middle space disjoint from X to bound the dimension by one. -/
theorem unique_middle_iff {A B C : Submodule K V} (X : Submodule K V)
    (hab : A ≤ B) (hbc : B ≤ C) (db : finrank K B = finrank K A + 1)
    (dc : finrank K C = finrank K B + 1) :
    (X ⊓ B ≠ ⊥ ∧ ∀ J : Submodule K V, A ≤ J → J ≤ C →
      finrank K J = finrank K B → X ⊓ J ≠ ⊥ → J = B) ↔
    finrank K (X ⊓ C : Submodule K V) = 1 ∧ X ⊓ C ≤ B ∧ ¬ X ⊓ C ≤ A := by
  have mono : X ⊓ B ≤ X ⊓ C := inf_le_inf_left _ hbc
  constructor
  · rintro ⟨hit, unique⟩
    have lt : B < C := lt_of_le_of_ne hbc (by intro h; rw [h] at dc; omega)
    obtain ⟨z, zc, zb⟩ := SetLike.exists_of_lt lt
    let J := A ⊔ Submodule.span K {z}
    have aj : A ≤ J := le_sup_left
    have jc : J ≤ C := sup_le (hab.trans hbc) ((Submodule.span_singleton_le_iff_mem ..).mpr zc)
    have dj : finrank K J = finrank K B :=
      (Submodule.finrank_sup_span_singleton (show z ∉ A from fun h => zb (hab h))).trans db.symm
    have miss : X ⊓ J = ⊥ := by
      by_contra h
      have zj : z ∈ J := (Submodule.span_singleton_le_iff_mem z J).mp le_sup_right
      exact zb (unique J aj jc dj h ▸ zj)
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ C) J
    have bound := Submodule.finrank_mono (show (X ⊓ C) ⊔ J ≤ C from sup_le inf_le_right jc)
    rw [inf_assoc, inf_eq_right.mpr jc, miss, finrank_bot] at eq
    have pos := mt Submodule.finrank_eq_zero.mp hit
    have le := Submodule.finrank_mono mono
    have same := Submodule.eq_of_le_of_finrank_eq mono (by omega)
    refine ⟨by omega, same ▸ inf_le_right (a := X) (b := B), ?_⟩
    intro ha
    apply hit
    exact eq_bot_iff.mpr ((le_inf inf_le_left ((mono.trans ha).trans aj)).trans miss.le)
  · rintro ⟨one, hb, ha⟩
    constructor
    · have eq := le_antisymm mono (le_inf inf_le_left hb)
      rw [eq, ne_eq, ← Submodule.finrank_eq_zero, one]
      decide
    intro J aj jc dj hit
    have le : X ⊓ J ≤ X ⊓ C := inf_le_inf_left _ jc
    have pos := mt Submodule.finrank_eq_zero.mp hit
    have dim := Submodule.finrank_mono le
    have eq := Submodule.eq_of_le_of_finrank_eq le (by omega)
    have strict : A < A ⊔ (X ⊓ C) := lt_of_le_of_ne le_sup_left (fun h => ha (le_sup_right.trans h.ge))
    have lower := Submodule.finrank_lt_finrank_of_lt strict
    have ub : A ⊔ (X ⊓ C) ≤ B := sup_le hab hb
    have uj : A ⊔ (X ⊓ C) ≤ J := sup_le aj (eq.ge.trans inf_le_right)
    have upper := Submodule.finrank_mono ub
    exact (Submodule.eq_of_le_of_finrank_eq uj (by omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq ub (by omega))


omit [FiniteDimensional K V] in
/-- Change a single interior space. Strictness follows from monotonicity
and the prescribed ranks. -/
private theorem replace_one (F : CompleteFlag K V n) (r : Fin (n+1))
    (hr : 0 < r.val) (hr' : r.val < n) (J : Submodule K V)
    (lo : F ⟨r.val-1, by omega⟩ ≤ J) (hi : J ≤ F ⟨r.val+1, by omega⟩)
    (d : finrank K J = finrank K (F r)) :
    ∃ G : CompleteFlag K V n, G r = J ∧ ∀ i, i ≠ r → G i = F i := by
  let f (i : Fin (n+1)) := if i = r then J else F i
  have rank (i : Fin (n+1)) : finrank K (f i) = i.val := by
    by_cases h : i = r
    · subst i; rw [show f r = J from if_pos rfl, d, F.finrank_space]
    · rw [show f i = F i from if_neg h, F.finrank_space]
  have mono : StrictMono f := by
    intro i j hij
    have le : f i ≤ f j := by
      by_cases h : i = r
      · subst i
        simp only [f, if_true, if_neg (ne_of_gt hij)]
        exact hi.trans (F.strictMono_space.monotone (by simp only [Fin.le_def]; omega))
      by_cases h' : j = r
      · subst j
        simp only [f, if_neg h, if_true]
        exact (F.strictMono_space.monotone (by simp only [Fin.le_def]; omega)).trans lo
      simp only [f, if_neg h, if_neg h']
      exact (F.strictMono_space hij).le
    apply lt_of_le_of_ne le
    intro he
    have eq := rank i
    rw [he, rank] at eq
    omega
  refine ⟨{ space := f, strictMono_space := mono, finrank_space := rank
            space_zero := ?_, space_last := ?_ }, if_pos rfl, fun _ h => if_neg h⟩
  · exact (if_neg (show (0 : Fin (n+1)) ≠ r by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega)).trans F.space_zero
  · exact (if_neg (show Fin.last n ≠ r by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega)).trans
      F.space_last

private def passes (F : CompleteFlag K (Space K (2*k+1)) (2*k+1)) (X : E K k) :=
  ∀ r : Fin (2*k+1+1), r.val % 2 = 1 → r.val < 2*k+1 → X.1 r.rev ⊓ F r ≠ ⊥

omit [FiniteDimensional K V] in
private theorem eq_at_even {F G : CompleteFlag K V n}
    (h : PartialFlag.ofComplete 0 G = PartialFlag.ofComplete 0 F)
    (i : Fin (n+1)) (hi : i.val % 2 = 0) : G i = F i := by
  have eq := congrFun (congrArg Subtype.val h) i
  simpa [PartialFlag.ofComplete, flagPart, hi] using eq

private theorem unique_completion_iff
    (F : CompleteFlag K (Space K (2*k+1)) (2*k+1)) (X : E K k) :
    (passes F X ∧ ∀ G, PartialFlag.ofComplete 0 G = PartialFlag.ofComplete 0 F →
      passes G X → G = F) ↔ forcedRanks F X := by
  have localTest (r : Fin (2*k+1+1)) (ho : r.val % 2 = 1) (hr : r.val < 2*k+1) :=
    unique_middle_iff (A := F ⟨r.val-1, by omega⟩) (B := F r)
      (C := F ⟨r.val+1, by omega⟩) (X.1 r.rev)
      (F.strictMono_space.monotone (by simp only [Fin.le_def]; omega))
      (F.strictMono_space.monotone (by simp only [Fin.le_def]; omega))
      (by rw [F.finrank_space, F.finrank_space]; simp; omega)
      (by rw [F.finrank_space, F.finrank_space])
  constructor
  · rintro ⟨pass, unique⟩ r ho hr
    refine (localTest r ho hr).mp ⟨pass r ho hr, ?_⟩
    intro J lo hi d hit
    obtain ⟨G, atR, rest⟩ := replace_one F r (by omega) hr J lo hi d
    have even : PartialFlag.ofComplete 0 G = PartialFlag.ofComplete 0 F := by
      apply PartialFlag.ext
      intro i
      by_cases h : i = r
      · subst i; simp [PartialFlag.ofComplete, flagPart, ho]
      simp only [PartialFlag.ofComplete, flagPart, rest i h]
    have ok : passes G X := by
      intro i hodd hi'
      by_cases h : i = r
      · subst i; rwa [atR]
      rw [rest i h]
      exact pass i hodd hi'
    rw [unique G even ok] at atR
    exact atR.symm
  · intro h
    have ok (r) (ho) (hr) := (localTest r ho hr).mpr (h r ho hr)
    refine ⟨fun r ho hr => (ok r ho hr).1, ?_⟩
    intro G even pass
    apply CompleteFlag.ext
    intro i
    by_cases he : i.val % 2 = 0
    · exact eq_at_even even i he
    by_cases hr : i.val < 2*k+1
    · have ho : i.val % 2 = 1 := by omega
      refine (ok i ho hr).2 (G i) ?_ ?_ ?_ (pass i ho hr)
      · rw [← eq_at_even even ⟨i.val-1, by omega⟩ (by simp; omega)]
        exact G.strictMono_space.monotone (by simp only [Fin.le_def]; omega)
      · rw [← eq_at_even even ⟨i.val+1, by omega⟩ (by simp; omega)]
        exact G.strictMono_space.monotone (by simp only [Fin.le_def]; omega)
      · rw [G.finrank_space, F.finrank_space]
    · have hlast : i = Fin.last (2*k+1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hlast, G.space_last, F.space_last]


variable [Finite K]

private theorem steps_iff_passes (hk : 2 ≤ k) (v X : E K k)
    (F : CompleteFlag K (Space K (2*k+1)) (2*k+1))
    (hv : PartialFlag.ofComplete 1 F = pol K k v) :
    steps R (2*k-1) v X ↔ passes F X := by
  rw [Incidence.steps_iff hk, ← hv]
  unfold passes
  apply forall_congr'
  intro r
  apply forall_congr'
  intro ho
  simp [PartialFlag.ofComplete, flagPart, ho]

/-- Equation (13), with the first step specified by a completion.
The quantifier over alternatives includes possible stationary steps. -/
theorem exclusive_iff_forcedRanks (hk : 2 ≤ k) (u v X : E K k)
    (F : CompleteFlag K (Space K (2*k+1)) (2*k+1))
    (hu : PartialFlag.ofComplete 0 F = u) (hv : PartialFlag.ofComplete 1 F = pol K k v) :
    Transfer.exclusive R (2*k-1) u v X ↔ forcedRanks F X := by
  rw [← unique_completion_iff F X, Transfer.exclusive, steps_iff_passes hk v X F hv]
  apply and_congr_right
  intro _
  constructor
  · intro h G even pass
    let w := (pol K k).symm (PartialFlag.ofComplete 1 G)
    have hw : PartialFlag.ofComplete 1 G = pol K k w :=
      ((pol K k).apply_symm_apply _).symm
    have e := even.trans hu
    have eq := h w ⟨G, e, hw⟩ ((steps_iff_passes hk w X G hw).mpr pass)
    rw [eq] at hw
    exact compatible_unique e hw hu hv
  · rintro h w ⟨G, e, hw⟩ walk
    have eq := h G (e.trans hu.symm) ((steps_iff_passes hk w X G hw).mp walk)
    rw [eq] at hw
    exact (pol K k).injective (hw.symm.trans hv)

/-- Every fixed first step has exactly q^(k T) forced destinations.
There is no averaging over first steps. -/
theorem card_exclusive (hk : 2 ≤ k) (u v : E K k) (huv : R u v) :
    Nat.card {X // Transfer.exclusive R (2*k-1) u v X} = Nat.card K ^ (k*(2*k-1)) := by
  obtain ⟨F, hu, hv⟩ := huv
  have eq : Transfer.exclusive R (2*k-1) u v = forcedRanks F :=
    funext fun X => propext (exclusive_iff_forcedRanks hk u v X F hu hv)
  rw [eq]
  exact card_forcedRanks F

end NCG.Fold

