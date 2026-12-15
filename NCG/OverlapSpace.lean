import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Subspace distance and a local version of the steering argument.
An exceptional space at time t has distance < t+2, and is neither
disjoint from the reference nor spanning the ambient space with it.
The two side conditions implement the rank-dependent barriers.
-/

open Module

namespace NCG.FlagCount

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def delta (R U : Submodule K V) : ℕ :=
  finrank K ↑(U ⊔ R) - finrank K ↑(U ⊓ R)

def exceptional (R : Submodule K V) (t : ℕ) (U : Submodule K V) : Prop :=
  finrank K ↑(U ⊔ R) < finrank K V ∧ 0 < finrank K ↑(U ⊓ R) ∧ delta R U < t + 2

theorem interior {R U : Submodule K V} {t : ℕ} (h : exceptional R t U) :
    0 < finrank K U ∧ finrank K U < finrank K V :=
  ⟨h.2.1.trans_le (Submodule.finrank_mono inf_le_left),
   lt_of_le_of_lt (Submodule.finrank_mono le_sup_left) h.1⟩

theorem initial {R U : Submodule K V}
    (h : exceptional R 0 U) (hp : finrank K U % 2 = finrank K R % 2) : U = R := by
  obtain ⟨_, _, hd⟩ := h
  unfold delta at hd
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U R
  have hU := Submodule.finrank_mono (inf_le_left : U ⊓ R ≤ U)
  have hR := Submodule.finrank_mono (inf_le_right : U ⊓ R ≤ R)
  have ha : U ⊓ R = U := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have hb : U ⊓ R = R := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  exact ha.symm.trans hb

theorem final {R U : Submodule K V} {t : ℕ} (ht : finrank K V = t+2)
    (hj : finrank K U + finrank K R = finrank K V) (hd : delta R U ≤ t) :
    exceptional R t U := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U R
  unfold exceptional delta at *
  omega

theorem near {R U W : Submodule K V} {t : ℕ} (ha : U ≤ W)
    (hf : finrank K W = finrank K U + 1) :
    (delta R U ≤ t → delta R W ≤ t + 1) ∧
    (delta R W ≤ t → delta R U ≤ t + 1) := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U R
  have hs' := Submodule.finrank_sup_add_finrank_inf_eq W R
  have hi := Submodule.finrank_mono (inf_le_inf ha (le_refl R))
  have hu := Submodule.finrank_mono (sup_le_sup ha (le_refl R))
  unfold delta
  omega

/-- If the barrier is broken at a new rank, then its two parent spaces
determine that new space uniquely. -/
theorem forced {R A U B : Submodule K V} {t : ℕ}
    (ha : A ≤ U) (hb : U ≤ B) (hf : finrank K U = finrank K A + 1)
    (hg : finrank K B = finrank K A + 2)
    (hA : ¬exceptional R t A) (hB : ¬exceptional R t B)
    (hU : exceptional R (t+1) U) : U = A ⊔ (B ⊓ R) := by
  have hiA := Submodule.finrank_mono (inf_le_inf ha (le_refl R))
  have hiB := Submodule.finrank_mono (inf_le_inf hb (le_refl R))
  have hsA := Submodule.finrank_mono (sup_le_sup ha (le_refl R))
  have hsB := Submodule.finrank_mono (sup_le_sup hb (le_refl R))
  have heA := Submodule.finrank_sup_add_finrank_inf_eq A R
  have heU := Submodule.finrank_sup_add_finrank_inf_eq U R
  have heB := Submodule.finrank_sup_add_finrank_inf_eq B R
  unfold exceptional delta at hA hB hU
  have hlt : finrank K ↑(A ⊓ R) < finrank K ↑(B ⊓ R) := by omega
  have he : U ⊓ R = B ⊓ R :=
    Submodule.eq_of_le_of_finrank_eq (inf_le_inf hb (le_refl R)) (by omega)
  have hu : A ⊔ (B ⊓ R) ≤ U := sup_le ha (he.symm.le.trans inf_le_left)
  have hstrict : A < A ⊔ (B ⊓ R) := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    have hc : B ⊓ R ≤ A := le_sup_right.trans h.symm.le
    exact hlt.not_ge (Submodule.finrank_mono (le_inf hc inf_le_right))
  have := Submodule.finrank_lt_finrank_of_lt hstrict
  have := Submodule.finrank_mono hu
  exact (Submodule.eq_of_le_of_finrank_eq hu (by omega)).symm

end NCG.FlagCount
