import NCG.Fold
import Mathlib.LinearAlgebra.StdBasis

/-! # Exact maximum degree in the folded graph

The even coordinate flag has no loop: the last coordinate vector
belongs to the dual rank-one space but not to the original rank-two
space. This supplements the degree upper bound in the main theorem.
-/

open DegreeDiameter Module

namespace NCG.Fold
noncomputable section

def coord (K : Type) [Field K] (k : ℕ) : E K k :=
  PartialFlag.ofComplete 0 (CompleteFlag.ofBasis (Pi.basisFun K (Fin (2*k+1))))

theorem no_loop (K : Type) [Field K] (k : ℕ) (hk : 2 ≤ k) :
    ¬ R (coord K k) (coord K k) := by
  let b := Pi.basisFun K (Fin (2*k+1))
  let C := CompleteFlag.ofBasis b
  let i := Fin.last (2*k)
  let r : Fin (2*k+1+1) := ⟨1,by omega⟩
  let s : Fin (2*k+1+1) := ⟨2,by omega⟩
  have he : r.rev = i.castSucc := by
    apply Fin.ext
    simp [r,i]
  have hm : b i ∈ perp (C r.rev) := by
    rw [he]
    intro x hx
    have hh := b.flag_le_ker_coord (le_refl i.castSucc) hx
    have hz : x i = 0 := by
      rw [LinearMap.mem_ker] at hh
      simpa only [b,Basis.coord_apply,Pi.basisFun_repr] using hh
    change x ⬝ᵥ b i = 0
    simp [b, hz]
  have hn : b i ∉ C s := by
    change b i ∉ b.flag s
    rw [b.self_mem_flag_iff]
    change ¬ (2*k < 2)
    omega
  rintro ⟨F, hF, hF'⟩
  have heven : F s = C s := by
    have h := congrFun (congrArg Subtype.val hF) s
    change flagPart 0 F s = flagPart 0 C s at h
    simpa [flagPart,s] using h
  have hodd : F r = perp (C r.rev) := by
    change PartialFlag.ofComplete 1 F =
      dualPart (a := 0) (b := 1) rfl (PartialFlag.ofComplete 0 C) at hF'
    rw [dualPart_complete] at hF'
    have h := congrFun (congrArg Subtype.val hF') r
    change flagPart 1 F r = flagPart 1 (dual C) r at h
    change F r = dual C r
    simpa [flagPart,r] using h
  have hle : F r ≤ F s := F.strictMono_space.monotone (by change (1:ℕ) ≤ 2; decide : r ≤ s)
  rw [hodd,heven] at hle
  exact hn (hle hm)

theorem exact_degree (K : Type) [Field K] [Finite K] (k : ℕ)
    [Fintype (E K k)] (hk : 2 ≤ k) :
    (nbr (eraseLoops R) (coord K k)).card = (Nat.card K+1)^k := by
  have h : nbr (eraseLoops R) (coord K k) = nbr R (coord K k) := by
    ext x
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and, eraseLoops]
    exact ⟨And.left,fun hw ↦ ⟨hw,fun he ↦ no_loop K k hk (he.symm ▸ hw)⟩⟩
  rw [h, regular_card]

end
end NCG.Fold

namespace NCG
open scoped Classical

/-- Strengthening of the geometry input, with an attained degree upper bound
in the actual simple graph after erasing all loops. -/
theorem geometry_exact_degree (k q : ℕ) (hk : 2 ≤ k) (hq : IsPrimePow q) :
    ∃ (V : Type) (_ : Fintype V) (R : V → V → Prop), Geometry R k q ∧
      (∀ u, (nbr (eraseLoops R) u).card ≤ (q+1)^k) ∧
      ∃ u, (nbr (eraseLoops R) u).card = (q+1)^k := by
  let K := PrimePowerField ⟨q,hq⟩
  letI : Fintype (Fold.E K k) := Fintype.ofFinite _
  refine ⟨Fold.E K k, inferInstance, Fold.R, ?_⟩
  have hh : Nat.card K = q := natCard_primePowerField ⟨q,hq⟩
  have h := Fold.geometry_of_overlap (K := K) hk (fun Y Z h ↦ overlap hk Y Z h)
  rw [hh] at h
  refine ⟨h, ?_, Fold.coord K k, ?_⟩
  · intro u
    refine le_trans (Finset.card_le_card ?_) (h.degree u).le
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩
  · rw [Fold.exact_degree K k hk,hh]

end NCG
