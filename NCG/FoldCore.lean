import DegreeDiameter.Symmetry
import DegreeDiameter.ExactOrder
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-!
# Orthogonal folding of the compatibility graph

The polarity used here works over arbitrary fields, including finite fields of
characteristic two. It is an involution, but orthogonality need not provide
direct complements. All transitivity below is in the unfolded bipartite graph.
-/

open DegreeDiameter Module

namespace NCG.Fold

noncomputable section

abbrev Space (K : Type) (n : ℕ) := Fin n → K
abbrev E (K : Type) [Field K] (k : ℕ) :=
  EvenPartialFlag (K := K) (V := Space K (2*k+1)) (n := 2*k+1)
abbrev O (K : Type) [Field K] (k : ℕ) :=
  OddPartialFlag (K := K) (V := Space K (2*k+1)) (n := 2*k+1)

variable {K : Type} [Field K] {n k : ℕ}

def dot (K : Type) [Field K] (n : ℕ) : LinearMap.BilinForm K (Space K n) :=
  dotProductBilin K K

theorem dot_nondeg : (dot K n).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have h : x ⬝ᵥ Pi.single i (1 : K) = 0 := hx _
    simpa using h
  · intro x hx
    funext i
    have h : Pi.single i (1 : K) ⬝ᵥ x = 0 := hx _
    simpa using h

theorem dot_refl : (dot K n).IsRefl := by
  intro x y h
  change x ⬝ᵥ y = 0 at h
  change y ⬝ᵥ x = 0
  rwa [dotProduct_comm]

def perp (W : Submodule K (Space K n)) : Submodule K (Space K n) :=
  (dot K n).orthogonal W

@[simp] theorem perp_perp (W : Submodule K (Space K n)) : perp (perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal dot_nondeg dot_refl W

@[simp] theorem perp_bot : perp (⊥ : Submodule K (Space K n)) = ⊤ :=
  LinearMap.BilinForm.orthogonal_bot

@[simp] theorem perp_top : perp (⊤ : Submodule K (Space K n)) = ⊥ := by
  simpa only [perp_bot] using perp_perp (⊥ : Submodule K (Space K n))

theorem perp_lt {U W : Submodule K (Space K n)} (h : U < W) : perp W < perp U := by
  refine lt_of_le_of_ne (LinearMap.BilinForm.orthogonal_le h.le) ?_
  intro he
  exact h.ne (by simpa only [perp_perp] using congrArg perp he.symm)

def dual (F : CompleteFlag K (Space K n) n) : CompleteFlag K (Space K n) n where
  space i := perp (F i.rev)
  strictMono_space := by
    intro i j h
    exact perp_lt (F.strictMono_space (Fin.rev_lt_rev.mpr h))
  finrank_space := by
    intro i
    unfold perp
    rw [LinearMap.BilinForm.finrank_orthogonal dot_nondeg, F.finrank_space]
    have hn : finrank K (Space K n) = n := by simp [Space]
    rw [hn, Fin.val_rev]
    omega
  space_zero := by rw [Fin.rev_zero, F.space_last, perp_top]
  space_last := by rw [Fin.rev_last, F.space_zero, perp_bot]

@[simp] theorem dual_dual (F : CompleteFlag K (Space K n) n) : dual (dual F) = F := by
  apply CompleteFlag.ext
  intro i
  change perp (perp (F i.rev.rev)) = F i
  rw [Fin.rev_rev, perp_perp]

/-- Reverse ranks and take orthogonals. A rank missing in the target partial
flag is represented by bottom, following the CK representation. -/
def dualPart {a b : ℕ} (hab : a+b=1)
    (u : PartialFlag (K := K) (V := Space K (2*k+1)) (n := 2*k+1) a) :
    PartialFlag (K := K) (V := Space K (2*k+1)) (n := 2*k+1) b := by
  refine ⟨fun i ↦ if i.val % 2 = b % 2 then perp (u.1 i.rev) else ⊥, ?_⟩
  obtain ⟨F, hF⟩ := u.property
  refine ⟨dual F, ?_⟩
  funext i
  rw [← congrFun hF i.rev]
  by_cases hi : i.val % 2 = b % 2
  · have hj : i.rev.val % 2 = a % 2 := by rw [Fin.val_rev]; omega
    simp only [flagPart, hi, hj, if_true]
    rfl
  · simp [flagPart, hi]

theorem dualPart_complete {a b : ℕ} (hab : a+b=1)
    (F : CompleteFlag K (Space K (2*k+1)) (2*k+1)) :
    dualPart hab (PartialFlag.ofComplete a F) = PartialFlag.ofComplete b (dual F) := by
  apply PartialFlag.ext
  intro i
  change (if i.val % 2 = b % 2 then perp (flagPart a F i.rev) else ⊥) =
    flagPart b (dual F) i
  by_cases hi : i.val % 2 = b % 2
  · have hj : i.rev.val % 2 = a % 2 := by rw [Fin.val_rev]; omega
    simp only [flagPart, hi, hj, if_true]
    rfl
  · simp [flagPart, hi]

theorem dualPart_twice {a b : ℕ} (hab : a+b=1) (hba : b+a=1)
    (u : PartialFlag (K := K) (V := Space K (2*k+1)) (n := 2*k+1) a) :
    dualPart hba (dualPart hab u) = u := by
  obtain ⟨F, hF⟩ := u.property
  have he : PartialFlag.ofComplete a F = u := Subtype.ext hF
  rw [← he, dualPart_complete, dualPart_complete, dual_dual]

/-- Polarity between the even and odd sides. -/
def pol (K : Type) [Field K] (k : ℕ) : E K k ≃ O K k where
  toFun := dualPart (a := 0) (b := 1) rfl
  invFun := dualPart (a := 1) (b := 0) rfl
  left_inv := dualPart_twice _ _
  right_inv := dualPart_twice _ _

/-- Adjacency before discarding loops. -/
def R (u v : E K k) : Prop := Compatible u (pol K k v)

theorem symm {u v : E K k} (h : R u v) : R v u := by
  obtain ⟨F, hF, hF'⟩ := h
  refine ⟨dual F, ?_, ?_⟩
  · apply (pol K k).injective
    rw [← hF']
    change dualPart (a := 0) (b := 1) rfl (PartialFlag.ofComplete 0 (dual F)) = _
    rw [dualPart_complete, dual_dual]
  · rw [← hF]
    exact (dualPart_complete (a := 0) (b := 1) rfl F).symm

theorem regular [Finite K] (u : E K k) :
    Nat.card {v // R u v} = (Nat.card K + 1)^k := by
  let e : {v // R u v} ≃ {w : O K k // Compatible u w} :=
    (pol K k).subtypeEquiv (fun _ ↦ Iff.rfl)
  exact (Nat.card_congr e).trans (natCard_odd_compatible_eq k u)

theorem qFactorial_lower (q k : ℕ) :
    q^(2*k^2) * (q+1)^k ≤ qFactorial q (2*k+1) := by
  induction k with
  | zero => simp [qFactorial_succ]
  | succ k ih =>
    have hA : q^(2*k+2) ≤ qInteger q (2*k+2+1) := by
      rw [qInteger, Finset.sum_range_succ]
      exact Nat.le_add_left _ _
    have hB : q^(2*k) * (q+1) ≤ qInteger q (2*k+2) := by
      rw [qInteger, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      rw [mul_add, mul_one, add_comm (q^(2*k) * q)]
      exact Nat.add_le_add_right (Nat.le_add_left _ _) _
    rw [show 2*(k+1)+1 = 2*k+2+1 by omega, qFactorial_succ, qFactorial_succ q (2*k+1)]
    calc
      _ = q^(2*k+2) * (q^(2*k) * (q+1) * (q^(2*k^2) * (q+1)^k)) := by
        rw [show 2*(k+1)^2 = (2*k+2)+(2*k)+2*k^2 by ring, pow_add, pow_add, pow_succ (q+1)]
        ring
      _ ≤ _ := Nat.mul_le_mul hA (Nat.mul_le_mul hB ih)

theorem card_lower [Finite K] (k : ℕ) :
    (Nat.card K)^(2*k^2) ≤ Nat.card (E K k) := by
  have hn : finrank K (Space K (2*k+1)) = 2*k+1 := by simp [Space]
  have h := qFactorial_lower (Nat.card K) k
  rw [← natCard_evenPartialFlag_mul_completion_eq_qFactorial k hn] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos (Nat.succ_pos _) _)

/-- The transitive action on pairs of compatible flags. This acts by two
generally different permutations on the two sides of the folded matrix. -/
theorem move {u v w : E K k} (hv : R u v) (hw : R u w) :
    ∃ σ τ : E K k ≃ E K k, σ u = u ∧ τ v = w ∧ ∀ x y, R (σ x) (τ y) ↔ R x y := by
  obtain ⟨F, hF, hF'⟩ := hv
  obtain ⟨G, hG, hG'⟩ := hw
  obtain ⟨b, π, hb, hb'⟩ := common_apartment K _ F G
  let b' := b.reindex π.symm
  let e := b.equiv b' (Equiv.refl _)
  have he : b.map e = b' := by
    dsimp [e]
    rw [Basis.map_equiv]
    simp
  have hFG : F.map e = G := by
    rw [hb, CompleteFlag.map_ofBasis, he]
    exact hb'.symm
  let σ : E K k ≃ E K k := PartialFlag.mapEquiv e
  let τ : E K k ≃ E K k :=
    ((pol K k).trans (PartialFlag.mapEquiv e)).trans (pol K k).symm
  refine ⟨σ, τ, ?_, ?_, ?_⟩
  · have hh : σ (PartialFlag.ofComplete 0 F) = PartialFlag.ofComplete 0 (F.map e) :=
      PartialFlag.map_ofComplete e F
    rw [hFG, hG, hF] at hh
    exact hh
  · apply (pol K k).injective
    change pol K k ((pol K k).symm ((pol K k v).map e)) = pol K k w
    rw [Equiv.apply_symm_apply, ← hF', PartialFlag.map_ofComplete, hFG, hG']
  · intro x y
    change Compatible (x.map e) (pol K k ((pol K k).symm ((pol K k y).map e))) ↔
      Compatible x (pol K k y)
    rw [Equiv.apply_symm_apply]
    exact compatible_map_iff e x (pol K k y)

end

end NCG.Fold
