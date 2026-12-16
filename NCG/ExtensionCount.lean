import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finite.Sigma

/-!
# Counting the extensions at one rank

For a fixed odd rank r, the manuscript first chooses a line in F_r
outside F_{r-1}, then extends the sum of that line and X_{b-2} outside
the hyperplane X_{b-2} + F_{r+1}. We use the same counting lemma twice.
Counting representatives in the ambient space avoids quotient coordinates.
-/

open Module

namespace NCG.Fold

/-- Count a finite family by a map with constant fibre size. -/
private theorem split_count {α β : Type} [Finite α] [Finite β]
    (S : α → Prop) (T : β → Prop) (f : α → β) (n : ℕ)
    (hf : ∀ x, S x → T (f x))
    (hcard : ∀ y, T y → Nat.card {x // S x ∧ f x = y} = n) :
    Nat.card {x // S x} = Nat.card {y // T y} * n := by
  classical
  letI := Fintype.ofFinite {y // T y}
  let g : {x // S x} → {y // T y} := fun x ↦ ⟨f x.1, hf x.1 x.2⟩
  have card (y : {y // T y}) : Nat.card {x // g x = y} = n := by
    refine (Nat.card_congr (show {x // g x = y} ≃ {x // S x ∧ f x = y.1} from ?_)).trans
      (hcard y.1 y.2)
    exact { toFun := fun x ↦ ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  simp_rw [card]
  simp [Nat.card_eq_fintype_card]

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite K] [Finite V]

omit [Finite K] in
/-- Number of vectors of W outside H. -/
private theorem card_outside (H W : Submodule K V) (h : H ≤ W) :
    Nat.card {x : V // x ∈ W ∧ x ∉ H} = Nat.card K ^ finrank K W - Nat.card K ^ finrank K H := by
  classical
  letI := Fintype.ofFinite W
  let e : {x : W // (x : V) ∈ H} ≃ H :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ x ∈ W) (fun x ↦ x ∉ H))]
  change Nat.card {x : W // ¬ ((x : V) ∈ H)} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := K) (V := W),
    Module.natCard_eq_pow_finrank (K := K) (V := H)]

/-- In W/D, the extensions of D that escape H are lines outside the
hyperplane H/D of dimension t. Each extension is represented by exactly
the vectors in that extension outside D. -/
private theorem card_step (D H W : Submodule K V) (t : ℕ) (hd : D ≤ H) (hw : H ≤ W)
    (rh : finrank K H = finrank K D + t) (rw' : finrank K W = finrank K H + 1) :
    Nat.card {X : Submodule K V // D ≤ X ∧ finrank K X = finrank K D + 1 ∧ X ≤ W ∧ ¬ X ≤ H}
      = Nat.card K ^ t := by
  letI : Finite (Submodule K V) :=
    Finite.of_injective (fun X : Submodule K V ↦ (X : Set V)) SetLike.coe_injective
  let S (x : V) := x ∈ W ∧ x ∉ H
  let T (X : Submodule K V) := D ≤ X ∧ finrank K X = finrank K D + 1 ∧ X ≤ W ∧ ¬ X ≤ H
  let f (x : V) := D ⊔ Submodule.span K {x}
  have hf (x : V) (hx : S x) : T (f x) := by
    have hxd : x ∉ D := fun h ↦ hx.2 (hd h)
    exact ⟨le_sup_left, Submodule.finrank_sup_span_singleton hxd,
      sup_le (hd.trans hw) ((Submodule.span_singleton_le_iff_mem x W).mpr hx.1),
      fun h ↦ hx.2 ((Submodule.span_singleton_le_iff_mem x H).mp (le_sup_right.trans h))⟩
  let m := Nat.card K ^ (finrank K D + 1) - Nat.card K ^ finrank K D
  have fibers (X : Submodule K V) (hX : T X) :
      Nat.card {x // S x ∧ f x = X} = m := by
    obtain ⟨hDX, hdim, hXW, hXH⟩ := hX
    have he (x : V) : S x ∧ f x = X ↔ x ∈ X ∧ x ∉ D := by
      constructor
      · rintro ⟨hx, rfl⟩
        exact ⟨(Submodule.span_singleton_le_iff_mem x (f x)).mp le_sup_right,
          fun h ↦ hx.2 (hd h)⟩
      · rintro ⟨hxX, hxD⟩
        have hfx : f x = X := Submodule.eq_of_le_of_finrank_eq
          (sup_le hDX ((Submodule.span_singleton_le_iff_mem x X).mpr hxX))
          ((Submodule.finrank_sup_span_singleton hxD).trans hdim.symm)
        refine ⟨⟨hXW hxX, fun hxH ↦ hXH ?_⟩, hfx⟩
        rw [← hfx]
        exact sup_le hd ((Submodule.span_singleton_le_iff_mem x H).mpr hxH)
    rw [Nat.card_congr (Equiv.subtypeEquivRight he), card_outside D X hDX, hdim]
  have hcount := split_count S T f m hf fibers
  have hsize : Nat.card {x // S x} = Nat.card K ^ t * m := by
    unfold S m
    rw [card_outside H W hw, rw', rh, Nat.mul_sub, ← pow_add, ← pow_add,
      show t + (finrank K D + 1) = finrank K D + t + 1 by omega, Nat.add_comm t]
  have hm : 0 < m := Nat.sub_pos_of_lt
    (pow_lt_pow_right₀ Finite.one_lt_card (Nat.lt_succ_self _))
  exact Nat.eq_of_mul_eq_mul_right hm (hcount.symm.trans hsize)

/-- For U = X_{b-2} and (A,B,C) = (F_{r-1},F_r,F_{r+1}), the admissible
choices of X_b are counted by the recoverable line L = X_b ∩ C.
There are q^(r-1) lines and q^r choices above each line. -/
theorem card_extensions {r b : ℕ}
    (U A B C : Submodule K V) (hr : 0 < r) (hb : 2 ≤ b) (hd : finrank K V = b + r)
    (hU : finrank K U = b - 2) (hA : finrank K A = r - 1) (hB : finrank K B = r)
    (hC : finrank K C = r + 1) (hab : A ≤ B) (hbc : B ≤ C) (hdis : U ⊓ C = ⊥) :
    Nat.card {X : Submodule K V // U ≤ X ∧ finrank K X = b ∧ finrank K ↥(X ⊓ C) = 1 ∧
      X ⊓ C ≤ B ∧ ¬ X ⊓ C ≤ A} = Nat.card K ^ (2 * r - 1) := by
  letI : Finite (Submodule K V) :=
    Finite.of_injective (fun X : Submodule K V ↦ (X : Set V)) SetLike.coe_injective
  let S (X : Submodule K V) := U ≤ X ∧ finrank K X = b ∧ finrank K ↥(X ⊓ C) = 1 ∧
    X ⊓ C ≤ B ∧ ¬ X ⊓ C ≤ A
  let T (L : Submodule K V) := ⊥ ≤ L ∧ finrank K L = finrank K (⊥ : Submodule K V) + 1 ∧
    L ≤ B ∧ ¬ L ≤ A
  -- The line recovered from X is in B and escapes A.
  have hf (X : Submodule K V) (hx : S X) : T (X ⊓ C) :=
    ⟨bot_le, by rw [finrank_bot, hx.2.2.1], hx.2.2.2⟩
  have lines : Nat.card {L // T L} = Nat.card K ^ (r - 1) :=
    card_step ⊥ A B (r - 1) bot_le hab (by rw [finrank_bot]; omega) (by omega)
  -- U + C is a hyperplane, independent of the chosen line.
  have hUC : finrank K ↥(U ⊔ C) = b + r - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U C
    rw [hdis, finrank_bot] at h
    omega
  have fibers (L : Submodule K V) (hL : T L) :
      Nat.card {X // S X ∧ X ⊓ C = L} = Nat.card K ^ r := by
    obtain ⟨_, hl, hLB, hLA⟩ := hL
    rw [finrank_bot, zero_add] at hl
    have hLC := hLB.trans hbc
    have hUL : finrank K ↥(U ⊔ L) = b - 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U L
      have hdisL : U ⊓ L = ⊥ :=
        le_bot_iff.mp ((inf_le_inf (le_refl U) hLC).trans hdis.le)
      rw [hdisL, finrank_bot] at h
      omega
    -- For fixed L, these are exactly the extensions of U + L outside U + C.
    have he (X : Submodule K V) : S X ∧ X ⊓ C = L ↔
        U ⊔ L ≤ X ∧ finrank K X = finrank K ↥(U ⊔ L) + 1 ∧ X ≤ ⊤ ∧ ¬ X ≤ U ⊔ C := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq X C
      constructor
      · rintro ⟨⟨hUX, hx, hxc, _⟩, hmeet⟩
        refine ⟨sup_le hUX (hmeet.ge.trans inf_le_left), by omega, le_top, fun h ↦ ?_⟩
        have hle := Submodule.finrank_mono (sup_le h (le_sup_right : C ≤ U ⊔ C))
        omega
      · rintro ⟨hULX, hx, _, hout⟩
        have hUX : U ≤ X := le_sup_left.trans hULX
        have hLX : L ≤ X ⊓ C := le_inf (le_sup_right.trans hULX) hLC
        have hlt : U ⊔ C < X ⊔ C :=
          lt_of_le_not_ge (sup_le_sup hUX (le_refl C)) (fun h ↦ hout (le_sup_left.trans h))
        have hgreater := Submodule.finrank_lt_finrank_of_lt hlt
        have hlower := Submodule.finrank_mono hLX
        have hmeet : X ⊓ C = L := (Submodule.eq_of_le_of_finrank_eq hLX (by omega)).symm
        refine ⟨⟨hUX, by omega, ?_⟩, hmeet⟩
        rw [hmeet]
        exact ⟨hl, hLB, hLA⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
    exact card_step (U ⊔ L) (U ⊔ C) ⊤ r (sup_le_sup (le_refl U) hLC) le_top
      (by omega) (by rw [finrank_top]; omega)
  change Nat.card {X // S X} = _
  rw [split_count S T (fun X ↦ X ⊓ C) _ hf fibers, lines, ← pow_add,
    show r - 1 + r = 2 * r - 1 by omega]

end NCG.Fold
