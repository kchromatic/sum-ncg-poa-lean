import NCG.FoldCore
import NCG.Geometry
import NCG.OverlapWalk
import DegreeDiameter.FiniteFieldModels

/-!
# Exact length transfer

A CK halved-graph walk of length at most k gives a folded walk of length
exactly 2k. Conversely, odd-length folded walks lift from the odd partner
of their start. Both statements concern the relation with loops retained.
-/

open DegreeDiameter
namespace NCG.Fold
noncomputable section

variable {K : Type} [Field K] {k : ℕ}

private theorem from_halved (m : ℕ) {u v : E K k} (p : halvedFlagGraph.Walk u v)
    (hp : p.length ≤ m) : steps R (2*m) u v := by
  induction m generalizing u v with
  | zero =>
    cases p with
    | nil => simp [steps]
    | cons h p => simp at hp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, steps]
    cases p with
    | nil =>
      obtain ⟨F, hF⟩ := u.property
      let Y := PartialFlag.ofComplete 1 F
      let w := (pol K k).symm Y
      have hw : R u w := by
        unfold R
        rw [show pol K k w = Y from Equiv.apply_symm_apply _ _]
        exact ⟨F, Subtype.ext hF, rfl⟩
      refine ⟨w, hw, ?_⟩
      rw [steps]
      exact ⟨u, symm hw, ih .nil (by simp)⟩
    | @cons a b c h p =>
      obtain ⟨_, Y, ha, hb⟩ := halvedFlagGraph_adj_iff.mp h
      let w := (pol K k).symm Y
      have he : pol K k w = Y := Equiv.apply_symm_apply _ _
      refine ⟨w, ?_, ?_⟩
      · rwa [R, he]
      · rw [steps]
        refine ⟨b, symm ?_, ih p (by simpa using hp)⟩
        rwa [R, he]

theorem cover (u v : E K k) : steps R (2*k) u v := by
  have hh : halvedFlagGraph.edist u v ≤ (k : ℕ∞) :=
    SimpleGraph.edist_le_ediam.trans (halvedFlagGraph_ediam_le k)
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt hh (ENat.coe_lt_top k)))
  exact from_halved k p (by exact_mod_cast hp.trans_le hh)

private theorem prepend {a b c : FlagVertex K (Space K (2*k+1)) (2*k+1)} {m : ℕ}
    (h : flagStep a b) (p : flagReach b m c) : flagReach a (m+1) c := by
  induction m generalizing c with
  | zero =>
    rw [flagReach] at p
    subst c
    rw [flagReach]
    exact ⟨a, by rw [flagReach], h⟩
  | succ m ih =>
    rw [flagReach] at p ⊢
    obtain ⟨z, hz, hz'⟩ := p
    exact ⟨z, ih hz, hz'⟩

/-- The parity of the walk determines which preimage of the starting
vertex it lifts from, when the final vertex is taken on the even side. -/
theorem lift_steps {m : ℕ} {u v : E K k} (h : steps R m u v) :
    (m%2 = 0 → flagReach (.inl u) m (.inl v)) ∧
    (m%2 = 1 → flagReach (.inr (pol K k u)) m (.inl v)) := by
  induction m generalizing u with
  | zero =>
    rw [steps] at h
    exact ⟨fun _ ↦ by rw [flagReach,h], by omega⟩
  | succ m ih =>
    rw [steps] at h
    obtain ⟨w, hw, hrest⟩ := h
    have hs := ih hrest
    constructor
    · intro hm
      exact prepend (b := .inr (pol K k w)) hw (hs.2 (by omega))
    · intro hm
      exact prepend (b := .inl w) (symm hw) (hs.1 (by omega))

open scoped Classical

theorem regular_card [Finite K] [Fintype (E K k)] (u : E K k) :
    (nbr R u).card = (Nat.card K+1)^k := by
  rw [← regular u, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The bound on common exact endpoints of two walks in the compatibility graph. -/
def FlagOverlap (K : Type) [Field K] (k : ℕ) : Prop :=
  ∀ Y Z : O K k, Y ≠ Z →
    Nat.card {X : E K k //
       flagReach (.inr Y) (2*k-1) (.inl X) ∧ flagReach (.inr Z) (2*k-1) (.inl X)} *
      (Nat.card K+1) ≤ k*(2*k-1) * ((Nat.card K+1)^k)^(2*k-1)

theorem geometry_of_overlap [Finite K] [Fintype (E K k)] (hk : 2 ≤ k)
    (ho : FlagOverlap K k) : Geometry (V := E K k) R k (Nat.card K) where
  symm _ _ h := symm h
  degree := regular_card
  cover := cover
  size := by simpa only [Nat.card_eq_fintype_card (α := E K k)] using card_lower (K := K) k
  transitive _ _ _ hv hw := move hv hw
  overlap := by
    intro v z hne
    have hh := ho (pol K k v) (pol K k z) ((pol K k).injective.ne hne)
    refine le_trans (Nat.mul_le_mul_right _ ?_) hh
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hodd : (2*k-1)%2 = 1 := by omega
    apply Nat.card_le_card_of_injective (fun x ↦ ⟨x.1,
        (lift_steps x.2.1).2 hodd, (lift_steps x.2.2).2 hodd⟩)
    intro x y he
    have heq := congrArg Subtype.val he
    exact Subtype.ext heq

theorem geometry_exists_of_overlap (k q : ℕ) (hk : 2 ≤ k) (hq : IsPrimePow q)
    (ho : FlagOverlap (PrimePowerField ⟨q,hq⟩) k) :
    ∃ (V : Type) (_ : Fintype V) (R : V → V → Prop), Geometry R k q := by
  let K := PrimePowerField ⟨q,hq⟩
  letI : Fintype (E K k) := Fintype.ofFinite _
  refine ⟨E K k, inferInstance, R, ?_⟩
  have hh : Nat.card K = q := natCard_primePowerField ⟨q,hq⟩
  have h := geometry_of_overlap (K := K) hk ho
  rw [hh] at h
  exact h

end

end NCG.Fold
