import NCG.OverlapLocal

/-!
# Overlap of two odd-source neighborhoods of even flags

For a fixed odd rank r with Y_r ≠ Z_r, put R = Y_r. All endpoints from Y
at time T = 2k-1 are exceptional, since the rank b = 2k+1-r can be reached
from r by T changes of one dimension, and the distance from R increases
by at most one per change. Z is not initially exceptional. The local
completion count therefore bounds the overlap.
-/

open Module DegreeDiameter

namespace NCG
namespace FlagCount

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Finite K] [Finite V] {n p s k : ℕ}

def cone (R : Submodule K V) (r t : ℕ)
    (P : PartialFlag (K := K) (V := V) (n := n) p) : Prop :=
  ∀ j : Fin (n+1), j.val % 2 = p % 2 → j.val % 2 = (r+t) % 2 →
    j.val ≤ r+t → r ≤ j.val+t → delta R (P.1 j) ≤ t

def coneSide (R : Submodule K V) (r t : ℕ) : FlagVertex K V n → Prop
  | .inl A => cone R r t A
  | .inr B => cone R r t B

theorem cone_step (R : Submodule K V) {r t : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {P : PartialFlag (K := K) (V := V) (n := n) p}
    {Q : PartialFlag (K := K) (V := V) (n := n) s}
    (hp : p+s=1) {F : CompleteFlag K V n} (hP : PartialFlag.ofComplete p F = P)
    (hQ : PartialFlag.ofComplete s F = Q) (hc : cone R r t P) :
    cone R r (t+1) Q := by
  intro j hj hj' ha hb
  rw [← ofComplete_space_eq_of_mod hQ j hj]
  by_cases h : r ≤ j.val
  · let i : Fin (n+1) := ⟨j.val-1, by omega⟩
    have hi : i.val + 1 = j.val := by dsimp [i]; omega
    have hip : i.val % 2 = p % 2 := by omega
    have hx := hc i hip (by omega) (by omega) (by omega)
    rw [← ofComplete_space_eq_of_mod hP i hip] at hx
    refine (near (R := R) (t := t) (F.strictMono_space.monotone (show i ≤ j by omega)) ?_).1 hx
    rw [F.finrank_space, F.finrank_space, hi]
  · let i : Fin (n+1) := ⟨j.val+1, by omega⟩
    have hi : i.val = j.val + 1 := rfl
    have hip : i.val % 2 = p % 2 := by omega
    have hx := hc i hip (by omega) (by omega) (by omega)
    rw [← ofComplete_space_eq_of_mod hP i hip] at hx
    refine (near (R := R) (t := t) (F.strictMono_space.monotone (show j ≤ i by omega)) ?_).2 hx
    rw [F.finrank_space, F.finrank_space, hi]

theorem cone_reach (Y : OddPartialFlag (K := K) (V := V) (n := n))
    (r : Fin (n+1)) (hr : r.val % 2 = 1) (t : ℕ) (X : FlagVertex K V n)
    (h : flagReach (.inr Y) t X) :
    coneSide (Y.1 r) r.val t X := by
  induction t generalizing X with
  | zero =>
    change Sum.inr Y = X at h
    subst X
    intro i _ _ hi hi'
    have hri : i = r := Fin.ext (by omega)
    subst i
    rw [delta, sup_idem, inf_idem, Nat.sub_self]
  | succ t ih =>
    obtain ⟨Z,hZ,hZX⟩ := h
    have hcone := ih Z hZ
    cases Z <;> cases X
    · exact False.elim hZX
    · obtain ⟨F,hP,hQ⟩ := hZX
      exact cone_step _ (by omega) (by omega) (by decide) hP hQ hcone
    · obtain ⟨F,hP,hQ⟩ := hZX
      exact cone_step _ (by omega) (by omega) (by decide) hQ hP hcone
    · exact False.elim hZX

theorem end_marked (hk : 2 ≤ k)
    (Y : OddPartialFlag (K := K) (V := V) (n := 2*k+1))
    (r : Fin (2*k+1+1)) (hr : r.val % 2 = 1) (hi : r.val < 2*k+1)
    (X : EvenPartialFlag (K := K) (V := V) (n := 2*k+1))
    (h : flagReach (.inr Y) (2*k-1) (.inl X)) :
    marked (Y.1 r) (2*k-1) X := by
  let j : Fin (2*k+1+1) := ⟨2*k+1-r.val, by omega⟩
  have hj : j.val + r.val = 2*k+1 := by dsimp [j]; omega
  have he : j.val%2 = 0%2 := by omega
  have hc : cone (Y.1 r) r.val (2*k-1) X := cone_reach Y r hr (2*k-1) (.inl X) h
  refine ⟨j, he, final ?_ ?_ (hc j he (by omega) (by omega) (by omega))⟩
  · rw [finrank_eq_of_partialFlag Y]
    omega
  · rw [partialFlag_finrank_space_of_mod X j he, partialFlag_finrank_space_of_mod Y r hr,
      finrank_eq_of_partialFlag Y, hj]

theorem start_unmarked
    (Y Z : OddPartialFlag (K := K) (V := V) (n := n))
    (r : Fin (n+1)) (hr : r.val % 2 = 1) (h : Y.1 r ≠ Z.1 r) :
    ¬ marked (Y.1 r) 0 Z := by
  rintro ⟨j, hj, he⟩
  have ez := partialFlag_finrank_space_of_mod Z j hj
  have ey := partialFlag_finrank_space_of_mod Y r hr
  have heq := initial he (by rw [ez, ey]; omega)
  rw [heq, ey] at ez
  have hri : j = r := Fin.ext ez.symm
  exact h (hri ▸ heq.symm)

theorem mismatch (Y Z : OddPartialFlag (K := K) (V := V) (n := n))
    (h : Y ≠ Z) : ∃ r : Fin (n+1), r.val % 2 = 1 ∧ r.val < n ∧ Y.1 r ≠ Z.1 r := by
  by_contra! hall
  apply h
  apply PartialFlag.ext
  intro r
  by_cases hr : r.val % 2 = 1
  · by_cases hi : r.val < n
    · exact hall r hr hi
    · have hY := partialFlag_finrank_space_of_mod Y r hr
      have hZ := partialFlag_finrank_space_of_mod Z r hr
      have hd := finrank_eq_of_partialFlag Y
      rw [Submodule.eq_top_of_finrank_eq (show finrank K (Y.1 r) = finrank K V by omega),
          Submodule.eq_top_of_finrank_eq (show finrank K (Z.1 r) = finrank K V by omega)]
  · rw [partialFlag_space_eq_bot_of_mod_ne Y r hr, partialFlag_space_eq_bot_of_mod_ne Z r hr]

end FlagCount

open FlagCount

/-- The overlap lemma, in cross-multiplied natural number form. -/
theorem overlap {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite K] [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (Y Z : OddPartialFlag (K := K) (V := V) (n := 2*k+1)) (h : Y ≠ Z) :
    Nat.card {X : EvenPartialFlag (K := K) (V := V) (n := 2*k+1) //
      flagReach (.inr Y) (2*k-1) (.inl X) ∧ flagReach (.inr Z) (2*k-1) (.inl X)} *
      (Nat.card K+1) ≤ k*(2*k-1) * ((Nat.card K+1)^k)^(2*k-1) := by
  obtain ⟨r,hr,hi,hne⟩ := mismatch Y Z h
  have hc := (propagate k ((Nat.card K+1)^k) (Nat.card K+1) flagStep (.inr Z)
    (flagReach (.inr Z)) (bad (Y.1 r)) (2*k-1)
    (fun _ hx ↦ hx) (fun _ _ hx ↦ hx) degree
    (start_unmarked Y Z r hr hne) (local_bound (Y.1 r))).2
  refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun x ↦ ⟨.inl x.1, x.2.2, end_marked hk Y r hr hi x.1 x.2.1⟩) ?_)) hc
  intro x y heq
  exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val heq))

end NCG
