import NCG.Geometry
import NCG.TransferCount

/-!
Symmetries and padding for exact walks in a symmetric relation.
Loops are allowed in the relation, but are removed when passing to game distances.
-/

open Finset
open scoped Classical

namespace NCG.Transfer

variable {V : Type} {R : V → V → Prop}

/-- Exact reachability after a specified first step and no other one. -/
def exclusive (R : V → V → Prop) (T : ℕ) (u v x : V) : Prop :=
  steps R T v x ∧ ∀ w, R u w → steps R T w x → w = v

/-- The two permutations act on opposite sides in the compatibility graph.
They need not be the same permutation. -/
theorem map_steps (hs : ∀ x y, R x y → R y x) (σ τ : V ≃ V)
    (hmap : ∀ x y, R (σ x) (τ y) ↔ R x y) (m : ℕ) :
    (∀ x y, steps R (2*m) (σ x) (σ y) ↔ steps R (2*m) x y) ∧
    (∀ x y, steps R (2*m+1) (τ x) (σ y) ↔ steps R (2*m+1) x y) := by
  have inv (x y) : R (τ x) (σ y) ↔ R x y :=
    ⟨fun h => hs _ _ ((hmap y x).mp (hs _ _ h)), fun h => hs _ _ ((hmap y x).mpr (hs _ _ h))⟩
  have odd_of_even (n : ℕ)
      (he : ∀ x y, steps R n (σ x) (σ y) ↔ steps R n x y) (x y : V) :
      steps R (n+1) (τ x) (σ y) ↔ steps R (n+1) x y := by
    rw [steps, steps]
    constructor
    · rintro ⟨z, h, h'⟩
      obtain ⟨w, rfl⟩ := σ.surjective z
      exact ⟨w, (inv _ _).mp h, (he _ _).mp h'⟩
    · rintro ⟨z, h, h'⟩
      exact ⟨σ z, (inv _ _).mpr h, (he _ _).mpr h'⟩
  induction m with
  | zero =>
    have he : ∀ x y, steps R 0 (σ x) (σ y) ↔ steps R 0 x y := by simp [steps]
    exact ⟨he, odd_of_even _ he⟩
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    have he (x y) : steps R (2*m+1+1) (σ x) (σ y) ↔ steps R (2*m+1+1) x y := by
      rw [steps, steps]
      constructor
      · rintro ⟨z, h, h'⟩
        obtain ⟨w, rfl⟩ := τ.surjective z
        exact ⟨w, (hmap _ _).mp h, (ih.2 _ _).mp h'⟩
      · rintro ⟨z, h, h'⟩
        exact ⟨τ z, (hmap _ _).mpr h, (ih.2 _ _).mpr h'⟩
    exact ⟨he, odd_of_even _ he⟩

theorem equal_exclusive (hs : ∀ x y, R x y → R y x)
    {u v w : V} (σ τ : V ≃ V) (hu : σ u = u) (hv : τ v = w)
    (hmap : ∀ x y, R (σ x) (τ y) ↔ R x y)
    {T : ℕ} (ht : T % 2 = 1) :
    Nat.card {x // exclusive R T u v x} = Nat.card {x // exclusive R T u w x} := by
  subst w
  have odd : ∀ x y, steps R T (τ x) (σ y) ↔ steps R T x y := by
    have := (map_steps hs σ τ hmap (T / 2)).2
    rwa [show 2*(T/2)+1 = T by omega] at this
  have perm (x) : R u (τ x) ↔ R u x := by simpa only [hu] using hmap u x
  apply Nat.card_congr
  refine Equiv.subtypeEquiv σ ?_
  intro x
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨(odd _ _).mpr hx, ?_⟩
    intro w hw hw'
    obtain ⟨w, rfl⟩ := τ.surjective w
    exact congrArg τ (hx' w ((perm w).mp hw) ((odd _ _).mp hw'))
  · rintro ⟨hx, hx'⟩
    exact ⟨(odd _ _).mp hx, fun w hw hw' =>
      τ.injective (hx' _ ((perm w).mpr hw) ((odd _ _).mpr hw'))⟩

theorem restore_loops {n : ℕ} {u x : V} (h : steps (eraseLoops R) n u x) :
    steps R n u x := by
  induction n generalizing u with
  | zero => exact h
  | succ n ih =>
    rw [steps] at h ⊢
    obtain ⟨y, hy, hx⟩ := h
    exact ⟨y, hy.1, ih hx⟩

theorem drop_loops {n : ℕ} {u x : V} (h : steps R n u x) :
    ∃ m ≤ n, steps (eraseLoops R) m u x := by
  induction n generalizing u with
  | zero => exact ⟨0, le_rfl, h⟩
  | succ n ih =>
    rw [steps] at h
    obtain ⟨y, hy, hx⟩ := h
    obtain ⟨m, hm, hs⟩ := ih hx
    by_cases hu : u = y
    · subst y
      exact ⟨m, by omega, hs⟩
    · refine ⟨m+1, by omega, ?_⟩
      rw [steps]
      exact ⟨y, ⟨hy, hu⟩, hs⟩

/-- A shorter walk can be extended to one of the two consecutive lengths
T-1,T, using two-step backtracks at the starting vertex. -/
theorem pad {u y x : V} (huy : R u y) (hyu : R y u)
    {m T : ℕ} (hm : m ≤ T) (h : steps R m u x) :
    steps R T u x ∨ ∃ s, T = s + 1 ∧ steps R s u x := by
  induction T, hm using Nat.le_induction with
  | base => exact Or.inl h
  | succ t _ ih =>
    rcases ih with h' | ⟨s, rfl, hs⟩
    · exact Or.inr ⟨_, rfl, h'⟩
    · left
      rw [steps]
      exact ⟨y, huy, by rw [steps]; exact ⟨u, hyu, hs⟩⟩

variable [Fintype V]

theorem exclusive_private (hs : ∀ x y, R x y → R y x)
    (hc : conn (eraseLoops R)) {u v x : V} {T : ℕ}
    (huv : R u v) (hu : 2 ≤ (nbr R u).card) (hx : exclusive R T u v x)
    (hnu : ¬ steps R T u x) :
    x ∈ priv (eraseLoops R) (T+1) u v := by
  have hd : T+1 ≤ dist (eraseLoops R) u x := by
    by_contra! h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hu
    have alt : ∃ w, R u w ∧ w ≠ v := by
      by_cases hav : a = v
      · exact ⟨b, (mem_filter.mp hb).2, hav ▸ hab.symm⟩
      · exact ⟨a, (mem_filter.mp ha).2, hav⟩
    obtain ⟨w, hw, hwv⟩ := alt
    have hm : dist (eraseLoops R) u x ≤ T := by omega
    rcases pad hw (hs _ _ hw) hm (restore_loops (dist_steps hc u x)) with h0 | ⟨s, rfl, hs'⟩
    · exact hnu h0
    · exact hwv (hx.2 w hw (by rw [steps]; exact ⟨u, hs _ _ hw, hs'⟩))
  have he : dist (eraseLoops R) u x = T+1 := by
    have hstep : steps R (T+1) u x := by rw [steps]; exact ⟨v, huv, hx.1⟩
    obtain ⟨m, hm, hs'⟩ := drop_loops hstep
    exact le_antisymm ((dist_le hs').trans hm) hd
  refine mem_filter.mpr ⟨mem_univ _, he, ?_⟩
  intro z hz hzx
  have hm : steps (eraseLoops R) (dist (eraseLoops R) z x + 1) u x := by
    rw [steps]
    exact ⟨z, hz, dist_steps hc z x⟩
  have he' : dist (eraseLoops R) z x = T := by have := dist_le hm; omega
  have hw := restore_loops (dist_steps hc z x)
  rw [he'] at hw
  exact hx.2 z hz.1 hw

end NCG.Transfer
