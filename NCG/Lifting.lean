import NCG.FoldWalk
import NCG.TransferWalk
import NCG.Counts

/-!
# Lifting, projection and covering in the compatibility graph

The simple graph uses 'eraseLoops R'. The projection to R retains all m
steps, even when two consecutive flags project to the same vertex. Erasing
the stationary steps can then only decrease the length.
-/

open DegreeDiameter

namespace NCG.Fold
noncomputable section

abbrev H (K : Type) [Field K] (k : ℕ) := FlagVertex K (Space K (2*k+1)) (2*k+1)

variable {K : Type} [Field K] {k m : ℕ}

/-- The even member of the pair identified under orthogonal polarity. -/
def project : H K k → E K k
  | .inl u => u
  | .inr Y => (pol K k).symm Y

/-- Lemma 3.3(a), using exact lengths in the simple graph. -/
theorem lift_simple {u v : E K k} (h : steps (eraseLoops R) m u v) :
    (m%2 = 0 → flagReach (.inl u) m (.inl v)) ∧
    (m%2 = 1 → flagReach (.inr (pol K k u)) m (.inl v)) :=
  lift_steps (Transfer.restore_loops h)

theorem project_step {A B : H K k} (h : flagStep A B) : R (project A) (project B) := by
  cases A <;> cases B
  · contradiction
  · simpa only [R, project, flagStep, Equiv.apply_symm_apply] using h
  · apply symm
    simpa only [R, project, flagStep, Equiv.apply_symm_apply] using h
  · contradiction

private theorem snoc {u v w : E K k} (h : steps R m u v) (hw : R v w) :
    steps R (m+1) u w := by
  induction m generalizing u with
  | zero =>
    rw [steps] at h
    rw [h, steps]
    exact ⟨w, hw, by rw [steps]⟩
  | succ m ih =>
    rw [steps] at h ⊢
    obtain ⟨x,hx,p⟩ := h
    exact ⟨x,hx,ih p⟩

theorem project_exact {A B : H K k} (h : flagReach A m B) :
    steps R m (project A) (project B) := by
  induction m generalizing B with
  | zero =>
    rw [flagReach] at h
    rw [steps,h]
  | succ m ih =>
    rw [flagReach] at h
    obtain ⟨C,p,hc⟩ := h
    exact snoc (ih p) (project_step hc)

/-- Lemma 3.3(b) for arbitrary endpoints, with stationary steps suppressed. -/
theorem project_simple {A B : H K k} (h : flagReach A m B) :
    ∃ ℓ ≤ m, steps (eraseLoops R) ℓ (project A) (project B) :=
  Transfer.drop_loops (project_exact h)

theorem project_distance {A : H K k} {x : E K k} (h : flagReach A m (.inl x)) :
    dist (eraseLoops R) (project A) x ≤ m := by
  obtain ⟨_,hle,p⟩ := project_simple h
  exact (dist_le p).trans hle

/-- Exact endpoints on the even side correspond to exact walks in R. -/
theorem even_endpoints (u x : E K k) (hm : m%2=0) :
    flagReach (.inl u) m (.inl x) ↔ steps R m u x :=
  ⟨fun h ↦ project_exact (k := k) h, fun h ↦ (lift_steps h).1 hm⟩

theorem odd_endpoints (u x : E K k) (hm : m%2=1) :
    flagReach (.inr (pol K k u)) m (.inl x) ↔ steps R m u x := by
  refine ⟨?_, fun h ↦ (lift_steps h).2 hm⟩
  intro h
  simpa only [project, Equiv.symm_apply_apply] using project_exact (k := k) h

/-- Lemma 4.3. Every even flag reaches every even flag in exactly 2k steps. -/
theorem covering (u x : E K k) : flagReach (.inl u) (2*k) (.inl x) :=
  (lift_steps (cover u x)).1 (by omega)

theorem covering_distance (u x : E K k) : dist (eraseLoops R) u x ≤ 2*k :=
  project_distance (k := k) (covering u x)

/-- The order bound in Lemma 4.3 follows by counting walks from a single
coordinate flag. -/
theorem covering_order (K : Type) [Field K] [Finite K] (k : ℕ) :
    Nat.card (E K k) ≤ ((Nat.card K+1)^k)^(2*k) := by
  letI : Fintype (E K k) := Fintype.ofFinite _
  let u : E K k := PartialFlag.ofComplete 0
    (CompleteFlag.ofBasis (Pi.basisFun K (Fin (2*k+1))))
  have h := card_steps_le (G := R) (fun x ↦ (regular_card x).le) (2*k) u
  simpa only [cover u, Finset.filter_true, Finset.card_univ,
    Nat.card_eq_fintype_card (α := E K k)] using h

end
end NCG.Fold
