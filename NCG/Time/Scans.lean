import NCG.Time.Language

/-!
# One-pass reductions of materialized arrays

The second component counts visits. Each successor case reads one input
cell and updates one accumulator. All reads use the original array and a
direct index, avoiding a chain of functions for successive suffixes.
Even the Boolean reductions and first-index search make a full pass.
-/

namespace NCG.Time
open Finset

variable {m : ℕ}

/-- The first k entries of a fixed array. The recursion returns both the
accumulated value and the number of cells processed. -/
private def scan {A B : Type} (f : Fin m → A) (initial : B)
    (step : ℕ → B → A → B) : (k : ℕ) → k ≤ m → B × ℕ
  | 0, _ => (initial, 0)
  | k+1, h =>
    let prev := scan f initial step k (Nat.le_of_succ_le h)
    let cell := f ⟨k, h⟩
    (step k prev.1 cell, prev.2 + 1)

private theorem scan_eq {A B : Type} (f : Fin m → A) (initial : B)
    (step : ℕ → B → A → B) (spec : (k : ℕ) → (Fin k → A) → B)
    (empty : ∀ a, spec 0 a = initial)
    (next : ∀ (k : ℕ), k < m → ∀ a : Fin (k+1) → A,
      spec (k+1) a = step k (spec k (fun i => a i.castSucc)) (a (Fin.last k))) :
    scan f initial step m le_rfl = (spec m f, m) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      scan f initial step k hk = (spec k (fun i => f (Fin.castLE hk i)), k) from
    h m le_rfl
  intro k hk
  induction k with
  | zero => rw [scan, empty]
  | succ k ih => rw [scan, ih, next k hk]; rfl

def scanAny (f : Fin m → Bool) : Bool × ℕ :=
  scan f false (fun _ a b => a || b) m le_rfl

theorem scanAny_eq (f : Fin m → Bool) :
    scanAny f = (decide (∃ i, f i = true), m) := by
  refine scan_eq f false (fun _ a b => a || b)
    (fun _ a => decide (∃ i, a i = true)) ?_ ?_
  · intro a; simp
  · intro k _ a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.or_eq_true, Fin.exists_fin_succ']

def scanAll (f : Fin m → Bool) : Bool × ℕ :=
  scan f true (fun _ a b => a && b) m le_rfl

theorem scanAll_eq (f : Fin m → Bool) :
    scanAll f = (decide (∀ i, f i = true), m) := by
  refine scan_eq f true (fun _ a b => a && b)
    (fun _ a => decide (∀ i, a i = true)) ?_ ?_
  · intro a; simp
  · intro k _ a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, Fin.forall_fin_succ']

/-- Accumulate the raw sum. The language clips the final result once. -/
def scanSum (f : Fin m → ℕ) : ℕ × ℕ :=
  scan f 0 (fun _ a b => a + b) m le_rfl

theorem scanSum_eq (f : Fin m → ℕ) :
    scanSum f = (∑ i, f i, m) := by
  refine scan_eq f 0 (fun _ a b => a + b) (fun _ a => ∑ i, a i) ?_ ?_
  · intro a; simp
  · intro k _ a
    exact Fin.sum_univ_castSucc a

def scanMax (f : Fin m → ℕ) : ℕ × ℕ :=
  scan f 0 (fun _ a b => max a b) m le_rfl

theorem scanMax_eq (f : Fin m → ℕ) :
    scanMax f = (univ.sup f, m) := by
  refine scan_eq f 0 (fun _ a b => max a b) (fun _ a => univ.sup a) ?_ ?_
  · intro a; simp
  · intro k _ a
    have eq (z : ℕ) : univ.sup a ≤ z ↔
        max (univ.sup (fun i : Fin k => a i.castSucc)) (a (Fin.last k)) ≤ z := by
      simp only [Finset.sup_le_iff, mem_univ, forall_const, max_le_iff, Fin.forall_fin_succ']
    exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

/-- Return m when no index is marked. -/
def scanFirst (f : Fin m → Bool) : ℕ × ℕ :=
  scan f m (fun i a b => if b then min i a else a) m le_rfl

private def firstAt (bound k : ℕ) (f : Fin k → Bool) : ℕ :=
  let q := univ.filter (fun i => f i = true)
  if h : q.Nonempty then (q.min' h).val else bound

private theorem firstAt_le_iff {k : ℕ} (h : k ≤ m) (f : Fin k → Bool) (z : ℕ) :
    firstAt m k f ≤ z ↔ m ≤ z ∨ ∃ i, f i = true ∧ i.val ≤ z := by
  let q := univ.filter (fun i => f i = true)
  have mem (i : Fin k) : i ∈ q ↔ f i = true := by simp [q]
  by_cases hn : q.Nonempty
  · rw [firstAt, dif_pos hn]
    constructor
    · exact fun hz => Or.inr ⟨_, (mem _).mp (min'_mem q hn), hz⟩
    · rintro (hz | ⟨i, hi, hz⟩)
      · exact (q.min' hn).isLt.le.trans (h.trans hz)
      · exact le_trans (show (q.min' hn).val ≤ i.val from min'_le q i ((mem i).mpr hi)) hz
  · rw [firstAt, dif_neg hn]
    exact ⟨Or.inl, fun e => e.elim id fun ⟨i, hi, _⟩ => (hn ⟨i,(mem i).mpr hi⟩).elim⟩

theorem scanFirst_eq (f : Fin m → Bool) :
    scanFirst f =
      ((let q := univ.filter (fun i => f i = true)
        if h : q.Nonempty then (q.min' h).val else m), m) := by
  refine scan_eq f m (fun i a b => if b then min i a else a) (firstAt m) ?_ ?_
  · intro a; simp [firstAt]
  · intro k hk a
    have eq (z : ℕ) : firstAt m (k+1) a ≤ z ↔
        (if a (Fin.last k) then min k (firstAt m k (fun i => a i.castSucc))
         else firstAt m k (fun i => a i.castSucc)) ≤ z := by
      rw [firstAt_le_iff hk, Fin.exists_fin_succ']
      cases a (Fin.last k) <;>
        simp only [Fin.val_castSucc, Fin.val_last, Bool.false_eq_true, if_true, if_false,
          true_and, false_and, or_false, min_le_iff, firstAt_le_iff hk.le]
      exact (or_assoc ..).symm.trans (or_comm ..)
    exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

end NCG.Time
