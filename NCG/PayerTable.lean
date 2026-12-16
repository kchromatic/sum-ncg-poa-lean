import NCG.Deterministic

/-!
# Computing the payer assignment from finite graph data

With decidable adjacency and equality, a matrix of distances and a table
of orientable pieces, `computeProfile` implements the steps following
graph preprocessing. The proof `computeProfile_eq` identifies this output
with the profile verified by `profile_spec`. It only requires correctness
of the matrix. Correctness of the supplied decomposition is used in
`profile_spec`, separately from the computation.

The two preprocessing inputs are explicit. This module does not implement
all-pairs shortest paths or the construction of the decomposition.
-/

namespace NCG.Deterministic
open Finset
variable {V : Type}

/-- At distance L, a neighbour of the source lies in the destination's
open L-ball exactly when it is a possible shortest first step.
Distances are written in the direction of travel. -/
theorem first_step_iff {G : V → V → Prop} (hc : conn G) {u z x : V} {L : ℕ}
    (hu : dist G u x = L) (hz : G u z) : dist G z x < L ↔ dist G z x + 1 = L := by
  have hw : steps G (dist G z x + 1) u x := by
    rw [steps]
    exact ⟨z, hz, dist_steps hc z x⟩
  have h := dist_le hw
  omega

variable [Fintype V] [DecidableEq V]

/-- Count a private-set intersection from the matrix and adjacency. -/
def computeWeight (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (L : ℕ) (c : Pair G) (v : V) : ℕ :=
  (univ.filter fun x => (D c.val.1 x = L ∧
    ∀ z, G c.val.1 z → D z x + 1 = L → z = v) ∧ D c.val.2 x < L).card

/-- Take the largest intersection of balls with distinct centres. -/
def computeOverlap (D : V → V → ℕ) (L : ℕ) : ℕ :=
  (univ : Finset (V × V)).sup (fun p => if p.1 = p.2 then 0 else
    (univ.filter fun x => D p.1 x < L ∧ D p.2 x < L).card)

variable {m : ℕ}

/-- The two possible integer loads from each row for each constraint. -/
def computeTable (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (L : ℕ) (E : Fin m → V → Bool → Finset V) (i : Fin m) (c : Pair G) (b : Bool) : ℕ :=
  ∑ v ∈ E i c.val.1 b, computeWeight G D L c v

/-- All operations here, including the greedy choice of directions, are
executable on finite inputs. D and E are given as part of the input. -/
def computeProfile (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (L : ℕ) (E : Fin m → V → Bool → Finset V) (u : V) : Finset V :=
  univ.biUnion (fun i => E i u (orient (computeOverlap D L) (computeTable G D L E) i))

theorem computeWeight_eq (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (hD : D = dist G) (hc : conn G) (L : ℕ) (c : Pair G) (v : V) :
    computeWeight G D L c v = weight G L c v := by
  subst D
  unfold computeWeight weight
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_inter, priv, ball]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨hu,h⟩
    exact ⟨hu, fun z hz hx => h z hz ((first_step_iff hc hu hz).mp hx)⟩
  · rintro ⟨hu,h⟩
    exact ⟨hu, fun z hz hx => h z hz ((first_step_iff hc hu hz).mpr hx)⟩

theorem computeOverlap_eq (G : V → V → Prop) (D : V → V → ℕ)
    (hD : D = dist G) (L : ℕ) : computeOverlap D L = maxOverlap G L := by
  subst D
  unfold computeOverlap maxOverlap
  congr 1
  funext p
  by_cases h : p.1 = p.2
  · simp [h]
  · simp only [if_neg h]
    congr 1
    ext x
    simp [ball]

theorem computeTable_eq (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (hD : D = dist G) (hc : conn G) (L : ℕ) (E : Fin m → V → Bool → Finset V) :
    computeTable G D L E = table G L E := by
  funext i c b
  simp only [computeTable, table, computeWeight_eq G D hD hc]

theorem computeProfile_eq (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (hD : D = dist G) (hc : conn G) (L : ℕ) (E : Fin m → V → Bool → Finset V) :
    computeProfile G D L E = profile G L E := by
  funext u
  unfold computeProfile profile
  rw [computeTable_eq G D hD hc, computeOverlap_eq G D hD]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    congr 3
    exact Subsingleton.elim _ _

/-! ### Counting tentative potential entries

Instead of recursively evaluating the preceding vector on each access,
store one entry per constraint in a finite map. Count actual entries in
both tentative maps, including the rejected choice. This measures the
number of potential updates. It does not count map lookups, checks of
adjacency, or individual machine instructions.
-/

section Cached
variable {C : Type} [Fintype C]

/-- A finite map with one entry per constraint. -/
def snapshot (w : C → ℕ) : Finset (C × ℕ) :=
  univ.map ⟨fun c => (c,w c), fun _ _ h => congrArg Prod.fst h⟩

/-- Look up a stored numerator. -/
def readout [DecidableEq C] (s : Finset (C × ℕ)) (c : C) : ℕ :=
  ∑ p ∈ s, if p.1 = c then p.2 else 0

private theorem snapshot_sum (w : C → ℕ) :
    (∑ p ∈ snapshot w, p.2) = ∑ c, w c := by simp [snapshot]

private theorem snapshot_card (w : C → ℕ) :
    (snapshot w).card = Fintype.card C := by simp [snapshot]

variable [DecidableEq C]

private theorem readout_snapshot (w : C → ℕ) : readout (snapshot w) = w := by
  funext c
  simp [readout, snapshot]

private theorem readout_choice (μ : ℕ) (a : C → Bool → ℕ) (w : C → ℕ) (b : Bool) :
    readout (if b then snapshot (update μ a w true) else snapshot (update μ a w false)) =
      update μ a w b := by
  cases b <;> simp [readout_snapshot]

/-- A cached implementation of `greedy`. Return the choices and the
total number of tentative entries generated across the two directions.
The true direction wins ties, as it does for `bit`. -/
def counted (μ : ℕ) : (j : ℕ) → (Fin j → C → Bool → ℕ) → (C → ℕ) →
    (Fin j → Bool) × ℕ
  | 0, _, _ => (Fin.elim0, 0)
  | j+1, a, w =>
    let t := snapshot (update μ (a 0) w true)
    let f := snapshot (update μ (a 0) w false)
    let b := decide ((∑ p ∈ t, p.2) ≤ (∑ c, w c) * (10 * μ))
    let next := counted μ j (fun i => a i.succ) (readout (if b then t else f))
    (Fin.cons b next.1, next.2 + t.card + f.card)

/-- The cache leaves the algorithm's output unchanged. -/
theorem counted_eq (μ j : ℕ) (a : Fin j → C → Bool → ℕ) (w : C → ℕ) :
    counted μ j a w = (greedy μ j a w, 2 * j * Fintype.card C) := by
  induction j generalizing w with
  | zero => simp [counted, greedy]
  | succ j ih =>
    simp only [counted, greedy, ih, snapshot_sum, snapshot_card, readout_choice, bit]
    congr 1
    ring

end Cached

/-- Cached computation of all the payers at once, with an update count.
This function uses only finite data, exact comparisons and arithmetic. -/
def run (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (L : ℕ) (E : Fin m → V → Bool → Finset V) : (V → Finset V) × ℕ :=
  let out := counted (computeOverlap D L) m (computeTable G D L E) (fun _ => 1)
  (fun u => univ.biUnion (fun i => E i u (out.1 i)), out.2)

theorem run_profile (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (hD : D = dist G) (hc : conn G) (L : ℕ) (E : Fin m → V → Bool → Finset V) :
    (run G D L E).1 = profile G L E := by
  rw [← computeProfile_eq G D hD hc L E]
  funext u
  simp only [run, counted_eq, computeProfile, orient]

/-- For the row bound from `bounded_decomposition`, at most 2n⁴
tentative entries are generated by the whole orientation procedure. -/
theorem run_updates (G : V → V → Prop) [DecidableRel G] (D : V → V → ℕ)
    (L : ℕ) (E : Fin m → V → Bool → Finset V)
    (hm : m ≤ Fintype.card V * Fintype.card V) (hn : 2 ≤ Fintype.card V) :
    (run G D L E).2 ≤ 2 * Fintype.card V ^ 4 := by
  have hc : Fintype.card (Pair G) < Fintype.card V * Fintype.card V := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    rw [← Fintype.card_prod]
    exact Fintype.card_subtype_lt (x := (v,v)) (by simp)
  simp only [run, counted_eq]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hc.le).trans ?_
  exact le_of_eq (by ring)

end NCG.Deterministic
