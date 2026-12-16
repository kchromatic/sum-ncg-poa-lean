import NCG.Time.Interface

/-!
# A bounded array implementation of the decomposition

The original algorithm returns a dependent list of the nonempty pieces.
Here we reserve n² matrix slots, filling unused slots with the zero matrix.
Both versions choose the same directed piece from the same residual graph at
each index. In particular the orientation convention is preserved, including
the order in which the subsequent potential algorithm sees its constraints.
-/

namespace NCG.Time
open Finset Budget

namespace Decomp

variable {n : ℕ}

private abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

private def chosen (D : Edges n) : Edges n := selected findPiece D
private def trim (D : Edges n) : Edges n := removeBoth D (chosen D)

/-- The residual graph prior to selecting row i. -/
private def graphAt (D : Edges n) : ℕ → Edges n
  | 0 => D
  | i + 1 => graphAt (trim D) i

private theorem graphAt_succ (D : Edges n) (i : ℕ) :
    graphAt D (i + 1) = trim (graphAt D i) := by
  induction i generalizing D with
  | zero => rfl
  | succ i ih => exact ih (trim D)

private theorem next_simple {D : Edges n} (hi : ∀ u, ¬ adj D u u)
    (hs : ∀ u v, adj D u v → adj D v u) :
    (∀ u, ¬ adj (trim D) u u) ∧ (∀ u v, adj (trim D) u v → adj (trim D) v u) := by
  refine ⟨fun u h => hi u (mem_filter.mp h).1, ?_⟩
  intro u v h
  obtain ⟨e, a, b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hs u v e, b, a⟩

private theorem trim_lt {D : Edges n} (hi : ∀ u, ¬ adj D u u)
    (hs : ∀ u v, adj D u v → adj D v u) (hne : D ≠ ∅) :
    (trim D).card < D.card := by
  apply removeBoth_lt
  unfold chosen selected
  rw [pairs_adj]
  obtain ⟨⟨u,v⟩, huv⟩ := nonempty_iff_ne_empty.mpr hne
  exact findPiece_spec (adj D) hi hs ⟨u,v,huv⟩

private theorem empty_padding (i : ℕ) :
    chosen (graphAt (∅ : Edges n) i) = ∅ := by
  have he : graphAt (∅ : Edges n) i = ∅ := by
    induction i with
    | zero => rfl
    | succ i ih => rw [graphAt_succ, ih]; simp [trim, removeBoth]
  rw [he]
  simp [chosen, selected, findPiece, pairs, adj]

private theorem table_rows (fuel : ℕ) (D : Edges n) (hD : D.card ≤ fuel)
    (hi : ∀ u, ¬ adj D u u) (hs : ∀ u v, adj D u v → adj D v u) :
    let E := tableLoop findPiece fuel D
    (∀ i : Fin E.1, ∀ u v b, v ∈ E.2 i u b ↔
      (if b then (u,v) else (v,u)) ∈ chosen (graphAt D i.val)) ∧
    ∀ i, E.1 ≤ i → chosen (graphAt D i) = ∅ := by
  induction fuel generalizing D with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    subst D
    exact ⟨fun i => Fin.elim0 i, fun i _ => empty_padding i⟩
  | succ fuel ih =>
    rw [tableLoop]
    by_cases h : D = ∅
    · rw [if_pos h, h]
      exact ⟨fun i => Fin.elim0 i, fun i _ => empty_padding i⟩
    rw [if_neg h]
    obtain ⟨hi',hs'⟩ := next_simple hi hs
    obtain ⟨ok,pad⟩ := ih (trim D) (Nat.le_of_lt_succ ((trim_lt hi hs h).trans_le hD)) hi' hs'
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro u v b
        change v ∈ row (chosen D) u b ↔ _ ∈ chosen D
        simp [row]
      · intro u v b
        exact ok j u v b
    · rintro (_|i) hge
      · exact False.elim (Nat.not_succ_le_zero _ hge)
      exact pad i (Nat.le_of_succ_le_succ hge)


private def encode (D : Edges n) : Matrix n Bool := fun u v => decide ((u,v) ∈ D)

private theorem adj_encode (D : Edges n) : rel (encode D) = adj D := by
  funext u v
  simp [rel, encode, adj]

private theorem encode_rel (g : Matrix n Bool) : encode (pairs (rel g)) = g := by
  funext u v
  simp [encode, rel, pairs]

private theorem simple_graphAt (D : Edges n) (hi : ∀ u, ¬ adj D u u)
    (hs : ∀ u v, adj D u v → adj D v u) (i : ℕ) :
    (∀ u, ¬ adj (graphAt D i) u u) ∧ (∀ u v, adj (graphAt D i) u v → adj (graphAt D i) v u) := by
  induction i with
  | zero => exact ⟨hi,hs⟩
  | succ i ih => rw [graphAt_succ]; exact next_simple ih.1 ih.2

private abbrev Acc := Ty.prod BM Pieces
private abbrev Step := Ty.prod BM (.prod .num Acc)

/-- The first input is the selected directed piece. Remove its edges
in both directions from the residual graph and store the orientation. -/
private def storePiece : Term Step Acc :=
  let a : Term Step BM := .fst .arg
  let i : Term Step .num := .fst (.snd .arg)
  let g : Term Step BM := .fst (.snd (.snd .arg))
  let rows : Term Step Pieces := .snd (.snd (.snd .arg))
  let nextG : Term Step BM := .tab .v (.tab .v
    (.and (g.up.up.at2 Term.ix.up .ix)
      (.and (.not (a.up.up.at2 Term.ix.up .ix)) (.not (a.up.up.at2 .ix Term.ix.up)))))
  let nextRows : Term Step Pieces := .tab .e
    (.cond (.eq .ix i.up) a.up (rows.up.get .ix))
  .pair nextG nextRows

/-- The selected piece is evaluated once and passed as data. -/
private def advance (find : Term BM BM) : Term Step Acc :=
  storePiece.comp (.pair (find.comp (.fst (.snd (.snd .arg)))) (.snd .arg))

private def initial : Term BM Acc := .pair .arg (.tab .e (.tab .v (.tab .v (.bool false))))

private theorem store_eval (A D : Edges n) (i : ℕ) (rows : Fin (n*n) → Matrix n Bool) :
    storePiece.eval n (encode A, i, encode D, rows) =
      (encode (removeBoth D A), fun j : Fin (n*n) => if j.val = i then encode A else rows j) := by
  apply Prod.ext
  · funext u v
    simp [storePiece, Term.eval, Term.at2, Term.up, Term.ix, Span.len, encode, removeBoth]
  · funext j
    simp [storePiece, Term.eval, Term.up, Term.ix, Span.len]

variable (find : Term BM BM)
    (hf : ∀ {n : ℕ} (g : Matrix n Bool) (_ : ∀ u, ¬ rel g u u) (_ : ∀ u v, rel g u v → rel g v u),
        find.eval n g = findPiece (rel g))

private def states (g : Matrix n Bool) (t : ℕ) :
    Matrix n Bool × (Fin (n*n) → Matrix n Bool) :=
  iter (fun i a => (advance find).eval n (g,i,a)) (initial.eval n g) t

include hf

private theorem find_chosen (D : Edges n) (hi : ∀ u, ¬ adj D u u)
    (hs : ∀ u v, adj D u v → adj D v u) : find.eval n (encode D) = encode (chosen D) := by
  rw [hf (encode D) (by rwa [adj_encode]) (by rwa [adj_encode])]
  have fe : ∀ (G H : Fin n → Fin n → Prop) [DecidableRel G] [DecidableRel H],
      G = H → findPiece G = findPiece H := by
    intro G H iG iH eq
    subst H
    cases Subsingleton.elim iG iH
    rfl
  rw [fe _ _ (adj_encode D)]
  funext u v
  simp [encode, chosen, selected, pairs]

private theorem states_spec (D : Edges n) (hi : ∀ u, ¬ adj D u u)
    (hs : ∀ u v, adj D u v → adj D v u) (t : ℕ) :
    (states find (encode D) t).1 = encode (graphAt D t) ∧
    ∀ j : Fin (n*n), j.val < t →
      (states find (encode D) t).2 j = encode (chosen (graphAt D j.val)) := by
  induction t with
  | zero => exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ t ih =>
    let rows := (states find (encode D) t).2
    have e : states find (encode D) (t+1) =
        storePiece.eval n (find.eval n (states find (encode D) t).1,
          t,(states find (encode D) t).1,rows) := by
      unfold rows states advance
      simp only [iter, Term.eval]
    have hsimp := simple_graphAt D hi hs t
    rw [e, ih.1, find_chosen find hf _ hsimp.1 hsimp.2, store_eval, graphAt_succ]
    refine ⟨rfl,?_⟩
    intro j hj
    by_cases h : j.val = t
    · simp [h]
    · exact (if_neg h).trans (ih.2 j (by omega))

end Decomp
open Decomp

/-- A fixed number of rounds, one for each of the n² slots. -/
def pieces (find : Term BM BM) : Term BM Pieces :=
  .snd (.loop .e initial (advance find))


/-- The nonzero prefix realizes the original dependent table entry by entry;
all later slots encode empty orientations. -/
theorem pieces_eval (find : Term BM BM)
    (hf : ∀ {n : ℕ} (g : Matrix n Bool) (_ : ∀ u, ¬ rel g u u) (_ : ∀ u v, rel g u v → rel g v u),
        find.eval n g = findPiece (rel g))
    {n : ℕ} (g : Matrix n Bool) (hi : ∀ u, ¬ rel g u u) (hs : ∀ u v, rel g u v → rel g v u) :
    Represents ((pieces find).eval n g) (pieceTable findPiece (rel g)).2 := by
  let D := pairs (rel g)
  have simple : ∀ u, ¬ adj D u u := by unfold D; rwa [pairs_adj]
  have symm : ∀ u v, adj D u v → adj D v u := by unfold D; rwa [pairs_adj]
  have tab (j : Fin (n*n)) :
      (pieces find).eval n g j = encode (chosen (graphAt D j.val)) := by
    have e := (states_spec find hf D simple symm (n*n)).2 j j.isLt
    rw [show encode D = g from encode_rel g] at e
    exact e
  have bound : (pieceTable findPiece (rel g)).1 ≤ n*n := by
    simpa only [Fintype.card_fin, sq] using
      (pieceTable_spec findPiece findPiece_spec (rel g) hi hs).1
  obtain ⟨hlive,hpad⟩ := table_rows D.card D le_rfl simple symm
  refine ⟨bound, ?_, ?_⟩
  · intro i u v b
    rw [tab]
    refine Iff.trans ?_ (hlive i u v b).symm
    cases b <;> simp [bitAt, encode]
  · intro i hi' u v
    rw [tab, hpad i.val hi']
    simp [encode]

end NCG.Time
