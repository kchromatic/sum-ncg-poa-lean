import NCG.Time.Language
import NCG.FindPiece

/-!
# A bounded program for the greedy path search

A live state stores the number of edges and the vertex sequence in a
length-n vector. Length zero marks a finished state whose matrix is the
selected set of arcs. We prove that padding a finished state with idle
iterations gives exactly the directed piece chosen by Budget.findPiece.
-/

namespace NCG.Time

open Finset Budget

namespace Search

abbrev PathTy := Ty.vec .v .num
abbrev StateTy := Ty.prod .num (.prod PathTy BM)
abbrev DataTy := Ty.prod BM (.prod .num PathTy)
abbrev State (n : ℕ) := ℕ × (Fin n → ℕ) × Matrix n Bool

variable {Γ : Ty}

/-- Mask of the forward arcs, with an optional closing edge. -/
def arcs (m : Term Γ .num) (x : Term Γ PathTy) (closed : Bool) : Term Γ BM :=
  .tab .v (.tab .v
    (.or
      (.any .v
        (.and (.lt .ix m.up.up.up)
          (.and (.eq (.get x.up.up.up .ix) (.up (.up .ix)))
            (.eq (.get x.up.up.up (.add .ix (.num 1))) (.up .ix)))))
      (.and (.bool closed)
        (.and (.eq (.get x.up.up m.up.up) (.up .ix))
          (.eq (.get x.up.up (.num 0)) .ix)))))

def empty (Γ : Ty) : Term Γ BM := .tab .v (.tab .v (.bool false))

/-- The extra neighbour of least index, using n as the sentinel. -/
def extra (g : Term Γ BM) (x : Term Γ PathTy) : Term Γ .num :=
  .first .v
    (.and (.at2 g.up (.get x.up (.num 0)) .ix)
      (.not (.eq .ix (.get x.up (.num 1)))))

/-- Try the other endpoint if the first one cannot be extended. -/
def prepare (g : Term Γ BM) (m : Term Γ .num) (x : Term Γ PathTy) : Term Γ PathTy :=
  .cond (.lt (extra g x) .size) x
    (.tab .v (.get x.up (.sub m.up .ix)))

def occurrence (m : Term Γ .num) (x : Term Γ PathTy) (u : Term Γ .num) : Term Γ .num :=
  .first .v (.and (.le .ix m.up) (.eq (.get x.up .ix) u.up))

def prepend (x : Term Γ PathTy) (u : Term Γ .num) : Term Γ PathTy :=
  .tab .v (.cond (.eq .ix (.num 0)) u.up (.get x.up (.sub .ix (.num 1))))

/-- Finish on a repeated vertex or a path with two leaf endpoints.
When neither condition holds, add the new vertex. -/
def extend (m : Term Γ .num) (y : Term Γ PathTy) (u : Term Γ .num) : Term Γ StateTy :=
  let j := occurrence m y u
  .cond (.lt u .size)
    (.cond (.lt j .size)
      (.pair (.num 0) (.pair y (arcs j y true)))
      (.pair (.add m (.num 1)) (.pair (prepend y u) (empty Γ))))
    (.pair (.num 0) (.pair y (arcs m y false)))

def prepared : Term DataTy StateTy :=
  let t : Term DataTy DataTy := .arg
  extend t.snd.fst t.snd.snd (extra t.fst t.snd.snd)

def advance (g : Term Γ BM) (s : Term Γ StateTy) : Term Γ StateTy :=
  .cond (.eq s.fst (.num 0)) s
    (.comp prepared (.pair g (.pair s.fst (prepare g s.fst s.snd.fst))))

def firstStart (g : Term Γ BM) : Term Γ .num :=
  .first .v (.any .v (.at2 g.up.up (.up .ix) .ix))

def firstEnd (g : Term Γ BM) (u : Term Γ .num) : Term Γ .num :=
  .first .v (.at2 g.up u.up .ix)

def beginAt (g : Term Γ BM) (u v : Term Γ .num) : Term Γ BM :=
  let x : Term Γ PathTy := .tab .v (.cond (.eq .ix (.num 0)) u.up v.up)
  let init : Term Γ StateTy := .pair (.num 1) (.pair x (empty Γ))
  let s : Term Γ StateTy := .loop .v init (advance g.up (.snd (.snd .arg)))
  s.snd.snd

end Search

/-- Bounded piece search, including the empty graph. -/
def find : Term BM BM :=
  let g : Term BM BM := .arg
  let u := Search.firstStart g
  let v := Search.firstEnd g u
  .cond (.lt u .size)
    (.cond (.lt v .size) (Search.beginAt g u v) (Search.empty BM))
    (Search.empty BM)


namespace Search

variable {n m : ℕ}

private def getNat (a : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then a ⟨i,h⟩ else 0

private def entry (g : Matrix n Bool) (i j : ℕ) : Bool :=
  if hj : j < n then
    (if hi : i < n then g ⟨i,hi⟩ else fun _ => false) ⟨j,hj⟩
  else false

private theorem entry_fin (g : Matrix n Bool) (i j : Fin n) :
    entry g i.val j.val = g i j := by simp [entry]

private def pack (x : ℕ → Fin n) : Fin n → ℕ := fun i => (x i.val).val

private theorem get_pack (x : ℕ → Fin n) {i : ℕ} (hi : i < n) :
    getNat (pack x) i = (x i).val := by simp [getNat,hi,pack]

private theorem shorter {g : Matrix n Bool} {x : ℕ → Fin n} (hx : Chain (rel g) m x) :
    m < n := by
  have h := Fintype.card_le_of_injective (fun i : Fin (m+1) => x i.val)
    (fun i j he => Fin.ext (hx.inj _ _ (by omega) (by omega) he))
  simp only [Fintype.card_fin] at h
  omega

private theorem inc_ok (h : m < n) : clip n (m+1) = m+1 := by
  apply clip_eq
  exact le_trans (by omega : m+1 ≤ n+3)
    ((le_self_pow₀ (by omega : 1 ≤ n+3) (by decide : (5:ℕ) ≠ 0)).trans (small_le_cap n))

private def pick (q : Finset (Fin n)) : ℕ :=
  if h : q.Nonempty then (q.min' h).val else n

private theorem pick_yes {q : Finset (Fin n)} (h : q.Nonempty) :
    pick q = (q.min' h).val := dif_pos h

private theorem pick_no {q : Finset (Fin n)} (h : ¬q.Nonempty) : pick q = n := dif_neg h

private theorem pick_lt (q : Finset (Fin n)) : pick q < n ↔ q.Nonempty := by
  by_cases h : q.Nonempty
  · rw [pick_yes h]; exact iff_of_true (q.min' h).isLt h
  · rw [pick_no h]; exact iff_of_false (lt_irrefl _) h

/-- The selected prefix index agrees with the minimum in the old path search. -/
private theorem pick_occurrence (m : ℕ) (x : ℕ → Fin n) (u : Fin n) (h : m < n) :
    let seen := (range (m+1)).filter (fun j => x j = u)
    let S := (univ : Finset (Fin n)).filter (fun i => i.val ≤ m ∧ x i.val = u)
    pick S = if he : seen.Nonempty then seen.min' he else n := by
  intro seen S
  have iff_mem (i : Fin n) : i ∈ S ↔ i.val ∈ seen := by simp [seen,S]
  by_cases he : seen.Nonempty
  · rw [dif_pos he]
    let j := seen.min' he
    have hj : j ∈ seen := seen.min'_mem he
    have hjm := mem_range.mp (mem_filter.mp hj).1
    let i : Fin n := ⟨j, by omega⟩
    have hi : i ∈ S := (iff_mem i).mpr hj
    have hs : S.Nonempty := ⟨i, hi⟩
    rw [pick_yes hs]
    exact le_antisymm (show (S.min' hs).val ≤ i.val from S.min'_le i hi)
      (seen.min'_le _ ((iff_mem _).mp (S.min'_mem hs)))
  · rw [dif_neg he]
    apply pick_no
    rintro ⟨i, hi⟩
    exact he ⟨i.val, (iff_mem i).mp hi⟩


/-! Each small semantics below is a definitional unfolding of a program fragment.
Keeping them separate avoids unfolding the whole search in each induction step. -/

private def arcsValue (m : ℕ) (x : Fin n → ℕ) (closed : Bool) : Matrix n Bool := fun u v =>
  decide (∃ i : Fin n,
      (decide (i.val < m) &&
        (decide (getNat x i.val = u.val) && decide (getNat x (clip n (i.val+1)) = v.val))) = true)
    || (closed &&
      (decide (getNat x m = u.val) && decide (getNat x 0 = v.val)))

private theorem arcs_value (x : ℕ → Fin n) (hm : m < n) (closed : Bool) :
    arcsValue m (pack x) closed = Greedy.arcs m x closed := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp only [arcsValue, Greedy.arcs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    get_pack x hm, get_pack x (show 0 < n by omega), Fin.val_inj]
  apply or_congr_left'
  intro _
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨⟨i.val,hi⟩, ?_⟩
    rw [inc_ok i.isLt, get_pack x i.isLt, get_pack x (show i.val+1 < n by omega)] at he
    simpa only [Fin.val_inj] using he
  · rintro ⟨i, hi, hi'⟩
    have him := i.isLt
    refine ⟨⟨i.val,by omega⟩, him, ?_⟩
    change getNat (pack x) i.val = u.val ∧ getNat (pack x) (clip n (i.val+1)) = v.val
    rw [inc_ok (show i.val < n by omega), get_pack x (show i.val < n by omega),
      get_pack x (show i.val+1 < n by omega), hi, hi']
    exact ⟨rfl,rfl⟩

private def extraValue (g : Matrix n Bool) (x : Fin n → ℕ) : ℕ :=
  pick (univ.filter fun i : Fin n =>
    (entry g (getNat x 0) i.val && !(decide (i.val = getNat x 1))) = true)

private theorem extra_value (g : Matrix n Bool) (x : ℕ → Fin n) (hn : 1 < n) :
    extraValue g (pack x) = pick (Greedy.options (rel g) x) := by
  apply congrArg (pick (n := n))
  ext i
  simp [Greedy.options, get_pack x hn, get_pack x (show 0 < n by omega), entry_fin,
    rel, Fin.val_inj]

private def prepareValue (g : Matrix n Bool) (m : ℕ) (x : Fin n → ℕ) : Fin n → ℕ :=
  if decide (extraValue g x < n) = true then x else fun i => getNat x (m-i.val)

private theorem prepare_value (g : Matrix n Bool) (x : ℕ → Fin n) (hn : 1 < n) (hm : m < n) :
    prepareValue g m (pack x) = pack (Greedy.prepare (rel g) m x) := by
  simp only [prepareValue, extra_value g x hn, decide_eq_true_eq, pick_lt, Greedy.prepare]
  split
  · rfl
  · funext i
    exact get_pack x (by omega)

private def occurrenceValue (m : ℕ) (x : Fin n → ℕ) (u : ℕ) : ℕ :=
  pick (univ.filter fun i : Fin n =>
    (decide (i.val ≤ m) && decide (getNat x i.val = u)) = true)

private theorem occurrence_value (x : ℕ → Fin n) (u : Fin n) (hm : m < n) :
    let seen := (range (m+1)).filter (fun j => x j = u)
    occurrenceValue m (pack x) u.val = if he : seen.Nonempty then seen.min' he else n := by
  refine Eq.trans ?_ (pick_occurrence m x u hm)
  apply congrArg (pick (n := n))
  ext i
  simp [get_pack x i.isLt, Fin.val_inj]

private def prependValue (x : Fin n → ℕ) (u : ℕ) : Fin n → ℕ :=
  fun i => if decide (i.val = 0) = true then u else getNat x (i.val - 1)

private theorem prepend_value (x : ℕ → Fin n) (u : Fin n) :
    prependValue (pack x) u.val = pack (fun i => if i = 0 then u else x (i-1)) := by
  funext i
  change (if decide (i.val = 0) = true then u.val else getNat (pack x) (i.val-1)) =
    (if i.val = 0 then u else x (i.val-1)).val
  simp only [decide_eq_true_eq, get_pack x (show i.val-1 < n by omega)]
  split <;> rfl


private def extendValue (m : ℕ) (y : Fin n → ℕ) (u : ℕ) : State n :=
  let j := occurrenceValue m y u
  if decide (u < n) = true then
    if decide (j < n) = true then (0,y,arcsValue j y true)
    else (clip n (m+1), prependValue y u, fun _ _ => false)
  else (0,y,arcsValue m y false)

private def stepValue (g : Matrix n Bool) (_ : ℕ) (s : State n) : State n :=
  if decide (s.1 = 0) = true then s
  else
    let y := prepareValue g s.1 s.2.1
    extendValue s.1 y (extraValue g y)

private def initial (n : ℕ) (u v : ℕ) : State n :=
  (1, (fun i => if decide (i.val = 0) = true then u else v), fun _ _ => false)

private theorem initial_eq (u v : Fin n) :
    initial n u.val v.val =
    (1, pack (fun i => if i = 0 then u else v), fun _ _ => false) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  simp only [initial, decide_eq_true_eq, pack]
  split <;> rfl

private def startValue (g : Matrix n Bool) : ℕ :=
  pick (univ.filter fun i : Fin n => decide (∃ j : Fin n, entry g i.val j.val = true) = true)

private def endValue (g : Matrix n Bool) (u : ℕ) : ℕ :=
  pick (univ.filter fun j : Fin n => entry g u j.val = true)

private def value (g : Matrix n Bool) : Matrix n Bool :=
  let u := startValue g
  let v := endValue g u
  if decide (u < n) = true then
    if decide (v < n) = true then (iter (stepValue g) (initial n u v) n).2.2
    else fun _ _ => false
  else fun _ _ => false

variable {Γ : Ty}
private theorem arcs_eval (m : Term Γ .num) (x : Term Γ PathTy) (b : Bool) (z : Val n Γ) :
    (arcs m x b).eval n z = arcsValue (m.eval n z) (x.eval n z) b := by
  simp only [arcs, Term.eval, Term.ix, Term.up]
  rfl

private theorem extra_eval (g : Term Γ BM) (x : Term Γ PathTy) (z : Val n Γ) :
    (extra g x).eval n z = extraValue (g.eval n z) (x.eval n z) := by
  simp only [extra, Term.eval, Term.ix, Term.up, Term.at2]
  rfl

private theorem occurrence_eval (m : Term Γ .num) (x : Term Γ PathTy) (u : Term Γ .num)
    (z : Val n Γ) :
    (occurrence m x u).eval n z = occurrenceValue (m.eval n z) (x.eval n z) (u.eval n z) := by
  simp only [occurrence, Term.eval, Term.ix, Term.up]
  rfl

private theorem prepend_eval (x : Term Γ PathTy) (u : Term Γ .num) (z : Val n Γ) :
    (prepend x u).eval n z = prependValue (x.eval n z) (u.eval n z) := by
  simp only [prepend, Term.eval, Term.ix, Term.up]
  rfl

private theorem prepare_eval (g : Term Γ BM) (m : Term Γ .num) (x : Term Γ PathTy) (z : Val n Γ) :
    (prepare g m x).eval n z = prepareValue (g.eval n z) (m.eval n z) (x.eval n z) := by
  simp only [prepare, Term.eval, Term.ix, Term.up, extra_eval]
  rfl

private theorem extend_eval (m : Term Γ .num) (y : Term Γ PathTy) (u : Term Γ .num)
    (z : Val n Γ) :
    (extend m y u).eval n z = extendValue (m.eval n z) (y.eval n z) (u.eval n z) := by
  simp only [extend, Term.eval, occurrence_eval, prepend_eval, arcs_eval, empty]
  rfl

private theorem advance_eval (g : Term Γ BM) (s : Term Γ StateTy) (z : Val n Γ) :
    (advance g s).eval n z = stepValue (g.eval n z) 0 (s.eval n z) := by
  simp only [advance, Term.eval, prepare_eval, prepared, extend_eval, extra_eval]
  rfl

private theorem beginAt_eval (g : Term Γ BM) (u v : Term Γ .num) (z : Val n Γ) :
    (beginAt g u v).eval n z =
      (iter (stepValue (g.eval n z)) (initial n (u.eval n z) (v.eval n z)) n).2.2 := by
  simp only [beginAt, Term.eval, advance_eval, Term.ix, Term.up, empty]
  rfl

private theorem firstStart_eval (g : Term Γ BM) (z : Val n Γ) :
    (firstStart g).eval n z = startValue (g.eval n z) := by
  simp only [firstStart, Term.eval, Term.ix, Term.up, Term.at2]
  rfl

private theorem firstEnd_eval (g : Term Γ BM) (u : Term Γ .num) (z : Val n Γ) :
    (firstEnd g u).eval n z = endValue (g.eval n z) (u.eval n z) := by
  simp only [firstEnd, Term.eval, Term.ix, Term.up, Term.at2]
  rfl

private theorem find_value (g : Matrix n Bool) : find.eval n g = value g := by
  simp only [find, Term.eval, firstStart_eval, firstEnd_eval, beginAt_eval, empty]
  rfl

private def startingVertices {V : Type} [Fintype V] (G : V → V → Prop) [DecidableRel G] :
    Finset V := univ.filter fun u => ∃ v, G u v

private theorem start_value (g : Matrix n Bool) :
    startValue g = pick (startingVertices (rel g)) := by
  apply congrArg (pick (n := n))
  ext u
  simp [startingVertices, entry_fin, rel]

private theorem end_value (g : Matrix n Bool) (u : Fin n) :
    endValue g u.val = pick (univ.filter (rel g u)) := by
  apply congrArg (pick (n := n))
  ext v
  simp [entry_fin, rel]

private theorem iter_step (g : Matrix n Bool) (s : State n) (r : ℕ) :
    iter (stepValue g) s (r+1) = iter (stepValue g) (stepValue g 0 s) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iter, ih]
    rfl

private theorem finished (g : Matrix n Bool) (x : Fin n → ℕ) (A : Matrix n Bool) (r : ℕ) :
    iter (stepValue g) (0,x,A) r = (0,x,A) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iter, ih]; rfl


/-- Simulate one call of Greedy.grow per iteration, with all further
iterations idle after the closing edge or the two leaves are found. -/
private theorem grow_value (g : Matrix n Bool)
    (hs : ∀ u v, rel g u v → rel g v u) (r : ℕ)
    (m : ℕ) (x : ℕ → Fin n) (hx : Chain (rel g) m x) :
    (iter (stepValue g) (m,pack x,fun _ _ => false) r).2.2 =
      Greedy.grow (rel g) r m x := by
  induction r generalizing m x with
  | zero => rfl
  | succ r ih =>
    let y := Greedy.prepare (rel g) m x
    have hy : Chain (rel g) m y := Greedy.prepare_chain hs hx
    have hm := shorter hx
    have hp := hx.pos
    have hn : 1 < n := by omega
    let opts := Greedy.options (rel g) y
    have step : stepValue g 0 (m, pack x, fun _ _ => false) =
        extendValue m (pack y) (pick opts) := by
      simp only [stepValue, decide_eq_true_eq, show m ≠ 0 by omega, if_false,
        prepare_value g x hn hm, extra_value g _ hn]
      rfl
    rw [iter_step, step, Greedy.grow]
    by_cases h : opts.Nonempty
    · let u := opts.min' h
      rw [dif_pos h, pick_yes h]
      let seen := (range (m+1)).filter (fun j => y j = u)
      have hu := u.isLt
      by_cases hj : seen.Nonempty
      · let j := seen.min' hj
        have hmem : j ∈ range (m+1) := (mem_filter.mp (seen.min'_mem hj)).1
        have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hmem)
        have hjn : j < n := by omega
        have ext : extendValue m (pack y) u.val = (0,pack y,Greedy.arcs j y true) := by
          have jval : occurrenceValue m (pack y) u.val = j := by
            rw [occurrence_value y u hm, dif_pos hj]
          simp only [extendValue, jval, decide_eq_true_eq, if_pos hu, if_pos hjn, arcs_value y hjn]
        rw [dif_pos hj, ext, finished]
      · have hfresh : ∀ i, i ≤ m → y i ≠ u :=
          fun i hi e => hj ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), e⟩⟩
        have hadj : rel g (y 0) u := (mem_filter.mp (opts.min'_mem h)).2.1
        have ext : extendValue m (pack y) u.val =
            (m+1,pack (fun i => if i = 0 then u else y (i-1)),fun _ _ => false) := by
          have jval : occurrenceValue m (pack y) u.val = n := by
            rw [occurrence_value y u hm, dif_neg hj]
          simp only [extendValue, jval, decide_eq_true_eq,
            if_pos hu, lt_self_iff_false, if_false, inc_ok hm, prepend_value]
        rw [dif_neg hj, ext]
        exact ih _ _ (hy.prepend' (hs _ _ hadj) hfresh)
    · have ext : extendValue m (pack y) (pick opts) =
          (0,pack y,Greedy.arcs m y false) := by
        simp only [extendValue, pick_no h, decide_eq_true_eq, lt_self_iff_false,
          if_false, arcs_value y hm]
      rw [dif_neg h, ext, finished]


end Search

open Search

/-- Equality of every arc, including the selected orientation and tie breaking. -/
theorem find_eval {n : ℕ} (g : Matrix n Bool)
    (hi : ∀ u, ¬ rel g u u) (hs : ∀ u v, rel g u v → rel g v u) :
    find.eval n g = Budget.findPiece (rel g) := by
  let starts := startingVertices (rel g)
  rw [find_value, value, findPiece]
  by_cases h : starts.Nonempty
  · let u := starts.min' h
    let ends := univ.filter (rel g u)
    have he : ends.Nonempty := by
      have hm : u ∈ startingVertices (rel g) := starts.min'_mem h
      simp only [startingVertices, mem_filter, mem_univ, true_and] at hm
      obtain ⟨v,hv⟩ := hm
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    let v := ends.min' he
    have hu := u.isLt
    have hv := v.isLt
    have huv : rel g u v := (mem_filter.mp (ends.min'_mem he)).2
    have hne : u ≠ v := fun h => hi _ (h ▸ huv)
    have hx : Chain (rel g) 1 (fun i => if i = 0 then u else v) := by
      refine ⟨le_rfl, ?_, ?_⟩
      · intro i hi
        have h0 : i = 0 := by omega
        subst i
        exact huv
      · intro i j hi hj hij
        split_ifs at hij <;> omega
    have start : startValue g = u.val := (start_value g).trans (pick_yes h)
    have finish : endValue g u.val = v.val := (end_value g u).trans (pick_yes he)
    simp only [start, finish, decide_eq_true_eq, if_pos hu, if_pos hv, Fintype.card_fin, initial_eq]
    split
    · split
      · exact grow_value g hs n _ _ hx
      · next h0 => exact (h0 he).elim
    · next h0 => exact (h0 h).elim
  · have start : startValue g = n := (start_value g).trans (pick_no h)
    simp only [start, decide_eq_true_eq, lt_self_iff_false, if_false]
    split
    · next h0 => exact (h h0).elim
    · rfl

end NCG.Time
