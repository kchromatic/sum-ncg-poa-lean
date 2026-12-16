import NCG.Time.Decomp
import NCG.Time.Find
import NCG.Time.Distances
import NCG.Time.Weights
import NCG.Time.Orient

/-!
# A single program for all network sizes

The input is an adjacency matrix on Fin n. The output is a Boolean
purchase matrix. The program itself computes the diameter. Intermediate
results shared by different stages are passed by composition.
-/

namespace NCG.Time
open Finset Budget Deterministic

variable {n : ℕ}

abbrev Data := Ty.prod BM (.prod NM (.prod .num Pieces))

/-- The maximum of the computed distances, including the diagonal. -/
def longest : Term NM .num :=
  let D : Term NM NM := .arg
  .max .v (.max .v (D.up.up.at2 (.up .ix) .ix))

theorem longest_eval (D : Matrix n ℕ) {L : ℕ}
    (upper : ∀ u v, D u v ≤ L) (attained : ∃ u v, D u v = L) :
    longest.eval n D = L := by
  have eq : longest.eval n D = univ.sup (fun u => univ.sup (D u)) := by
    simp [longest, Term.eval, Term.at2, Term.up, Term.ix, Span.len]
  rw [eq]
  refine le_antisymm (Finset.sup_le fun u _ => Finset.sup_le fun v _ => upper u v) ?_
  obtain ⟨u,v,h⟩ := attained
  rw [← h]
  exact (Finset.le_sup (s := univ) (f := D u) (mem_univ v)).trans
    (Finset.le_sup (f := fun w => univ.sup (D w)) (mem_univ u))

/-- Produce one load pair per potential, for all n² slots. -/
def allLoads : Term Data Loads :=
  let g : Term Data BM := .fst .arg
  let D : Term Data NM := .fst (.snd .arg)
  let L : Term Data .num := .fst (.snd (.snd .arg))
  let a : Term Data Pieces := .snd (.snd (.snd .arg))
  .tab .e (loads.comp (.pair g.up (.pair D.up (.pair L.up (a.up.get .ix)))))

theorem allLoads_eval (g : Matrix n Bool) (D : Matrix n ℕ) (L : ℕ)
    (a : Fin (n*n) → Matrix n Bool) (i : Fin (n*n)) :
    allLoads.eval n (g,D,L,a) i = loads.eval n (g,D,L,a i) := by
  simp [allLoads, Term.eval, Term.ix, Term.up, Span.len]

/-- Orient the pieces, retaining both the decomposition and the decisions. -/
def choose : Term Data (.prod Pieces Bits) :=
  let g : Term Data BM := .fst .arg
  let D : Term Data NM := .fst (.snd .arg)
  let L : Term Data .num := .fst (.snd (.snd .arg))
  let a : Term Data Pieces := .snd (.snd (.snd .arg))
  .pair a (orientBits.comp (.pair g (.pair (overlapSize.comp (.pair D L)) allLoads)))

/-- Test the selected direction in every slot. The resulting table is
the full n-by-n output, including false entries for non-purchases. -/
def collect : Term (.prod Pieces Bits) BM :=
  let a : Term (.prod Pieces Bits) Pieces := .fst .arg
  let f : Term (.prod Pieces Bits) Bits := .snd .arg
  .tab .v (.tab .v (.any .e
    (.cond (f.up.up.up.get .ix)
      ((a.up.up.up.get .ix).at2 (.up (.up .ix)) (.up .ix))
      ((a.up.up.up.get .ix).at2 (.up .ix) (.up (.up .ix))))))

theorem collect_eval (a : Fin (n*n) → Matrix n Bool) (f : Fin (n*n) → Bool)
    (u v : Fin n) :
    collect.eval n (a,f) u v = true ↔ ∃ i, bitAt (a i) u v (f i) = true := by
  simp [collect, Term.at2, Term.ix, Term.up, Term.eval, Span.len, bitAt]

/-- The input includes L for the comparison with the earlier executable. -/
def withLength : Term (.prod BM .num) BM :=
  let g : Term (.prod BM .num) BM := .fst .arg
  collect.comp (choose.comp (.pair g (.pair (distance.comp g)
    (.pair (.snd .arg) ((pieces find).comp g)))))

/-- Given just the graph, compute the adjacency of purchases. In this
version we compute the distance matrix once and reuse it for L and the
weights. In particular there is no preprocessing oracle. -/
def buyer : Term BM BM :=
  let input : Term BM (.prod BM NM) := .pair .arg distance
  let g : Term (.prod BM NM) BM := .fst .arg
  let D : Term (.prod BM NM) NM := .snd .arg
  let data : Term (.prod BM NM) Data :=
    .pair g (.pair D (.pair (longest.comp D) ((pieces find).comp g)))
  collect.comp (choose.comp (data.comp input))

/-- Reading a Boolean row as the corresponding purchase set uses only
the output bits. The program already produced those bits eagerly. -/
def decode (s : Matrix n Bool) (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => s u v = true)

theorem decode_collect {m : ℕ} (a : Fin (n*n) → Matrix n Bool) (f : Fin (n*n) → Bool)
    (E : Fin m → Fin n → Bool → Finset (Fin n))
    (h : Represents a E) (b : Fin m → Bool) (hb : ∀ i, f (Fin.castLE h.bound i) = b i) :
    decode (collect.eval n (a,f)) = fun u => univ.biUnion (fun i => E i u (b i)) := by
  funext u
  ext v
  simp only [decode, mem_filter, mem_univ, true_and, mem_biUnion]
  rw [collect_eval a f u v]
  constructor
  · rintro ⟨i,hi⟩
    by_cases hlt : i.val < m
    · let j : Fin m := ⟨i.val,hlt⟩
      have eq : i = Fin.castLE h.bound j := rfl
      rw [eq, hb] at hi
      exact ⟨j,(h.live j u v (b j)).mp hi⟩
    · have hp := h.pad i (by omega)
      simp [bitAt, hp] at hi
  · rintro ⟨i,hi⟩
    refine ⟨Fin.castLE h.bound i,?_⟩
    rw [hb]
    exact (h.live i u v (b i)).mpr hi

end NCG.Time
