import NCG.Time.Interface

/-!
# Computing the overlap and the two loads of a piece

All intersections are counted by loops over the vertices of the input
graph. In the private-target test the inner loop checks every possible
first neighbour. Reading the transposed piece reverses its orientation.
Both counts fit in the machine's numeric range, even without the
hypothesis that each orientation offers at most one neighbour.
-/

namespace NCG.Time

open Finset
open Deterministic

variable {Γ : Ty} {n : ℕ}

private theorem countBound (n : ℕ) : n ≤ cap n :=
  le_trans (show n ≤ n+3 by omega) <| le_trans
    (Nat.le_self_pow (by decide : 5 ≠ 0) (n+3)) (small_le_cap n)

private theorem rowBound (n : ℕ) : n*n ≤ cap n := by
  calc
    _ ≤ (n+3)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (n+3)^5 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := small_le_cap n

private def countWhere (p : Term (.prod Γ .num) .bit) : Term Γ .num :=
  .sum .v (.cond p (.num 1) (.num 0))

private theorem countWhere_eval (p : Term (.prod Γ .num) .bit) (x : Val n Γ)
    (s : Finset (Fin n)) (h : ∀ i : Fin n, p.eval n (x,i.val) = true ↔ i ∈ s) :
    (countWhere p).eval n x = s.card := by
  change clip n (∑ i : Fin n, if p.eval n (x,i.val) = true then (1:ℕ) else 0) = s.card
  simp only [h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    sum_const, smul_eq_mul, mul_one]
  exact clip_eq ((card_le_univ s).trans (by rw [Fintype.card_fin]; exact countBound n))

/-- The diagonal contributes zero, as required in the definition of μ. -/
private def overlapEntry (D : Term Γ NM) (L u z : Term Γ .num) : Term Γ .num :=
  .cond (.eq u z) (.num 0)
    (countWhere (.and (.lt (D.up.at2 u.up .ix) L.up) (.lt (D.up.at2 z.up .ix) L.up)))

private theorem overlapEntry_eval (D : Term Γ NM) (L u z : Term Γ .num) (x : Val n Γ)
    (g : Matrix n Bool) (d : ℕ) (i j : Fin n)
    (hd : D.eval n x = dist (rel g)) (hl : L.eval n x = d)
    (hu : u.eval n x = i.val) (hz : z.eval n x = j.val) :
    (overlapEntry D L u z).eval n x =
      if i = j then 0 else (univ.filter (fun x => dist (rel g) i x < d ∧ dist (rel g) j x < d)).card := by
  unfold overlapEntry
  simp only [Term.eval, hu, hz, decide_eq_true_eq, ← Fin.ext_iff]
  by_cases he : i = j
  · subst j
    simp
  · rw [if_neg he, if_neg he]
    apply countWhere_eval
    intro w
    simp [Term.at2, Term.up, Term.ix, Term.eval, hd, hl, hu, hz, Span.len]

/-- Scan both vertex coordinates for the largest intersection of distinct balls. -/
def overlapSize : Term (.prod NM .num) .num :=
  let D : Term (.prod NM .num) NM := .fst .arg
  let L : Term (.prod NM .num) .num := .snd .arg
  .max .v (.max .v (overlapEntry D.up.up L.up.up (.up .ix) .ix))

theorem overlapSize_eval (g : Matrix n Bool) (L : ℕ) (_hc : conn (rel g)) :
    overlapSize.eval n (dist (rel g),L) = Deterministic.maxOverlap (rel g) L := by
  rw [← computeOverlap_eq (rel g) (dist (rel g)) rfl L]
  let d := dist (rel g)
  let Γ₀ := Ty.prod NM .num
  let D : Term Γ₀ NM := .fst .arg
  let l : Term Γ₀ .num := .snd .arg
  let t : Term (.prod (.prod Γ₀ .num) .num) .num :=
    overlapEntry D.up.up l.up.up (.up .ix) .ix
  let a (p : Fin n × Fin n) :=
    if p.1 = p.2 then 0 else (univ.filter (fun x => d p.1 x < L ∧ d p.2 x < L)).card
  have ha (i j : Fin n) : t.eval n (((d,L),i.val),j.val) = a (i,j) :=
    overlapEntry_eval _ _ _ _ _ g L i j rfl rfl rfl rfl
  change (univ : Finset (Fin n)).sup (fun i =>
    (univ : Finset (Fin n)).sup fun j => t.eval n (((d,L),i.val),j.val)) = univ.sup a
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    exact (ha i j).trans_le (le_sup (f := a) (mem_univ (i,j)))
  · refine Finset.sup_le ?_
    rintro ⟨i,j⟩ _
    rw [← ha i j]
    exact (le_sup (f := fun z : Fin n => t.eval n (((d,L),i.val),z.val)) (mem_univ j)).trans
      (le_sup (f := fun u : Fin n =>
        (univ : Finset (Fin n)).sup fun z => t.eval n (((d,L),u.val),z.val)) (mem_univ i))


/-- For every possible first neighbour z, test the implication
G(u,z) ∧ D(z,x)<L → z=v. The quantified variable is the innermost index. -/
private def allFirst (G : Term Γ BM) (D : Term Γ NM) (L u v x : Term Γ .num) :
    Term Γ .bit :=
  .all .v (.cond (.and (G.up.at2 u.up .ix) (.lt (D.up.at2 .ix x.up) L.up))
    (.eq .ix v.up) (.bool true))

private theorem allFirst_eval (G : Term Γ BM) (D : Term Γ NM)
    (L u v x : Term Γ .num) (env : Val n Γ) (g : Matrix n Bool)
    (d : ℕ) (i j k : Fin n) (hg : G.eval n env = g) (hd : D.eval n env = dist (rel g))
    (hl : L.eval n env = d) (hu : u.eval n env = i.val)
    (hv : v.eval n env = j.val) (hx : x.eval n env = k.val) :
    (allFirst G D L u v x).eval n env = true ↔
      ∀ z, rel g i z → dist (rel g) z k < d → z = j := by
  rw [allFirst, Term.eval, decide_eq_true_eq]
  apply forall_congr'
  intro z
  simp [Term.at2, Term.up, Term.ix, Term.eval, hg, hd, hl, hu, hv, hx,
    Span.len, rel, Fin.ext_iff]
  cases g i z <;> simp [imp_iff_not_or]

private def countWeight (G : Term Γ BM) (D : Term Γ NM) (L u z v : Term Γ .num) :
    Term Γ .num :=
  countWhere (.and (.and (.eq (D.up.at2 u.up .ix) L.up)
    (allFirst G.up D.up L.up u.up v.up .ix)) (.lt (D.up.at2 z.up .ix) L.up))

private theorem countWeight_eval (G : Term Γ BM) (D : Term Γ NM)
    (L u z v : Term Γ .num) (env : Val n Γ) (g : Matrix n Bool)
    (d : ℕ) (c : Deterministic.Pair (rel g)) (j : Fin n)
    (hg : G.eval n env = g) (hd : D.eval n env = dist (rel g))
    (hl : L.eval n env = d) (hu : u.eval n env = c.val.1.val)
    (hz : z.eval n env = c.val.2.val) (hv : v.eval n env = j.val) :
    (countWeight G D L u z v).eval n env = weight (rel g) d c j := by
  apply countWhere_eval
  intro x
  have ha := allFirst_eval G.up D.up L.up u.up v.up (.ix) (env,x.val)
    g d c.val.1 j x hg hd hl hu hv rfl
  simp only [Term.eval, Bool.and_eq_true, ha]
  simp [Term.at2, Term.up, Term.ix, Term.eval, hd, hl, hu, hz, Span.len, priv, ball]

/-- Parameter b is a compile-time choice of direction. Both directions
are computed when evaluating the program loads. -/
private def readPiece (b : Bool) (a : Term Γ BM) (u v : Term Γ .num) : Term Γ .bit :=
  if b then a.at2 u v else a.at2 v u

private def sumRow (b : Bool) (G : Term Γ BM) (D : Term Γ NM) (L : Term Γ .num)
    (a : Term Γ BM) (u z : Term Γ .num) : Term Γ .num :=
  .sum .v (.cond (readPiece b a.up u.up .ix)
    (countWeight G.up D.up L.up u.up z.up .ix) (.num 0))

private theorem sumRow_eval (b : Bool) (G : Term Γ BM) (D : Term Γ NM) (L : Term Γ .num)
    (a : Term Γ BM) (u z : Term Γ .num) (env : Val n Γ) (g : Matrix n Bool)
    (d : ℕ) (c : Deterministic.Pair (rel g)) (s : Finset (Fin n)) (A : Matrix n Bool)
    (hg : G.eval n env = g) (hd : D.eval n env = dist (rel g))
    (hl : L.eval n env = d) (hu : u.eval n env = c.val.1.val)
    (hz : z.eval n env = c.val.2.val) (ha : a.eval n env = A)
    (hs : ∀ j, bitAt A c.val.1 j b = true ↔ j ∈ s) :
    (sumRow b G D L a u z).eval n env = ∑ j ∈ s, weight (rel g) d c j := by
  have read (j : Fin n) :
      (readPiece b a.up u.up .ix).eval n (env,j.val) = bitAt A c.val.1 j b := by
    cases b <;> simp [readPiece, bitAt, Term.at2, Term.up, Term.ix, Term.eval, ha, hu, Span.len]
  have hw (j : Fin n) :
      (countWeight G.up D.up L.up u.up z.up .ix).eval n (env,j.val) = weight (rel g) d c j :=
    countWeight_eval _ _ _ _ _ _ _ g d c j hg hd hl hu hz rfl
  have bound : (∑ j ∈ s, weight (rel g) d c j) ≤ cap n := by
    refine le_trans ?_ (rowBound n)
    calc
      _ ≤ ∑ _j ∈ s, n := Finset.sum_le_sum fun _ _ =>
        (card_le_univ _).trans (by rw [Fintype.card_fin])
      _ = s.card * n := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_univ _).trans (by rw [Fintype.card_fin]))
  rw [sumRow, Term.eval]
  simp only [Span.len, Term.eval, read, hw, hs, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.min_eq_left (show 0 ≤ 10 by decide)]
  exact clip_eq bound

private abbrev LoadInput := Ty.prod BM (.prod NM (.prod .num BM))

private def loadDirection (b : Bool) : Term LoadInput NM :=
  let G : Term LoadInput BM := .fst .arg
  let D : Term LoadInput NM := .fst (.snd .arg)
  let L : Term LoadInput .num := .fst (.snd (.snd .arg))
  let a : Term LoadInput BM := .snd (.snd (.snd .arg))
  .tab .v (.tab .v (sumRow b G.up.up D.up.up L.up.up a.up.up (.up .ix) .ix))

/-- The two matrices store the loads in both directions. Only entries
corresponding to ordered nonedges are used in the potential. -/
def loads : Term (.prod BM (.prod NM (.prod .num BM))) Load :=
  .pair (loadDirection true) (loadDirection false)

theorem loads_eval {m : ℕ} (g : Matrix n Bool) (L : ℕ) (_hc : conn (rel g))
    (E : Fin m → Fin n → Bool → Finset (Fin n)) (i : Fin m) (a : Matrix n Bool)
    (ha : ∀ (u v : Fin n) (b : Bool), bitAt a u v b = true ↔ v ∈ E i u b)
    (c : Deterministic.Pair (rel g)) (b : Bool) :
    loadAt (loads.eval n (g,dist (rel g),L,a)) c.val.1 c.val.2 b =
      Deterministic.table (rel g) L E i c b := by
  have row : (loadDirection b).eval n (g,dist (rel g),L,a) c.val.1 c.val.2 =
      Deterministic.table (rel g) L E i c b := by
    unfold loadDirection
    simp only [Term.eval]
    exact sumRow_eval _ _ _ _ _ _ _ _ g L c (E i c.val.1 b) a rfl rfl rfl rfl rfl rfl
      (fun j => ha _ j b)
  cases b <;> exact row

end NCG.Time
