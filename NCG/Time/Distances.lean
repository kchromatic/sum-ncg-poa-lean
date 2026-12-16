import NCG.Time.Language
import NCG.DistanceTable

/-!
# All-pairs distances in the bounded language

After i rounds the number in cell (x,y) is min(i, dist(x,y)). Thus the
current matrix already tells us which pairs have distance strictly below i.
We can use those entries to decide which cells need another increment. The
loop reads only the preceding matrix, so every update is synchronous.

The evaluation agrees with the executable distance table on any connected
directed graph, without requiring symmetry, looplessness or a diameter bound.
-/

namespace NCG.Time

private def distanceCell {Γ : Ty} (g : Term Γ BM) (prev : Term Γ NM)
    (i x y : Term Γ .num) : Term Γ .num :=
  let hit := Term.any .v
    (.and (g.up.at2 x.up .ix) (.lt (prev.up.at2 .ix y.up) i.up))
  let d := prev.at2 x y
  .cond (.or (.eq x y) hit) d (.add d (.num 1))

private def distanceStep : Term (.prod BM (.prod .num NM)) NM :=
  let g : Term (.prod BM (.prod .num NM)) BM := .fst .arg
  let i : Term (.prod BM (.prod .num NM)) .num := .fst (.snd .arg)
  let prev : Term (.prod BM (.prod .num NM)) NM := .snd (.snd .arg)
  .tab .v (.tab .v (distanceCell g.up.up prev.up.up i.up.up Term.ix.up .ix))

/-- The input is the Boolean adjacency matrix. The program performs n
rounds, beginning with an all-zero matrix. -/
def distance : Term BM NM :=
  .loop .v (.tab .v (.tab .v (.num 0))) distanceStep

variable {n : ℕ}

private theorem distanceStep_eval (g : Matrix n Bool) (i : ℕ) (p : Matrix n ℕ)
    (x y : Fin n) :
    distanceStep.eval n (g,i,p) x y =
      if x = y ∨ ∃ z, rel g x z ∧ p z y < i then p x y else clip n (p x y + 1) := by
  simp [distanceStep, distanceCell, Term.at2, Term.ix, Term.up, Term.eval, Span.len, rel, Fin.val_inj]

private theorem reached_iff (g : Matrix n Bool) (hc : conn (rel g)) (i : ℕ)
    (x y : Fin n) :
    (x = y ∨ ∃ z, rel g x z ∧ min i (dist (rel g) z y) < i) ↔
      dist (rel g) x y ≤ i := by
  constructor
  · rintro (rfl | ⟨z,hxz,hzy⟩)
    · simp
    · have h := dist_le (show steps (rel g) (dist (rel g) z y + 1) x y from
        ⟨z,hxz,dist_steps hc z y⟩)
      omega
  · intro h
    have hw := dist_steps hc x y
    cases he : dist (rel g) x y with
    | zero =>
      rw [he, steps] at hw
      exact Or.inl hw
    | succ m =>
      rw [he, steps] at hw
      obtain ⟨z, hxz, hzy⟩ := hw
      have := dist_le hzy
      exact Or.inr ⟨z, hxz, by omega⟩

private theorem cells_after (g : Matrix n Bool) (hc : conn (rel g)) (i : ℕ) (hi : i ≤ n)
    (x y : Fin n) :
    iter (A := Matrix n ℕ) (fun j p => distanceStep.eval n (g,j,p)) (fun _ _ => 0) i x y =
      min i (dist (rel g) x y) := by
  induction i generalizing x y with
  | zero => simp [iter]
  | succ i ih =>
    have step := ih (by omega)
    rw [iter, distanceStep_eval]
    simp only [step, reached_iff g hc]
    split
    · omega
    · have hcap : n ≤ cap n :=
        (show n ≤ n+3 by omega).trans
          ((le_self_pow₀ (by omega) (by decide : 5 ≠ 0)).trans (small_le_cap n))
      rw [clip_eq (by omega)]
      omega

/-- All entries are exact after n rounds, since finite distances on a
connected n-vertex graph are strictly smaller than n. -/
theorem distance_eval (g : Matrix n Bool) (hc : conn (rel g)) :
    distance.eval n g = dist (rel g) := by
  funext x y
  exact (cells_after g hc n le_rfl x y).trans
    (min_eq_right (by simpa using (Budget.dist_lt_card hc x y).le))

/-- Equivalence with the distance preprocessing used in assign. -/
theorem distance_eq_table (g : Matrix n Bool) (hc : conn (rel g)) :
    distance.eval n g = Deterministic.distanceTable (rel g) :=
  (distance_eval g hc).trans (Deterministic.distanceTable_eq (rel g) hc).symm

end NCG.Time
