import NCG.PoA

/-!
The supremum over finite player sets is attained on the canonical vertex set
`Fin n` whenever an equilibrium exists. This also justifies the use of
extended nonnegative real suprema in the literal price-of-anarchy theorem.
-/

open Filter Finset
open scoped ENNReal Classical
noncomputable section

namespace NCG
variable {V W : Type}

def relabel (e : V ≃ W) (S : V → Finset V) (w : W) : Finset W :=
  (S (e.symm w)).map e.toEmbedding

theorem relabel_inv (e : V ≃ W) (S : W → Finset W) :
    relabel e (relabel e.symm S) = S := by
  ext w x
  simp only [relabel, mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem relabel_valid (e : V ≃ W) {S : V → Finset V} (h : valid S) :
    valid (relabel e S) := by
  intro w
  rw [relabel, mem_map_equiv]
  exact h _

theorem relabel_graph (e : V ≃ W) (S : V → Finset V) (x y : V) :
    graph (relabel e S) (e x) (e y) ↔ graph S x y := by
  simp only [graph, relabel, mem_map_equiv, Equiv.symm_apply_apply]

theorem relabel_steps (e : V ≃ W) (S : V → Finset V) (l : ℕ) (x y : V) :
    steps (graph (relabel e S)) l (e x) (e y) ↔ steps (graph S) l x y := by
  induction l generalizing x with
  | zero => simp [steps]
  | succ l ih =>
    rw [steps, steps]
    constructor
    · rintro ⟨z, h, h'⟩
      obtain ⟨w, rfl⟩ := e.surjective z
      exact ⟨w, (relabel_graph e S x w).mp h, (ih w).mp h'⟩
    · rintro ⟨w, h, h'⟩
      exact ⟨e w, (relabel_graph e S x w).mpr h, (ih w).mpr h'⟩

theorem relabel_conn (e : V ≃ W) {S : V → Finset V} :
    conn (graph (relabel e S)) ↔ conn (graph S) := by
  constructor
  · intro h x y
    obtain ⟨l, hl⟩ := h (e x) (e y)
    exact ⟨l, (relabel_steps e S l x y).mp hl⟩
  · intro h w z
    obtain ⟨x, rfl⟩ := e.surjective w
    obtain ⟨y, rfl⟩ := e.surjective z
    obtain ⟨l, hl⟩ := h x y
    exact ⟨l, (relabel_steps e S l x y).mpr hl⟩

theorem relabel_dist (e : V ≃ W) {S : V → Finset V} (hc : conn (graph S)) (x y : V) :
    dist (graph (relabel e S)) (e x) (e y) = dist (graph S) x y := by
  exact le_antisymm (dist_le ((relabel_steps e S _ x y).mpr (dist_steps hc x y)))
    (dist_le ((relabel_steps e S _ x y).mp (dist_steps ((relabel_conn e).mpr hc) _ _)))

private theorem relabel_update (e : V ≃ W) (S : V → Finset V) (u : V) (T : Finset W) :
    relabel e (Function.update S u (T.map e.symm.toEmbedding)) =
      Function.update (relabel e S) (e u) T := by
  funext w
  obtain ⟨x, rfl⟩ := e.surjective w
  by_cases hx : x = u
  · subst x
    ext z
    simp only [relabel, Equiv.symm_apply_apply, Function.update_self,
      mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  · rw [Function.update_of_ne (e.injective.ne hx)]
    simp only [relabel, Equiv.symm_apply_apply, Function.update_of_ne hx]

variable [Fintype V] [Fintype W]

theorem relabel_cost (e : V ≃ W) {S : V → Finset V} (hc : conn (graph S)) (α : ℝ) (u : V) :
    cost (relabel e S) α (e u) = cost S α u := by
  have hc' : (relabel e S (e u)).card = (S u).card := by simp [relabel]
  unfold cost sigma
  rw [hc', ← Equiv.sum_comp e (fun x => (dist (graph (relabel e S)) (e u) x : ℝ))]
  simp only [relabel_dist e hc]

theorem relabel_social (e : V ≃ W) {S : V → Finset V} (hc : conn (graph S)) (α : ℝ) :
    social (relabel e S) α = social S α := by
  unfold social
  rw [← Equiv.sum_comp e (cost (relabel e S) α)]
  simp only [relabel_cost e hc]

theorem relabel_nash (e : V ≃ W) {S : V → Finset V} {α : ℝ} (h : nash S α) :
    nash (relabel e S) α := by
  refine ⟨relabel_valid e h.1, (relabel_conn e).mpr h.2.1, ?_⟩
  intro w T hw hc
  obtain ⟨u, rfl⟩ := e.surjective w
  rw [← relabel_update, relabel_conn] at hc
  rw [← relabel_update, relabel_cost e h.2.1, relabel_cost e hc]
  apply h.2.2 _ _ _ hc
  simpa only [mem_map_equiv, Equiv.symm_symm] using hw

theorem relabel_optimal (e : V ≃ W) {T : V → Finset V} {α : ℝ} (h : optimal T α) :
    optimal (relabel e T) α := by
  refine ⟨relabel_valid e h.1, (relabel_conn e).mpr h.2.1, ?_⟩
  intro U hv hc
  rw [relabel_social e h.2.1, ← relabel_social e.symm hc]
  exact h.2.2 _ (relabel_valid e.symm hv) ((relabel_conn e.symm).mpr hc)

theorem PoA_canonical (n : ℕ) (α : ℝ) :
    PoA n α =
      sSup {x | ∃ S T : Fin n → Finset (Fin n),
        nash S α ∧ optimal T α ∧ x = ENNReal.ofReal (social S α / social T α)} := by
  unfold PoA
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨W, iW, S, T, hW, hS, hT, rfl⟩
    let e := Fintype.equivFinOfCardEq hW
    refine le_sSup ⟨relabel e S, relabel e T, relabel_nash e hS, relabel_optimal e hT, ?_⟩
    rw [relabel_social e hS.2.1, relabel_social e hT.2.1]
  · apply sSup_le
    rintro x ⟨S, T, hS, hT, rfl⟩
    exact le_sSup ⟨Fin n, inferInstance, S, T, Fintype.card_fin _, hS, hT, rfl⟩

/-- On every instance with an equilibrium, PoA is the actual ratio of a
worst equilibrium to a social optimum on the ordinary labels 0,...,n-1. -/
theorem PoA_attained {n : ℕ} {S : V → Finset V} {α : ℝ}
    (hn : Fintype.card V = n) (hS : nash S α) :
    ∃ U T : Fin n → Finset (Fin n), nash U α ∧ optimal T α ∧
       PoA n α = ENNReal.ofReal (social U α / social T α) := by
  let e := Fintype.equivFinOfCardEq hn
  let P := Fin n → Finset (Fin n)
  let A := univ.filter (fun p : P × P => nash p.1 α ∧ optimal p.2 α)
  let f := fun p : P × P => ENNReal.ofReal (social p.1 α / social p.2 α)
  have mem : ∀ p : P × P, p ∈ A ↔ nash p.1 α ∧ optimal p.2 α := fun p => by simp [A]
  obtain ⟨T, hT⟩ := optimum_exists_of_connected hS.1 hS.2.1 α
  have hex : A.Nonempty :=
    ⟨(relabel e S, relabel e T), (mem _).2 ⟨relabel_nash e hS, relabel_optimal e hT⟩⟩
  obtain ⟨p, hp, hmax⟩ := A.exists_max_image f hex
  obtain ⟨hu, ht⟩ := (mem p).1 hp
  refine ⟨p.1, p.2, hu, ht, ?_⟩
  rw [PoA_canonical]
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨U, T', hu', ht', rfl⟩
    exact hmax (U,T') ((mem _).2 ⟨hu', ht'⟩)
  · exact le_sSup ⟨p.1, p.2, hu, ht, rfl⟩

theorem PoA_ne_top (n : ℕ) (α : ℝ) : PoA n α ≠ ⊤ := by
  by_cases h : ∃ S : Fin n → Finset (Fin n), nash S α
  · obtain ⟨S, hS⟩ := h
    obtain ⟨_, _, _, _, he⟩ := PoA_attained (Fintype.card_fin n) hS
    rw [he]
    exact ENNReal.ofReal_ne_top
  · rw [PoA_canonical]
    have hn : ∀ S : Fin n → Finset (Fin n), ¬nash S α := not_exists.mp h
    simp [hn]

end NCG
