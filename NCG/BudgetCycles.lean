import NCG.BudgetChains
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Choose independently one of the two orientations of each edge-disjoint
simple cycle or leaf-to-leaf path. The endpoint of a path is isolated in
the residual graph. This gives balanced degree at every vertex regardless
of the choices made.
-/

open Finset
open scoped Classical
noncomputable section

namespace NCG
namespace Budget

variable {V : Type} [Fintype V] {G A : V → V → Prop}

def rest (G A : V → V → Prop) (u v : V) : Prop := G u v ∧ ¬ A u v ∧ ¬ A v u

def side (A : V → V → Prop) (u : V) (b : Bool) : Finset V :=
  univ.filter (fun v => if b then A u v else A v u)

@[simp] theorem mem_side {u v : V} {b : Bool} :
    v ∈ side A u b ↔ (if b then A u v else A v u) := by simp [side]

@[simp] theorem mem_nbr {u v : V} :
    v ∈ nbr G u ↔ G u v := by simp [nbr]

theorem Piece.small (ha : Piece G A) (u : V) (b : Bool) : (side A u b).card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  cases b
  · exact ha.incoming u v w (mem_side.mp hv) (mem_side.mp hw)
  · exact ha.out u v w (mem_side.mp hv) (mem_side.mp hw)

theorem Piece.split_nbr (ha : Piece G A) (hs : ∀ u v, G u v → G v u) (u : V) :
    nbr G u = (side A u true ∪ side A u false) ∪ nbr (rest G A) u := by
  ext v
  simp only [mem_nbr, mem_union, mem_side, if_true, Bool.false_eq_true, if_false, rest]
  constructor
  · intro h
    by_cases h1 : A u v
    · exact Or.inl (Or.inl h1)
    by_cases h2 : A v u
    · exact Or.inl (Or.inr h2)
    exact Or.inr ⟨h,h1,h2⟩
  · rintro ((h|h)|h)
    · exact ha.sub _ _ h
    · exact hs _ _ (ha.sub _ _ h)
    · exact h.1

theorem Piece.disj (ha : Piece G A) (u : V) : Disjoint (side A u true) (side A u false) :=
  disjoint_left.mpr fun _ h1 h2 => ha.anti _ _ (mem_side.mp h1) (mem_side.mp h2)

theorem disj_rest (G A : V → V → Prop) (u : V) :
    Disjoint (side A u true ∪ side A u false) (nbr (rest G A) u) := by
  apply disjoint_left.mpr
  intro v hv hr
  rcases mem_union.mp hv with h|h
  · exact (mem_nbr.mp hr).2.1 (mem_side.mp h)
  · exact (mem_nbr.mp hr).2.2 (mem_side.mp h)

theorem Piece.less (ha : Piece G A) (hs : ∀ u v, G u v → G v u) :
    ∑ u, (nbr (rest G A) u).card < ∑ u, (nbr G u).card := by
  obtain ⟨u,v,huv⟩ := ha.edge
  have split (a) : (nbr G a).card =
      (side A a true ∪ side A a false).card + (nbr (rest G A) a).card := by
    rw [ha.split_nbr hs, card_union_of_disjoint (disj_rest G A a)]
  refine sum_lt_sum (fun a _ => by rw [split]; omega) ⟨u,mem_univ _,?_⟩
  have hv : v ∈ side A u true ∪ side A u false := mem_union_left _ (mem_side.mpr huv)
  have := one_le_card.mpr (show (side A u true ∪ side A u false).Nonempty from ⟨v,hv⟩)
  rw [split]
  omega

theorem Piece.eq_card (ha : Piece G A) {u : V} (hn : (nbr (rest G A) u).Nonempty) :
    (side A u true).card = (side A u false).card := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨h1,h2,h3⟩ := mem_nbr.mp hv
  have h4 : 1 ≤ (side A u true).card ↔ 1 ≤ (side A u false).card := by
    simpa [one_le_card, Finset.Nonempty] using ha.balance u v h1 h2 h3
  have := ha.small u true
  have := ha.small u false
  omega

theorem Piece.join (ha : Piece G A) (hi : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    {S : V → Finset V} (hS : graph S = rest G A)
    (hd : ∀ u v, v ∈ S u → u ∉ S v)
    (hb : ∀ u, (nbr (rest G A) u).card ≤ 2*(S u).card+1 ∧
      2*(S u).card ≤ (nbr (rest G A) u).card+1)
    (b : Bool) :
    let T := fun u => side A u b ∪ S u
    graph T = G ∧ valid T ∧ (∀ u v, v ∈ T u → u ∉ T v) ∧
    (∀ u, (nbr G u).card ≤ 2*(T u).card+1 ∧ 2*(T u).card ≤ (nbr G u).card+1) ∧
    (∀ u, Disjoint (side A u b) (S u)) := by
  let T := fun u => side A u b ∪ S u
  have iffS (u v) : v ∈ S u ∨ u ∈ S v ↔ rest G A u v := by
    change graph S u v ↔ _
    rw [hS]
  have sub (u) : S u ⊆ nbr (rest G A) u := fun v h => mem_nbr.mpr ((iffS u v).mp (.inl h))
  have dis (u) : Disjoint (side A u b) (S u) := by
    apply (disj_rest G A u).mono _ (sub u)
    cases b
    · exact subset_union_right
    · exact subset_union_left
  have hT : graph T = G := by
    funext u v
    apply propext
    have := (mem_nbr (G := G) (u := u) (v := v)).symm
    rw [ha.split_nbr hs, mem_union, mem_union, mem_nbr, ← iffS] at this
    rw [this]
    cases b <;> simp only [T, graph, mem_union, mem_side, Bool.false_eq_true, if_true, if_false]
      <;> tauto
  refine ⟨hT, ?_, ?_, ?_, dis⟩
  · intro u hu
    exact hi u (by rw [← hT]; exact Or.inl hu)
  · intro u v huv hvu
    rcases mem_union.mp huv with huv|huv <;> rcases mem_union.mp hvu with hvu|hvu
    · cases b
      · exact ha.anti _ _ (mem_side.mp hvu) (mem_side.mp huv)
      · exact ha.anti _ _ (mem_side.mp huv) (mem_side.mp hvu)
    · have h := (iffS u v).mp (.inr hvu)
      cases b
      · exact h.2.2 (mem_side.mp huv)
      · exact h.2.1 (mem_side.mp huv)
    · have h := (iffS u v).mp (.inl huv)
      cases b
      · exact h.2.1 (mem_side.mp hvu)
      · exact h.2.2 (mem_side.mp hvu)
    · exact hd u v huv hvu
  · intro u
    dsimp only
    rw [ha.split_nbr hs, card_union_of_disjoint (disj_rest G A u),
      card_union_of_disjoint (ha.disj u), card_union_of_disjoint (dis u)]
    have hb' := hb u
    rcases eq_empty_or_nonempty (nbr (rest G A) u) with h0|hne
    · have h1 := ha.small u true
      have h2 := ha.small u false
      rw [h0, card_empty] at hb' ⊢
      cases b <;> omega
    · have h1 := ha.eq_card hne
      cases b <;> omega

theorem Piece.cons_spec (ha : Piece G A) (hi : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    {n : ℕ} {E : Fin n → V → Bool → Finset V}
    (h : Decomposes (rest G A) E) : Decomposes G (Fin.cons (side A) E) := by
  obtain ⟨he,ht,hb⟩ := h
  let F : Fin (n+1) → V → Bool → Finset V := Fin.cons (side A) E
  have fz : F 0 = side A := rfl
  have fs (i : Fin n) : F i.succ = E i := rfl
  change Decomposes G F
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.cases (ha.small) (fun j => he j) i
  · intro u w
    rw [Fin.sum_univ_succ, ha.split_nbr hs u, sum_union (disj_rest G A u),
      sum_union (ha.disj u)]
    simp only [fz, fs, ht]
  · intro f
    let S := fun u => univ.biUnion (fun i => E i u (f i.succ))
    obtain ⟨hS, _, hd, hbal, hsum⟩ := hb (fun i => f i.succ)
    obtain ⟨h1, h2, h3, h4, h5⟩ := ha.join hi hs hS hd hbal (f 0)
    have hsplit (u) : univ.biUnion (fun i => F i u (f i)) = side A u (f 0) ∪ S u := by
      ext v
      simp only [S, mem_biUnion, mem_univ, true_and, mem_union]
      rw [Fin.exists_fin_succ]
      simp only [fz, fs]
    simp only [hsplit]
    refine ⟨h1,h2,h3,h4,?_⟩
    intro u w
    rw [sum_union (h5 u), Fin.sum_univ_succ, hsum u w]
    simp only [fz, fs]

theorem Piece.cons (ha : Piece G A) (hi : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    (h : Decomposition (rest G A)) : Decomposition G := by
  obtain ⟨n,E,hE⟩ := h
  exact ⟨n+1, _, ha.cons_spec hi hs hE⟩

theorem empty_decomp_spec (he : ¬∃ u v, G u v) :
    Decomposes G (n := 0) Fin.elim0 := by
  have no (u v) : ¬G u v := fun h => he ⟨u,v,h⟩
  refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
  · intro u w
    simp [nbr, no]
  · intro f
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext u v
      simp [graph, no]
    · simp [valid]
    · simp
    · simp [nbr, no]
    · simp

theorem empty_decomp (he : ¬∃ u v, G u v) : Decomposition G :=
  ⟨0, Fin.elim0, empty_decomp_spec he⟩

end Budget

/-- Each iteration removes at least one incidence. The number of rows
is therefore bounded by the initial sum of degrees. -/
theorem decompose_bounded {V : Type} [Fintype V] (G : V → V → Prop)
    (hirr : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u) :
    ∃ m : ℕ, ∃ E : Fin m → V → Bool → Finset V,
      m ≤ ∑ u, (nbr G u).card ∧ Decomposes G E := by
  induction n : (∑ u, (nbr G u).card) using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases h : ∃ u v, G u v
    · obtain ⟨A, ha⟩ := Budget.directed_piece hirr hs h
      have less := ha.less hs
      rw [n] at less
      obtain ⟨m, E, hm, hE⟩ := ih _ less _ (fun u h => hirr u h.1)
        (fun u v h => ⟨hs u v h.1, h.2.2, h.2.1⟩) rfl
      exact ⟨m+1, _, Nat.succ_le_of_lt (lt_of_le_of_lt hm less), ha.cons_spec hirr hs hE⟩
    · exact ⟨0, Fin.elim0, Nat.zero_le _, Budget.empty_decomp_spec h⟩

/-- Decompose every finite simple graph into independently flippable pieces.
For any orientations of the pieces, each vertex buys half its incident
edges, rounded up or down. -/
theorem decompose {V : Type} [Fintype V] (G : V → V → Prop)
    (hirr : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u) :
    Decomposition G := by
  obtain ⟨m, E, _, hE⟩ := decompose_bounded G hirr hs
  exact ⟨m, E, hE⟩

end NCG
