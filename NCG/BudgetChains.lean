import NCG.BudgetDefs
import Mathlib.Data.Nat.Find

/-!
A finite simple graph with at least one edge contains a simple cycle or a simple
path whose endpoints both have degree one. For decomposition it suffices to
orient such a piece and record its local incidences. This replaces the extra
dummy vertex in the cycle proof.
-/

namespace NCG.Budget

open Finset
open scoped Classical

variable {V : Type} {G : V → V → Prop}

/-- An injectively indexed sequence of vertices with an edge between
consecutive terms. Only positions 0 through n are used. -/
structure Chain (G : V → V → Prop) (n : ℕ) (x : ℕ → V) : Prop where
  pos : 1 ≤ n
  adj : ∀ i, i < n → G (x i) (x (i+1))
  inj : ∀ i j, i ≤ n → j ≤ n → x i = x j → i = j

def Leaf (G : V → V → Prop) (u : V) : Prop := ∀ a b, G u a → G u b → a = b

variable {x : ℕ → V} {n : ℕ}

theorem Chain.reverse (hc : Chain G n x) (hs : ∀ u v, G u v → G v u) :
    Chain G n (fun i => x (n-i)) := by
  refine ⟨hc.pos, ?_, ?_⟩
  · intro i hi
    have := hs _ _ (hc.adj (n-(i+1)) (by omega))
    rwa [show n-(i+1)+1 = n-i by omega] at this
  · intro i j hi hj he
    have := hc.inj (n-i) (n-j) (by omega) (by omega) he
    omega

theorem Chain.bound [Fintype V] (hc : Chain G n x) : n ≤ Fintype.card V := by
  have h := Fintype.card_le_of_injective (fun i : Fin (n+1) => x i.val)
    (fun i j he => Fin.ext (hc.inj _ _ (by omega) (by omega) he))
  rw [Fintype.card_fin] at h
  omega

theorem Chain.prepend (hc : Chain G n x) {u : V} (hu : G u (x 0))
    (hfresh : ∀ i, i ≤ n → x i ≠ u) : ∃ y, Chain G (n+1) y := by
  let y : ℕ → V := fun i => if i = 0 then u else x (i-1)
  refine ⟨y, by omega, ?_, ?_⟩
  · rintro (_|i) hi
    · exact hu
    · simpa [y] using hc.adj i (by omega)
  · rintro (_|i) (_|j) hi hj he
    · rfl
    · exact (hfresh j (by omega) (by simpa [y] using he.symm)).elim
    · exact (hfresh i (by omega) (by simpa [y] using he)).elim
    · exact congrArg Nat.succ (hc.inj i j (by omega) (by omega) (by simpa [y] using he))

private theorem first_leaf_or_cycle (hi : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    (hc : Chain G n x) (hm : ¬∃ y, Chain G (n+1) y) :
    Leaf G (x 0) ∨ ∃ m y, Chain G m y ∧ 2 ≤ m ∧ G (y m) (y 0) := by
  by_cases h : ∀ u, G (x 0) u → u = x 1
  · exact Or.inl (fun a b ha hb => (h a ha).trans (h b hb).symm)
  push Not at h
  obtain ⟨u, hu, hne⟩ := h
  have old : ∃ j, j ≤ n ∧ x j = u := by
    by_contra! hnew
    exact hm (hc.prepend (hs _ _ hu) hnew)
  obtain ⟨j, hj, rfl⟩ := old
  have hj0 : j ≠ 0 := by intro hj0; subst j; exact hi _ hu
  have hj1 : j ≠ 1 := fun e => hne (congrArg x e)
  refine Or.inr ⟨j, x, ⟨by omega, ?_, ?_⟩, by omega, hs _ _ hu⟩
  · exact fun i hi' => hc.adj i (by omega)
  · exact fun i i' hi' hi'' => hc.inj i i' (by omega) (by omega)

/-- Start with a longest path. Any neighbour of an endpoint other than its
path neighbour closes a cycle. -/
theorem piece_exists [Fintype V] (hi : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    (ne : ∃ u v, G u v) :
    ∃ n x, Chain G n x ∧ ((2 ≤ n ∧ G (x n) (x 0)) ∨ (Leaf G (x 0) ∧ Leaf G (x n))) := by
  obtain ⟨u,v,h⟩ := ne
  have huv : u ≠ v := by rintro rfl; exact hi _ h
  let P (n : ℕ) := ∃ x, Chain G n x
  let y := fun i : ℕ => if i = 0 then u else v
  have hy : Chain G 1 y := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro i hi'
      have hi0 : i = 0 := by omega
      subst i
      exact h
    · intro i j hi' hj' he
      simp only [y] at he
      split_ifs at he <;> first | omega | exact (huv he).elim | exact (huv he.symm).elim
  let n := Nat.findGreatest P (Fintype.card V)
  have hn : P n := Nat.findGreatest_spec hy.bound (show P 1 from ⟨y, hy⟩)
  have hm : ¬∃ z, Chain G (n+1) z := by
    rintro ⟨z, hz⟩
    exact Nat.findGreatest_is_greatest (show n < n+1 by omega) hz.bound ⟨z,hz⟩
  obtain ⟨x, hx⟩ := hn
  rcases first_leaf_or_cycle hi hs hx hm with ha | ⟨j, z, hz, hj⟩
  · rcases first_leaf_or_cycle hi hs (hx.reverse hs) hm with hb | ⟨j, z, hz, hj⟩
    · exact ⟨n, x, hx, Or.inr ⟨ha, hb⟩⟩
    · exact ⟨j, z, hz, Or.inl hj⟩
  · exact ⟨j, z, hz, Or.inl hj⟩

/-- Optional closing edge from n back to 0. -/
private def arc (n : ℕ) (x : ℕ → V) (c : Prop) (u v : V) : Prop :=
  ∃ i j, i ≤ n ∧ j ≤ n ∧ x i = u ∧ x j = v ∧ (j = i+1 ∨ (c ∧ i = n ∧ j = 0))

/-- A directed piece of a simple graph. Any vertex on the piece that has
residual incident edges has one incoming and one outgoing edge on the piece. -/
structure Piece (G A : V → V → Prop) : Prop where
  edge : ∃ u v, A u v
  sub : ∀ u v, A u v → G u v
  anti : ∀ u v, A u v → ¬ A v u
  out : ∀ u v w, A u v → A u w → v = w
  incoming : ∀ u v w, A v u → A w u → v = w
  balance : ∀ u v, G u v → ¬ A u v → ¬ A v u → ((∃ w, A u w) ↔ ∃ w, A w u)

private theorem chain_piece (hs : ∀ u v, G u v → G v u) (hx : Chain G n x)
    (c : Prop) (hclose : c → 2 ≤ n ∧ G (x n) (x 0))
    (hopen : ¬ c → Leaf G (x 0) ∧ Leaf G (x n)) : Piece G (arc n x c) := by
  have hn := hx.pos
  have hforward (i) (hi : i < n) : arc n x c (x i) (x (i+1)) :=
    ⟨i, i+1, by omega, by omega, rfl, rfl, Or.inl rfl⟩
  have hwrap (hc : c) : arc n x c (x n) (x 0) :=
    ⟨n, 0, le_rfl, Nat.zero_le _, rfl, rfl, Or.inr ⟨hc, rfl, rfl⟩⟩
  refine ⟨⟨_, _, hforward 0 hn⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨i,j,hi,hj,rfl,rfl, rfl | ⟨hc,rfl,rfl⟩⟩
    · exact hx.adj i (by omega)
    · exact (hclose hc).2
  · rintro _ _ ⟨i,j,hi,hj,rfl,rfl,hij⟩ ⟨p,q,hp,hq,hpj,hqi,hpq⟩
    have := hx.inj _ _ hp hj hpj
    have := hx.inj _ _ hq hi hqi
    by_cases hc : c
    · have h2 := (hclose hc).1
      omega
    · simp [hc] at hij hpq
      omega
  · rintro _ _ _ ⟨i,j,hi,hj,rfl,rfl,hij⟩ ⟨p,q,hp,hq,hpi,rfl,hpq⟩
    have := hx.inj _ _ hp hi hpi
    exact congrArg x (show j = q by omega)
  · rintro _ _ _ ⟨i,j,hi,hj,rfl,rfl,hij⟩ ⟨p,q,hp,hq,rfl,hqj,hpq⟩
    have := hx.inj _ _ hq hj hqj
    exact congrArg x (show i = p by omega)
  · intro u v huv hu hv
    constructor
    · rintro ⟨_, i,j,hi,hj,rfl,rfl,hij⟩
      by_cases h : i = 0
      · subst i
        by_cases hc : c
        · exact ⟨_, hwrap hc⟩
        · have e := (hopen hc).1 _ _ huv (hx.adj 0 hn)
          exact (hu (e.symm ▸ hforward 0 hn)).elim
      · have h' := hforward (i-1) (by omega)
        rw [show i-1+1 = i by omega] at h'
        exact ⟨_, h'⟩
    · rintro ⟨_, i,j,hi,hj,rfl,rfl,hij⟩
      by_cases h : j = n
      · subst j
        by_cases hc : c
        · exact ⟨_, hwrap hc⟩
        · have h' := hforward (n-1) (by omega)
          have h'' := hx.adj (n-1) (by omega)
          rw [show n-1+1 = n by omega] at h' h''
          have e := (hopen hc).2 _ _ huv (hs _ _ h'')
          exact (hv (e.symm ▸ h')).elim
      · exact ⟨_, hforward j (by omega)⟩

theorem directed_piece [Fintype V] (hi : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    (ne : ∃ u v, G u v) : ∃ A, Piece G A := by
  obtain ⟨n,x,hx,h⟩ := piece_exists hi hs ne
  rcases h with hc|hl
  · exact ⟨_, chain_piece hs hx True (fun _ => hc) (fun h => (h trivial).elim)⟩
  · exact ⟨_, chain_piece hs hx False (fun h => h.elim) (fun _ => hl)⟩

end NCG.Budget
