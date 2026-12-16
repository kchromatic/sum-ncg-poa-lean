import NCG.Geometry
import NCG.Counts
import NCG.PoA

/-!
# An assignment of buyers that fails at every price

We find an equal-degree diametral pair in each folded network. The endpoint
with the larger distance sum can profitably copy the other's neighbourhood
when it buys all its original incident edges. No change of price affects
the comparison, because the number of bought links stays fixed.
-/

namespace NCG
open Finset
open scoped Classical
noncomputable section

namespace Copy

variable {V : Type} {G H : V → V → Prop} {u w x : V} {n m : ℕ}

private theorem concat {a b c : V} (h : steps G n a b) (p : steps G m b c) :
    steps G (n+m) a c := by
  induction n generalizing a with
  | zero =>
    rw [steps] at h
    rwa [h, zero_add]
  | succ n ih =>
    rw [steps] at h
    obtain ⟨z, hz, hz'⟩ := h
    rw [Nat.succ_add, steps]
    exact ⟨z, hz, ih hz'⟩

private theorem reverse (hs : ∀ a b, G a b → G b a) (h : steps G n u x) :
    steps G n x u := by
  induction n generalizing u with
  | zero => rw [steps] at *; exact h.symm
  | succ n ih =>
    rw [steps] at h
    obtain ⟨z, hz, hz'⟩ := h
    exact concat (ih hz') (m := 1) (by rw [steps]; exact ⟨u, hs _ _ hz, by rw [steps]⟩)

private theorem dist_sym (hc : conn G) (hs : ∀ a b, G a b → G b a) (a b : V) :
    dist G a b = dist G b a :=
  le_antisymm (dist_le (reverse hs (dist_steps hc b a)))
    (dist_le (reverse hs (dist_steps hc a b)))

private theorem tail_far {a b : V} (hc : conn G) (h : G a b) (hf : n+1 ≤ dist G a u) :
    n ≤ dist G b u := by
  have hp : steps G (dist G b u+1) a u := by
    rw [steps]
    exact ⟨b,h,dist_steps hc b u⟩
  exact Nat.le_of_succ_le_succ (hf.trans (dist_le hp))

/-- The suffix after copying uses no changed edges. We can transfer any
walk no longer than the distance to u if its endpoint is different from u. -/
private theorem avoid (hc : conn G) (hoff : ∀ a b, a ≠ u → b ≠ u → G a b → H a b)
    (hx : x ≠ u) (hf : n ≤ dist G w u) (p : steps G n w x) :
    steps H n w x := by
  induction n generalizing w with
  | zero => rwa [steps] at p ⊢
  | succ n ih =>
    rw [steps] at p ⊢
    obtain ⟨z, hz, hz'⟩ := p
    have hwu : w ≠ u := by rintro rfl; simp at hf
    have hf' := tail_far hc hz hf
    have hzu : z ≠ u := by
      intro he
      rw [he, dist_self] at hf'
      have hn : n = 0 := by omega
      rw [hn, steps] at hz'
      exact hx (hz'.symm.trans he)
    exact ⟨z, hoff w z hwu hzu hz, ih hf' hz'⟩

private theorem compare (hc : conn G)
    (hfar : ∀ y, dist G w y ≤ dist G w u)
    (hoff : ∀ a b, a ≠ u → b ≠ u → G a b → H a b)
    (hon : ∀ z, G w z → H u z)
    (hx : x ≠ u) (hxw : x ≠ w) : steps H (dist G w x) u x := by
  have hp := dist_steps hc w x
  have hfx := hfar x
  cases hd : dist G w x with
  | zero =>
    rw [hd, steps] at hp
    exact (hxw hp.symm).elim
  | succ n =>
    rw [hd, steps] at hp
    rw [hd] at hfx
    obtain ⟨z, hz, hz'⟩ := hp
    rw [steps]
    exact ⟨z, hon z hz, avoid hc hoff hx (tail_far hc hz hfx) hz'⟩

private theorem pair (hc : conn G) (hs : ∀ a b, G a b → G b a)
    (hL : 2 < dist G w u)
    (hoff : ∀ a b, a ≠ u → b ≠ u → G a b → H a b)
    (hon : ∀ z, G w z → H u z) : steps H 2 u w := by
  have hw : w ≠ u := by rintro rfl; simp at hL
  have hp := dist_steps hc w u
  cases hd : dist G w u with
  | zero => omega
  | succ n =>
    rw [hd, steps] at hp
    obtain ⟨z, hz, _⟩ := hp
    have hz' : z ≠ u := by
      intro he
      subst z
      have hh := tail_far (n := n) hc hz hd.ge
      rw [dist_self] at hh
      omega
    rw [steps]
    refine ⟨z, hon z hz, ?_⟩
    rw [steps]
    exact ⟨w, hoff z w hz' hw (hs _ _ hz), by rw [steps]⟩

variable [Fintype V]

private theorem shorter (hc : conn G) (hs : ∀ a b, G a b → G b a)
    (hs' : ∀ a b, H a b → H b a)
    (hL : 2 < dist G w u) (hfar : ∀ y, dist G w y ≤ dist G w u)
    (hoff : ∀ a b, a ≠ u → b ≠ u → G a b → H a b)
    (hon : ∀ z, G w z → H u z) :
    conn H ∧ sigma H u + dist G w u ≤ sigma G w + 2 := by
  have hp := pair hc hs hL hoff hon
  have hpx : ∀ x, ∃ n, steps H n u x := by
    intro x
    by_cases h : x = u
    · exact ⟨0, by rw [steps,h]⟩
    by_cases hw : x = w
    · exact ⟨2, hw ▸ hp⟩
    exact ⟨_, compare hc hfar hoff hon h hw⟩
  constructor
  · intro a b
    obtain ⟨_, ha⟩ := hpx a
    obtain ⟨_, hb⟩ := hpx b
    exact ⟨_, concat (reverse hs' ha) hb⟩
  · have h : ∀ x,
        (dist H u x : ℝ) + (if x = u then (dist G w u : ℝ) else 0) ≤
          (dist G w x : ℝ) + (if x = w then (2:ℝ) else 0) := by
      intro x
      by_cases h : x = u
      · subst x
        simp
        split <;> norm_num
      by_cases hw : x = w
      · subst x
        simp only [h, if_false, dist_self, Nat.cast_zero, add_zero, if_true, zero_add]
        exact_mod_cast dist_le hp
      simp only [h, hw, if_false, add_zero]
      exact_mod_cast dist_le (compare hc hfar hoff hon h hw)
    have hh := sum_le_sum (s := univ) (fun x _ ↦ h x)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hh
    exact hh

/-- Make u the buyer of all incident edges. Use an arbitrary total order
to choose the buyers of the remaining edges. -/
private theorem assign (hc : conn G) (hs : ∀ a b, G a b → G b a) (hir : ∀ a, ¬G a a)
    (hL : 2 < dist G w u) (hfar : ∀ y, dist G w y ≤ dist G w u)
    (heq : (nbr G u).card = (nbr G w).card) (hcomp : sigma G w ≤ sigma G u) :
    ∃ S : V → Finset V, graph S = G ∧ valid S ∧ (∀ a b, b ∈ S a → a ∉ S b) ∧
      ∃ (a b : V), a = u ∧ b = w ∧ S a = nbr G a ∧ a ∉ nbr G b ∧
        (nbr G b).card = (S a).card ∧ conn (graph (Function.update S a (nbr G b))) ∧
          ∀ α : ℝ, cost (Function.update S a (nbr G b)) α a + dist G w u ≤ cost S α a + 2 := by
  let f := Fintype.equivFin V
  let S : V → Finset V := fun a ↦
    (nbr G a).filter (fun b ↦ a = u ∨ (b ≠ u ∧ f a < f b))
  have memS (a b : V) : b ∈ S a ↔ G a b ∧ (a = u ∨ (b ≠ u ∧ f a < f b)) := by
    simp [S, nbr]
  have hgraph : graph S = G := by
    funext a b
    apply propext
    rw [graph, memS, memS]
    constructor
    · exact fun h ↦ h.elim And.left (fun h' ↦ hs b a h'.1)
    intro hab
    by_cases ha : a = u
    · exact Or.inl ⟨hab, Or.inl ha⟩
    by_cases hb : b = u
    · exact Or.inr ⟨hs _ _ hab, Or.inl hb⟩
    have hne : a ≠ b := by rintro rfl; exact hir _ hab
    rcases lt_or_gt_of_ne (f.injective.ne hne) with h | h
    · exact Or.inl ⟨hab, Or.inr ⟨hb,h⟩⟩
    · exact Or.inr ⟨hs _ _ hab, Or.inr ⟨ha,h⟩⟩
  refine ⟨S, hgraph, ?_, ?_, ?_⟩
  · intro a ha
    exact hir a ((memS a a).mp ha).1
  · intro a b hab hba
    obtain ⟨h, ha⟩ := (memS a b).mp hab
    have hb := ((memS b a).mp hba).2
    rcases ha with rfl | ⟨hu,hl⟩ <;> rcases hb with rfl | ⟨hv,hr⟩
    · exact hir _ h
    · exact hv rfl
    · exact hu rfl
    · exact (not_lt_of_ge hl.le) hr

  · let T := nbr G w
    have hu : u ∉ T := by
      intro hu'
      have hwu : G w u := (mem_filter.mp hu').2
      have hh := tail_far (n := 2) hc hwu hL
      simp at hh
    let S' := Function.update S u T
    have hs' (a b : V) : graph S' a b → graph S' b a := Or.symm
    have hoff (a b : V) (ha : a ≠ u) (hb : b ≠ u) (h : G a b) : graph S' a b := by
      rw [← hgraph] at h
      simpa only [graph, S', Function.update_of_ne ha, Function.update_of_ne hb] using h
    have hon (z : V) (hz : G w z) : graph S' u z :=
      Or.inl (by simp [S', T, nbr, hz])
    obtain ⟨hcon, hshort⟩ := shorter hc hs hs' hL hfar hoff hon
    have hSu : S u = nbr G u := by ext b; simp [memS,nbr]
    have hSu' : S' u = nbr G w := Function.update_self _ _ _
    refine ⟨u, w, rfl, rfl, hSu, hu, by rw [hSu,heq], hcon, ?_⟩
    intro α
    change cost S' α u + _ ≤ cost S α u + _
    rw [cost, cost, hgraph, hSu, hSu', heq]
    linarith

variable {k q : ℕ} {R : V → V → Prop}

private theorem eq_class (hg : Geometry R k q) :
    ∃ B : Finset V, Fintype.card V ≤ 2*B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, (nbr (eraseLoops R) a).card = (nbr (eraseLoops R) b).card := by
  have hnbr (a : V) : nbr (eraseLoops R) a = (nbr R a).erase a := by
    ext b
    simp [nbr,eraseLoops,ne_comm,and_comm]
  let p (x : V) := R x x
  have he := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at he
  by_cases hb : Fintype.card V ≤ 2*(univ.filter p).card
  · refine ⟨_, hb, ?_⟩
    intro a ha b hbb
    have ha' : a ∈ nbr R a := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    have hb' : b ∈ nbr R b := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hbb).2⟩
    rw [hnbr, hnbr, card_erase_of_mem ha', card_erase_of_mem hb', hg.degree, hg.degree]
  · refine ⟨univ.filter (fun x ↦ ¬ p x), by omega, ?_⟩
    intro a ha b hbb
    have ha' : a ∉ nbr R a := fun h ↦ (mem_filter.mp ha).2 (mem_filter.mp h).2
    have hb' : b ∉ nbr R b := fun h ↦ (mem_filter.mp hbb).2 (mem_filter.mp h).2
    rw [hnbr, hnbr, erase_eq_of_notMem ha', erase_eq_of_notMem hb', hg.degree, hg.degree]

private theorem large (hk : 2 ≤ k) (he : Estimates (eraseLoops R) k q) :
    4*((q+1)^k)^(2*k-1) < Fintype.card V := by
  let d := (q+1)^k
  have hd : 40 ≤ d := he.large
  have hh : (3:ℝ)*(d:ℝ)^(2*k) ≤ 4*(Fintype.card V : ℝ) := by
    have hb : (3:ℝ)/4*(d:ℝ)^(2*k) ≤ (Fintype.card V : ℝ) := he.big
    linarith
  have hn : 3*d^(2*k) ≤ 4*Fintype.card V := by exact_mod_cast hh
  rw [show 2*k = (2*k-1)+1 by omega, pow_succ] at hn
  have hp := Nat.pow_pos (n := 2*k-1) (show 0 < d by omega)
  have hm := Nat.mul_le_mul_left (d^(2*k-1)) hd
  change 4*d^(2*k-1) < _
  omega

end Copy

/-- On each network in our theorem there is also a choice of unique buyers
for which the network fails to be an equilibrium, independently of price. -/
theorem copying_gain {V : Type} [Fintype V] {R : V → V → Prop} {k q : ℕ}
    (hk : 2 ≤ k) (hg : Geometry R k q) (he : Estimates (eraseLoops R) k q) :
    ∃ S : V → Finset V, graph S = eraseLoops R ∧ valid S ∧
      (∀ a b, b ∈ S a → a ∉ S b) ∧
      ∃ (a b : V), dist (eraseLoops R) b a = 2*k ∧ S a = nbr (eraseLoops R) a ∧
        a ∉ nbr (eraseLoops R) b ∧ (nbr (eraseLoops R) b).card = (S a).card ∧
        conn (graph (Function.update S a (nbr (eraseLoops R) b))) ∧
        ∀ α : ℝ, cost (Function.update S a (nbr (eraseLoops R) b)) α a + ((2*k:ℕ):ℝ) ≤
          cost S α a + 2 := by
  let G := eraseLoops R
  have hc : conn G := he.connected
  have hs : ∀ a b, G a b → G b a := fun a b h ↦ ⟨hg.symm a b h.1, h.2.symm⟩
  have hir : ∀ a, ¬G a a := fun _ h ↦ h.2 rfl
  have hd : ∀ a, (nbr G a).card ≤ (q+1)^k := by
    intro a
    refine le_trans (card_le_card ?_) (hg.degree a).le
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.1⟩
  have hl := Copy.large hk he
  obtain ⟨B,hB,hB'⟩ := Copy.eq_class hg
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have hb : (ball G (2*k) x).card ≤ 2*((q+1)^k)^(2*k-1) := by
    have hh := ball_le_two hc hd (le_trans (by decide : 2 ≤ 40) he.large) (2*k-1) x
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at hh
  obtain ⟨y,hy,hxy⟩ := exists_mem_notMem_of_card_lt_card
    (show (ball G (2*k) x).card < B.card by omega)
  have hyd : dist G x y = 2*k := by
    apply le_antisymm (he.diameter _ _)
    exact le_of_not_gt fun h ↦ hxy (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hxd : dist G y x = 2*k := (Copy.dist_sym hc hs y x).trans hyd
  have heq := hB' x hx y hy
  rcases le_total (sigma G x) (sigma G y) with h | h
  · obtain ⟨S,hg,hv,ho,a,b,rfl,rfl,ha,hb,hc,hd,hgain⟩ := Copy.assign hc hs hir (by omega : 2 < dist G x y)
      (fun z ↦ (he.diameter x z).trans hyd.ge) heq.symm h
    exact ⟨S,hg,hv,ho,a,b,hyd,ha,hb,hc,hd,by rwa [hyd] at hgain⟩
  · obtain ⟨S,hg,hv,ho,a,b,rfl,rfl,ha,hb,hc,hd,hgain⟩ := Copy.assign hc hs hir (by omega : 2 < dist G y x)
      (fun z ↦ (he.diameter y z).trans hxd.ge) heq h
    exact ⟨S,hg,hv,ho,a,b,hxd,ha,hb,hc,hd,by rwa [hxd] at hgain⟩

/-- These buyers fail even the weak Nash condition at every price. -/
theorem copying_no_nash {V : Type} [Fintype V] {R : V → V → Prop} {k q : ℕ}
    (hk : 2 ≤ k) (hg : Geometry R k q) (he : Estimates (eraseLoops R) k q) :
    ∃ S : V → Finset V, graph S = eraseLoops R ∧ valid S ∧
      (∀ a b, b ∈ S a → a ∉ S b) ∧ ∀ α : ℝ, ¬nash S α := by
  obtain ⟨S,hS,hv,ho,a,b,_,_,ha,_,hc,hgain⟩ := copying_gain hk hg he
  refine ⟨S,hS,hv,ho,?_⟩
  intro α h
  have hh : (2:ℝ) < ((2*k:ℕ):ℝ) := by exact_mod_cast (show 2 < 2*k by omega)
  have hc' := h.2.2 a _ ha hc
  linarith [hgain α]

theorem copying {V : Type} [Fintype V] {R : V → V → Prop} {k q : ℕ}
    (hk : 2 ≤ k) (hg : Geometry R k q) (he : Estimates (eraseLoops R) k q) :
    ∃ S : V → Finset V, graph S = eraseLoops R ∧ valid S ∧
      (∀ a b, b ∈ S a → a ∉ S b) ∧ ∀ α : ℝ, ¬strictNE S α := by
  obtain ⟨S,hS,hv,ho,hn⟩ := copying_no_nash hk hg he
  exact ⟨S,hS,hv,ho,fun α h ↦ hn α h.nash⟩

end
end NCG
