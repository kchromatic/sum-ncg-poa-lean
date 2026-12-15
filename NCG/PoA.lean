import NCG.Results
import NCG.Asymptotics
import Mathlib.Data.ENNReal.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-!
Literal price of anarchy results.  We use a supremum in the extended nonnegative
reals. This lets us take a limit superior without appealing to a separate upper
bound. All witnesses below are strict equilibria although the supremum also
ranges over weak Nash equilibria.
-/
open Filter Finset
open scoped ENNReal Classical
noncomputable section

namespace NCG
variable {V : Type} [Fintype V]

/-- Every unilateral change that leaves the graph connected has at least the
old cost. A change that disconnects the graph has infinite cost. -/
def nash (S : V → Finset V) (α : ℝ) : Prop :=
  valid S ∧ conn (graph S) ∧ ∀ u (T : Finset V), u ∉ T →
    conn (graph (Function.update S u T)) →
    cost S α u ≤ cost (Function.update S u T) α u

theorem strictNE.nash {S : V → Finset V} {α : ℝ} (h : strictNE S α) : NCG.nash S α := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro u T hT hc
  by_cases he : T = S u
  · simp [he]
  · exact (h.2.2 u T hT he hc).le

/-- On the domain of the game all feasible finite denominators are positive. -/
theorem connected_social_pos {S : V → Finset V} {α : ℝ} (hn : 2 ≤ Fintype.card V)
    (hα : 0 ≤ α) (hc : conn (graph S)) : 0 < social S α := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  apply Finset.sum_pos _ univ_nonempty
  intro u _
  apply add_pos_of_nonneg_of_pos (mul_nonneg hα (Nat.cast_nonneg _))
  apply Finset.sum_pos' (fun x _ => Nat.cast_nonneg _)
  obtain ⟨v, hne⟩ := exists_ne u
  refine ⟨v, mem_univ _, Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_)⟩
  intro hz
  have hw := dist_steps hc u v
  rw [hz, steps] at hw
  exact hne hw.symm

/-- Social comparison profiles minimizing over all connected valid profiles. -/
def optimal (T : V → Finset V) (α : ℝ) : Prop :=
  valid T ∧ conn (graph T) ∧
    ∀ U : V → Finset V, valid U → conn (graph U) → social T α ≤ social U α

theorem optimum_exists_of_connected {T : V → Finset V}
    (hv : valid T) (hc : conn (graph T)) (α : ℝ) :
    ∃ U : V → Finset V, optimal U α := by
  let A := univ.filter (fun S : V → Finset V => valid S ∧ conn (graph S))
  have mem : ∀ S, S ∈ A ↔ valid S ∧ conn (graph S) := fun S => by simp [A]
  have hA : A.Nonempty := ⟨T, (mem T).2 ⟨hv, hc⟩⟩
  obtain ⟨U, hU, hmin⟩ := A.exists_min_image (fun S => social S α) hA
  exact ⟨U, ((mem U).1 hU).1, ((mem U).1 hU).2,
    fun S hS cS => hmin S ((mem S).2 ⟨hS, cS⟩)⟩

/-- Supremum of the ratios of the social costs of a Nash equilibrium and
an optimum on the *same* finite player type of size n. The definition
is used only for n ≥ 2 and positive prices. -/
def PoA (n : ℕ) (α : ℝ) : ℝ≥0∞ :=
  sSup {x | ∃ (W : Type) (_ : Fintype W) (S T : W → Finset W),
    Fintype.card W = n ∧ nash S α ∧ optimal T α ∧
    x = ENNReal.ofReal (social S α / social T α)}

/-- Equivalently, one can take the supremum over all connected comparison
profiles. In one direction this uses finiteness of the set of profiles. -/
theorem PoA_eq_sup_comparisons {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    PoA n α =
      sSup {x | ∃ (W : Type) (_ : Fintype W) (S T : W → Finset W),
        Fintype.card W = n ∧ nash S α ∧ valid T ∧ conn (graph T) ∧
        x = ENNReal.ofReal (social S α / social T α)} := by
  unfold PoA
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨W, iW, S, T, hW, hS, hT, rfl⟩
    exact le_sSup ⟨W, iW, S, T, hW, hS, hT.1, hT.2.1, rfl⟩
  · apply sSup_le
    rintro x ⟨W, iW, S, T, hW, hS, hv, hc, rfl⟩
    obtain ⟨U, hU⟩ := optimum_exists_of_connected hv hc α
    have hcW : 2 ≤ Fintype.card W := hW.symm ▸ hn
    have hnum := connected_social_pos hcW hα hS.2.1
    have hden := connected_social_pos hcW hα hU.2.1
    have hratio := div_le_div_of_nonneg_left hnum.le hden (hU.2.2 T hv hc)
    exact (ENNReal.ofReal_le_ofReal hratio).trans (le_sSup ⟨W, iW, S, U, hW, hS, hU, rfl⟩)

theorem Witness.le_PoA {k n lo hi R d} (h : Witness k n lo hi R d)
    {α : ℝ} (hl : lo ≤ α) (hu : α ≤ hi) : ENNReal.ofReal R ≤ PoA n α := by
  obtain ⟨W, iW, S, hW, _, _, _, hS⟩ := h
  obtain ⟨hne, T, hv, hc, hopt, _, hp⟩ := hS α hl hu
  exact (ENNReal.ofReal_le_ofReal hp).trans
    (le_sSup ⟨W, iW, S, T, hW, hne.nash, ⟨hv, hc, hopt⟩, rfl⟩)

/-- The price of anarchy is unbounded on every population tail. -/
theorem PoA_unbounded (fin : AsymptoticInput Witness) (C : ℝ) :
    ∃ᶠ n in atTop, ∃ α : ℝ, 0 < α ∧ ENNReal.ofReal C < PoA n α := by
  refine (unboundedPriceOfAnarchy fin (max C 0)).mono ?_
  rintro n ⟨k, lo, hi, R, d, hg, hl, hu, hr⟩
  obtain ⟨hc, hpos⟩ := max_lt_iff.mp hr
  exact ⟨lo, hl, ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hc).trans_le (hg.le_PoA le_rfl hu)⟩

/-- Corollary 1.3, literal limsup statement. The strict witnesses themselves
are supplied by `fixedExponentFrequently`. -/
theorem PoA_fixed_limsup (fin : AsymptoticInput Witness)
    {e : ℝ} (he : 0 < e) (he' : e < 1/2) :
    ENNReal.ofReal ((⌈1/e⌉₊:ℝ)-1) ≤
      limsup (fun n : ℕ => PoA n ((n:ℝ)^(1-e))) atTop := by
  by_contra! h
  obtain ⟨r, hr, hR⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal h)
  refine (not_le_of_gt ((ENNReal.lt_ofReal_iff_toReal_lt h.ne_top).2 hr)) ?_
  apply le_limsup_of_frequently_le'
  refine (fixedExponentFrequently fin he he' r hR).mono ?_
  rintro n ⟨lo, hi, R, d, hg, hl, hu, hrR⟩
  exact (ENNReal.ofReal_le_ofReal hrR.le).trans (hg.le_PoA hl hu)

end NCG
