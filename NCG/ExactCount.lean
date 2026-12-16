import NCG.CountBridge
import NCG.ExtensionCount

/-!
# Exact first-step count, enumerative part

For a fixed complete flag F, the conditions (13) admit exactly q^{k(2k-1)}
even partial flags. After m steps the exponent is m(4k-2m-1), the sum of
the first m exponents 2r-1 in the decreasing list r = 2k-1, ..., 1.
-/

open DegreeDiameter Module

namespace NCG.Fold

variable {K : Type} [Field K] [Finite K] {k : ℕ}

namespace LineCount

/-- Each prefix has the same number of extensions, since the invariant
needed by the two successive line counts holds for every prefix. -/
theorem card_next (F : Plan K k) (m : ℕ) (hm : m < k) (s : Segment F m) :
    Nat.card {X : Sub K k // Next F m (s.entry m) X} =
      Nat.card K ^ (2*(2*k+1-2*(m+1))-1) := by
  let r := 2*k+1-2*(m+1)
  have hr : r + 2*(m+1) = 2*k+1 ∧ 0 < r := by unfold r; omega
  exact card_extensions (r := r) (b := 2*(m+1)) (s.entry m)
    (spaceAt F (r-1)) (spaceAt F r) (spaceAt F (r+1))
    hr.2 (by omega) (by simp [Space]; omega)
    (by rw [s.rank _ le_rfl]; omega)
    (spaceAt_rank F _ (by omega)) (spaceAt_rank F _ (by omega)) (spaceAt_rank F _ (by omega))
    (spaceAt_mono F (by omega)) (spaceAt_mono F (by omega)) (s.disjoint hm)

/-- Multiplication of the prefix counts, including the empty prefix. -/
theorem card_segments (F : Plan K k) (m : ℕ) (hm : m ≤ k) :
    Nat.card (Segment F m) = Nat.card K ^ (m*(4*k-(2*m+1))) := by
  induction m with
  | zero =>
    letI : Fintype (Segment F 0) := Fintype.ofFinite _
    simp [Nat.card_eq_fintype_card]
  | succ m ih =>
    letI : Fintype (Segment F m) := Fintype.ofFinite _
    letI : Finite (Sub K k) :=
      Finite.of_injective (fun U : Sub K k ↦ (U : Set (Space K (2*k+1))))
        SetLike.coe_injective
    let a := 4*k-(2*(m+1)+1)
    let e := 2*(2*k+1-2*(m+1))-1
    have hexp : m*(4*k-(2*m+1)) + e = (m+1)*a := by
      rw [show 4*k-(2*m+1) = a + 2 by unfold a; omega]
      calc
        m*(a+2)+e = m*a + (2*m+e) := by ring
        _ = (m+1)*a := by rw [show 2*m+e = a by unfold a e; omega]; ring
    calc
      Nat.card (Segment F (m+1)) =
          Nat.card (Σ s : Segment F m, {X : Sub K k // Next F m (s.entry m) X}) :=
        Nat.card_congr (Segment.splitLast F m)
      _ = ∑ s : Segment F m, Nat.card {X : Sub K k // Next F m (s.entry m) X} := Nat.card_sigma
      _ = ∑ _s : Segment F m, Nat.card K ^ e := by
        apply Finset.sum_congr rfl
        intro s _
        exact card_next F m (by omega) s
      _ = Nat.card (Segment F m) * Nat.card K ^ e := by simp [Nat.card_eq_fintype_card]
      _ = Nat.card K ^ ((m+1)*a) := by rw [ih (by omega), ← pow_add, hexp]

end LineCount

/-- Exact first-step count (Lemma 4.5): the number of even flags that
pass the line tests (13) for this specified completion is q^{kT}. -/
theorem card_forcedRanks (F : CompleteFlag K (Space K (2*k+1)) (2*k+1)) :
    Nat.card {X : E K k // forcedRanks F X} = Nat.card K ^ (k * (2*k-1)) := by
  rw [LineCount.card_eq_segments, LineCount.card_segments F k le_rfl,
      show 4*k-(2*k+1) = 2*k-1 by omega]

end NCG.Fold
