import NCG.Time.Agreement
import NCG.Time.Registers
import NCG.Time.Degree
import NCG.Margin

/-!
# Polynomial running time in Lemma 2.3

The only external data are the n-by-n Boolean adjacency matrix and its
dimension. No real numbers, distances, orientations or decompositions
occur in this input. The output is the n-by-n Boolean purchase matrix.
The graph hypotheses are used only for correctness, never for the time
bound. The deliberately loose bound uses the uniform fees in Prices.
-/

namespace NCG.Time

variable {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
/-- The kernel evaluates two structural functions on the fixed program.
No native-code oracle participates in the numerical certificate. -/
theorem buyer_certificate : buyer.exponent = 22 ∧ buyer.bill 1 = 7678306039040 := by
  decide +kernel

/-- This polynomial is independent of the graph and its order. -/
noncomputable def timePolynomial : Polynomial ℕ := buyer.polynomial

theorem time_degree : timePolynomial.natDegree ≤ 22 :=
  buyer.degree_le.trans_eq buyer_certificate.1

theorem time_exact (g : Matrix n Bool) :
    (buyer.execute n g).2 = timePolynomial.eval n := by
  rw [Term.execute_eq]
  exact (buyer.polynomial_eval n).symm

/-- Every input, even a non-graph, takes a polynomial number of bit-cost
units in the eager machine. No lower bound on q or k occurs here. -/
theorem time_bound (g : Matrix n Bool) (hn : 1 ≤ n) :
    (buyer.execute n g).2 ≤ 7678306039040 * n^22 := by
  rw [Term.execute_eq]
  have h := buyer.bill_le_pow hn
  rw [buyer_certificate.1, buyer_certificate.2] at h
  exact h

/-- The input and output packets each have n² bits. The bound is
polynomial even when expressed directly in the number of input bits. -/
theorem input_bit_bound (g : Matrix n Bool) (hn : 1 ≤ n) :
    bits n BM = n*n ∧ (buyer.execute n g).2 ≤ 7678306039040 * (bits n BM)^11 := by
  have hb : bits n BM = n*n := by simp [bits, Span.len]
  refine ⟨hb,?_⟩
  rw [hb, ← sq, ← pow_mul]
  exact time_bound g hn

/-- The same polynomial works simultaneously at all orders. The output
matrix needs only the indicated packet, and the time counter includes
writing the result. The input and output types are identical. -/
theorem matrix_certificate :
    ∃ T : Polynomial ℕ, T.natDegree ≤ 22 ∧
      ∀ (m : ℕ) (g : Matrix m Bool),
        let out := buyer.execute m g
        bits m BM = m*m ∧
        unpack m BM (buyer.packed m (pack m BM g)) = out.1 ∧
        out.2 = T.eval m ∧
        (1 ≤ m → out.2 ≤ 7678306039040 * (m*m)^11) := by
  refine ⟨timePolynomial, time_degree, ?_⟩
  intro m g
  have hb : bits m BM = m*m := by simp [bits, Span.len]
  refine ⟨hb, ?_, time_exact g, fun hm => ?_⟩
  · rw [Term.execute_eq]
    exact buyer.packed_correct m g (fun _ _ => trivial)
  · simpa only [hb] using (input_bit_bound g hm).2

/-- A direct correctness bridge to the previous Lean executable on a
graph with known positive diameter. It also checks the tie-breaking rule. -/
theorem execute_agrees (g : Matrix n Bool) (hc : conn (rel g))
    (hi : ∀ u, ¬ rel g u u) (hs : ∀ u v, rel g u v → rel g v u)
    (L : ℕ) (hL : 0 < L) (hd : ∀ u v, dist (rel g) u v ≤ L)
    (hatt : ∃ u v, dist (rel g) u v = L) :
    decode (buyer.execute n g).1 = (Deterministic.assign (rel g) L).1 := by
  rw [Term.execute_eq]
  exact buyer_agrees g hc hi hs L hL hd hatt

/-- Lemma 2.3 with the explicit program, the union test (6), and the
consequent all-deviations margin (9). Every conclusion refers to the same
deterministically computed output. -/
theorem polynomial_buyers (g : Matrix n Bool) (L d : ℕ) (ρ : ℝ)
    (hn : 2 ≤ n) (hc : conn (rel g))
    (hi : ∀ u, ¬ rel g u u) (hs : ∀ u v, rel g u v → rel g v u)
    (hdeg : ∀ u, (nbr (rel g) u).card ≤ d) (hd : 40 ≤ d)
    (hL : 2 ≤ L) (hdiam : ∀ u v, dist (rel g) u v ≤ L)
    (hp : 0 < ρ) (hr : 200 * ρ * Real.log n ≤ 1)
    (hpr : ∀ u v, rel g u v →
      15 / 16 * (d : ℝ)^(L-1) ≤ ((priv (rel g) L u v).card : ℝ))
    (hO : ∀ v z, v ≠ z →
      ((ball (rel g) L v ∩ ball (rel g) L z).card : ℝ) ≤ ρ * (d : ℝ)^(L-1)) :
    let out := buyer.execute n g
    let S := decode out.1
    out.2 ≤ 7678306039040 * n^22 ∧
    S = (Deterministic.assign (rel g) L).1 ∧
    BalancedTest (rel g) L d S ∧ (∀ u, RepairTest (rel g) L d S u) ∧
    UniformMargin S L d ∧
    ∀ α : ℝ, 8 * (d : ℝ)^(L-1) / d ≤ α → α ≤ 5 / 6 * (d : ℝ)^(L-1) →
      strictNE S α := by
  let G := rel g
  let P := (d : ℝ)^(L-1)
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa
  have hdpos : 0 < d := by omega
  have hP : 0 < P := by unfold P; positivity
  have hL' : 0 < L := by omega
  have hB (z : Fin n) : ((ball G L z).card : ℝ) ≤ (1+2/40)*P := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ L by omega)] using ball_le hc hdeg hd (L-1) z
  have hatt := diameter_from_private hc hn' hP hpr
  have eq := execute_agrees g hc hi hs L hL' hdiam hatt
  have hO' : letI : DecidableEq (Fin n) := Classical.typeDecidableEq _
             ∀ v z, v ≠ z → ((ball G L v ∩ ball G L z).card : ℝ) ≤ ρ * P := by
    intro v z hvz
    have H := hO v z hvz
    have he : Classical.typeDecidableEq (Fin n) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [he]
    exact H
  have hb : BalancedTest G L d (Deterministic.assign (rel g) L).1 :=
    (Deterministic.assign_spec (rel g) L ρ P hc hi hs hp
      (by simpa only [Fintype.card_fin] using hr) hn' hL' hP hB hO').2
  refine ⟨time_bound g (by omega),eq,?_⟩
  rw [eq]
  obtain ⟨he,hv,ho,hbal,hpay⟩ := hb
  have hm := uniformMargin_of_buyers hc hL' hdiam hdeg hd hpr he hv ho hpay
  have hc' : conn (graph (Deterministic.assign (rel g) L).1) := he.symm ▸ hc
  exact ⟨⟨he,hv,ho,hbal,hpay⟩,fun u => repairTest_of_sum hc hL' (hpay u),hm,
    fun _ lo hi' => hm.strictNE hv hc' hdpos lo hi'⟩

end NCG.Time
