import NCG.Revision
import NCG.Transfer
import NCG.Welfare
import NCG.DeviationsBridge
import NCG.Relabel

/-! # The unbounded price of anarchy in the SUM network creation game
This file specializes every geometric and game-theoretic ingredient. The final
theorems use Mathlib's simple graphs, extended distances and extended costs.
The same graph and profile work at all prices in the asserted closed interval. -/

namespace NCG
open Filter Asymptotics SumAsymptotics DegreeDiameter
open scoped Topology ENNReal

/-- The earlier averaging proof, kept for comparison. -/
theorem finiteConstructionByAveraging : AsymptoticInput Witness := by
  intro k q hk hprime hq d P
  obtain ⟨V, iV, R, hg⟩ := geometry_exists k q hk hprime
  have h := transfer hk hq hg
  have hk0 : 0 < k := by omega
  have hpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  obtain ⟨S, _, hS⟩ := obtainProfile hk hpos hg h
  refine ⟨Fintype.card V, hg.size, h.upper, V, iV, S, rfl, ?_⟩
  simpa only [P, d, Nat.cast_pow, ProfileResult] using hS

/-- Specialize the revised construction to a field of the given prime power.
This is the input used by all the asymptotic results below. -/
theorem finiteConstruction : AsymptoticInput Witness := by
  classical
  intro k q hk hprime hq d P
  let K := PrimePowerField ⟨q,hprime⟩
  letI : Fintype (Fold.E K k) := Fintype.ofFinite _
  have hK : Nat.card K = q := natCard_primePowerField ⟨q,hprime⟩
  have h := Paper.flagsWithMargin K k hk (hK.symm ▸ hq)
  rw [hK] at h
  obtain ⟨hl,hu,S,_,_,_,hS,_⟩ := h
  refine ⟨Fintype.card (Fold.E K k),hl,hu,Fold.E K k,inferInstance,S,rfl,?_⟩
  simpa only [P, d, Nat.cast_pow, ProfileResult] using hS

/-- All sizes, both strictness statements, and the welfare bound. -/
theorem nativeConstruction : AsymptoticInput MathlibGame.Witness :=
  finiteConstruction.mathlib

namespace Paper
open MathlibGame

/-- Theorems 1.1 and 1.4 jointly. Open the definition of MathlibGame.Witness
for the exact quantifiers on players, deviations, prices and comparison profiles. -/
theorem finite (k q : ℕ) (hk : 2 ≤ k) (hprime : IsPrimePow q) (hq : 2^15*k^5 ≤ q) :
    let d := (q+1)^k
    let P := d^(2*k-1)
    ∃ n : ℕ, q^(2*k^2) ≤ n ∧ n ≤ d^(2*k) ∧
      MathlibGame.Witness k n (8*(P:ℝ)/d) (5/6*(P:ℝ)) (k*(1-3/(d:ℝ))) d :=
  nativeConstruction k q hk hprime hq

/-- Corollary 1.2 with explicit uniformity over the price interval. -/
theorem sequence :
    ∃ n : ℕ → ℕ,
      (∀ k, 2 ≤ k →
        (qSeq k)^(2*k^2) ≤ n k ∧ n k ≤ dSeq k^(2*k) ∧
        0 < lower k ∧ lower k ≤ upper k ∧
        MathlibGame.Witness k (n k) (lower k) (upper k) (k*(1-relativeError k)) (dSeq k)) ∧
      Tendsto n atTop atTop ∧
      Tendsto relativeError atTop (𝓝 0) ∧
      ((fun k : ℕ => (k:ℝ)) =Θ[atTop]
        (fun k => Real.sqrt (Real.log (n k) / Real.log (Real.log (n k))))) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ a : ℝ, lower k ≤ a → a ≤ upper k →
        |a/(n k:ℝ)| < δ ∧ |Real.log a/Real.log (n k)-1| < δ := by
  obtain ⟨n, hn, ht, he, hs, _⟩ := asymptoticSeries nativeConstruction
  exact ⟨n, hn, ht, he, hs, fun _ hδ =>
    pricesUniform (fun k hk => ⟨(hn k hk).1,(hn k hk).2.1⟩) hδ⟩

/-- The conjectured absolute constant does not exist. -/
theorem unbounded (C : ℝ) :
    ∃ᶠ n in atTop, ∃ α : ℝ, 0 < α ∧ ENNReal.ofReal C < MathlibGame.PoA n α :=
  MathlibGame.unbounded finiteConstruction C

/-- Corollary 1.3, the exact price (including reciprocal exponents). -/
theorem fixedPrice {ε : ℝ} (hε : 0 < ε) (hhalf : ε < 1/2) :
    ENNReal.ofReal ((⌈1/ε⌉₊:ℝ)-1) ≤
      limsup (fun n : ℕ => MathlibGame.PoA n ((n:ℝ)^(1-ε))) atTop :=
  MathlibGame.fixed_limsup finiteConstruction hε hhalf

/-- Corollary 1.3 is witnessed by strict equilibria. -/
theorem fixedPriceStrict {ε : ℝ} (hε : 0 < ε) (hhalf : ε < 1/2) :
    ∀ r : ℝ, r < (⌈1/ε⌉₊:ℝ)-1 →
      ∃ᶠ n : ℕ in atTop, ∃ lo hi R d,
        MathlibGame.Witness (⌈1/ε⌉₊-1) n lo hi R d ∧
        lo ≤ (n:ℝ)^(1-ε) ∧ (n:ℝ)^(1-ε) ≤ hi ∧ r < R :=
  fixedExponentFrequently nativeConstruction hε hhalf

/-- Theorem 1.4 and the simultaneous growth rate in the abstract. -/
theorem growth :
    ∃ᶠ n : ℕ in atTop,
      let s := Real.sqrt (Real.log n / Real.log (Real.log n))
      ∃ k lo hi R d, MathlibGame.Witness k n lo hi R d ∧ 0 < lo ∧ lo ≤ hi ∧
        s/14 ≤ R ∧ 2*s/7 ≤ 2*(k:ℝ) ∧ 2*(k:ℝ) ≤ 6*s :=
  sharpScaleFrequently nativeConstruction

end Paper
end NCG
