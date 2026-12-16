import NCG.Defs
namespace NCG
open Finset
open scoped Classical
variable {V : Type} [Fintype V]

/-- The properties of the folded relation needed from finite geometry.
Here the relation is allowed to have loops. -/
structure Geometry (R : V → V → Prop) (k q : ℕ) : Prop where
  symm : ∀ x y, R x y → R y x
  degree : ∀ x, (nbr R x).card = (q+1)^k
  cover : ∀ x y, steps R (2*k) x y
  size : q^(2*k^2) ≤ Fintype.card V
  transitive : ∀ u v w, R u v → R u w → ∃ σ τ : V ≃ V, σ u = u ∧ τ v = w ∧
    ∀ x y, R (σ x) (τ y) ↔ R x y
  overlap : ∀ v z, v ≠ z →
    (univ.filter (fun x => steps R (2*k-1) v x ∧ steps R (2*k-1) z x)).card * (q+1) ≤
    k*(2*k-1)*((q+1)^k)^(2*k-1)

/-- The hypotheses sufficient for the buyer assignment and welfare arguments. -/
structure Estimates (G : V → V → Prop) (k q : ℕ) : Prop where
  connected : conn G
  diameter : ∀ u v, dist G u v ≤ 2*k
  upper : Fintype.card V ≤ ((q+1)^k)^(2*k)
  big : (3:ℝ)/4 * (((q+1)^k : ℕ) : ℝ)^(2*k) ≤ (Fintype.card V : ℝ)
  large : 40 ≤ (q+1)^k
  sparse : 200 * (3*(k:ℝ)^2/q) * Real.log (Fintype.card V) ≤ 1
  small : 3*(k:ℝ)^2/q ≤ 5/8
  private_lb : ∀ u v, G u v →
    15/16 * (((q+1)^k : ℕ) : ℝ)^(2*k-1) ≤ ((priv G (2*k) u v).card : ℝ)
  overlap : ∀ v z, v ≠ z →
    ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
      (3*(k:ℝ)^2/q) * (((q+1)^k : ℕ) : ℝ)^(2*k-1)

end NCG
