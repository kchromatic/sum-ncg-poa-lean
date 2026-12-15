import NCG.Transfer

/-!
The unspecialized constants in the first-steps-and-balls lemma. For the game
proof it is more convenient to use the directly specialized numerical bounds
in NCG.transfer. Here we retain the dependence on η and d explicitly.
-/

open Finset
open scoped Classical

namespace NCG.Transfer

/-- Lemma 5.1. The transfer itself works without the large field threshold.
All quantities in the estimates are measured in the loop-erased graph. -/
theorem firstStepsAndBalls {V : Type} [Fintype V] {R : V → V → Prop} {k q : ℕ}
    (hk : 2 ≤ k) (hq : 2 ≤ q) (h : Geometry R k q) :
    let G := eraseLoops R
    let d := (q+1)^k
    let P := (d:ℝ)^(2*k-1)
    let η := 2*(k:ℝ)^2/q
    (1-η) * (d:ℝ)^(2*k) ≤ (Fintype.card V:ℝ) ∧
    (∀ u v, G u v → (1-3*η)*P ≤ ((priv G (2*k) u v).card : ℝ)) ∧
    (∀ v z, v ≠ z → ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
      (η + 4/d)*P) := by
  intro G d P η
  have hd : 2 ≤ d := hq.trans (Numeric.degree_ge_q hk q)
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hqp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ht : 2*k-1+1 = 2*k := by omega
  have hn := Numeric.order_lower (by omega : 0 < q) h.size
  have hc : conn G := by
    intro u v
    obtain ⟨m, _, hm⟩ := drop_loops (h.cover u v)
    exact ⟨m, hm⟩
  let W := fun v z => (univ.filter (fun x => steps R (2*k-1) v x ∧ steps R (2*k-1) z x)).card
  have hw (v z : V) (hne : v ≠ z) : (W v z:ℝ) ≤ η*P := by
    unfold η P
    rw [div_mul_eq_mul_div, le_div_iff₀ hqp]
    have hn' : W v z * q ≤ 2*k^2*d^(2*k-1) := Numeric.overlap_nat (h.overlap _ _ hne)
    exact_mod_cast hn'
  refine ⟨hn, ?_, ?_⟩
  · intro u v huv
    let e := Nat.card {x // exclusive R (2*k-1) u v x}
    have hcount : 2*(Fintype.card V:ℝ) ≤ (d:ℝ)*P + (d:ℝ)*e := by
      unfold P
      exact_mod_cast (show 2*Fintype.card V ≤ d*d^(2*k-1) + d*e from private_count hk h huv.1)
    have horder : (1-η)*((d:ℝ)*P) ≤ (Fintype.card V:ℝ) := by
      unfold P
      rw [← pow_succ', ht]
      exact hn
    have hex : (1-2*η)*P ≤ (e:ℝ) := by
      apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [hcount,horder]
    have hcover : (e:ℝ) ≤ ((priv G (2*k) u v).card:ℝ) + (W v u:ℝ) := by
      exact_mod_cast (show e ≤ (priv G (2*k) u v).card + W v u
        from private_cover hk h hc huv.1 hd)
    linarith only [hcover,hex,hw v u huv.2.symm]
  · intro v z hne
    have hi : ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
        (W v z : ℝ) + 4*(d:ℝ)^(2*k-1-1) := by
      exact_mod_cast (show (ball G (2*k) v ∩ ball G (2*k) z).card ≤
        W v z + 4*d^(2*k-1-1) from ball_inter hk h hc hd v z)
    refine hi.trans ?_
    have hP : P = (d:ℝ)^(2*k-1-1)*d := by
      rw [← pow_succ, show 2*k-1-1+1 = 2*k-1 by omega]
    rw [add_mul]
    refine add_le_add (hw _ _ hne) ?_
    rw [hP]
    exact le_of_eq (by field_simp)

end NCG.Transfer
