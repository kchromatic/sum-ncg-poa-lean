import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
We count endpoints rather than walks. At step t+1 the exceptional endpoints
are covered by the successors of exceptional endpoints at t, together with
a small exceptional fraction of the successors of all other endpoints.
-/

namespace NCG.FlagCount

theorem cover {A B : Type} [Finite A] [Finite B] (U : B → Prop) (p : A → B → Prop)
    (q d : ℕ) (h : ∀ b, U b → ∃ a, p a b)
    (hc : ∀ a, Nat.card {b // p a b} * q ≤ d) :
    Nat.card {b // U b} * q ≤ Nat.card A * d := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let f : {b // U b} → Σ a, {b // p a b} := fun x ↦
    ⟨(h x.1 x.2).choose, x.1, (h x.1 x.2).choose_spec⟩
  have hf : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (congrArg (fun w : Σ a, {b // p a b} ↦ w.2.1) heq)
  calc
    _ ≤ Nat.card (Σ a, {b // p a b}) * q :=
      Nat.mul_le_mul_right q (Nat.card_le_card_of_injective f hf)
    _ = ∑ a, Nat.card {b // p a b} * q := by rw [Nat.card_sigma, Finset.sum_mul]
    _ ≤ ∑ _ : A, d := Finset.sum_le_sum (fun a _ ↦ hc a)
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem split {B : Type} [Finite B] (U p r : B → Prop)
    (h : ∀ b, U b → p b ∨ r b) :
    Nat.card {b // U b} ≤ Nat.card {b // p b} + Nat.card {b // r b} := by
  classical
  let f : {b // U b} → {b // p b} ⊕ {b // r b} :=
    fun x ↦ if hp : p x.1 then .inl ⟨x.1, hp⟩ else .inr ⟨x.1, (h x.1 x.2).resolve_left hp⟩
  let g : {b // p b} ⊕ {b // r b} → B := Sum.elim Subtype.val Subtype.val
  have hg (x : {b // U b}) : g (f x) = x.1 := by
    dsimp [f]
    split <;> rfl
  rw [← Nat.card_sum]
  apply Nat.card_le_card_of_injective f
  intro x y heq
  apply Subtype.ext
  rw [← hg x, ← hg y, heq]

/-- At most one option in each coordinate produces the exceptional event.
The update operation records any prescribed replacement of that coordinate.
This proves the bound even if different coordinates have overlapping events. -/
theorem tuples {X : Type} [Finite X] {k q : ℕ}
    (T : Fin k → Type) [∀ i, Finite (T i)] (hT : ∀ i, Nat.card (T i) = q)
    (e : X → ∀ i, T i) (he : Function.Injective e)
    (U : X → Prop) (p : ∀ i, T i → Prop)
    (h : ∀ x, U x → ∃ i, p i (e x i))
    (hu : ∀ i a b, p i a → p i b → a = b) :
    Nat.card {x // U x} * q ≤ k * q^k := by
  classical
  have hc : Nat.card (∀ i, T i) = q^k := by simp [Nat.card_pi, hT]
  have hk : Nat.card (Fin k) * q^k = k * q^k := by simp
  rw [← hk]
  refine cover U (fun i x ↦ p i (e x i)) q _ h ?_
  intro i
  rw [← hc, ← hT i, ← Nat.card_prod]
  let f : {x // p i (e x i)} × T i → ∀ j, T j :=
    fun z ↦ Function.update (e z.1.1) i z.2
  apply Nat.card_le_card_of_injective f
  rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ heq
  have hab : a = b := by simpa [f] using congrFun heq i
  have hxy : x = y := by
    apply he
    funext j
    by_cases hji : j = i
    · subst j
      exact hu i _ _ hx hy
    · simpa [f, hji] using congrFun heq j
  subst y b
  rfl

/-- If the exceptional successors of each ordinary vertex are a fraction
at most k/q, the number of exceptional endpoints at time t is bounded by
kt/q times d^t. No assumption on successors of exceptional vertices other
than the degree bound is needed. -/
theorem propagate {W : Type} [Finite W] (k d q : ℕ) (step : W → W → Prop)
    (source : W) (reach bad : ℕ → W → Prop) (t : ℕ)
    (hbase : ∀ x, reach 0 x → source = x)
    (hstep : ∀ n y, reach (n+1) y → ∃ x, reach n x ∧ step x y)
    (hd : ∀ x, Nat.card {y // step x y} ≤ d)
    (hgood : ¬bad 0 source)
    (hb : ∀ n x, ¬bad n x → Nat.card {y // step x y ∧ bad (n+1) y} * q ≤ k*d) :
    Nat.card {x // reach t x} ≤ d^t ∧
    Nat.card {x // reach t x ∧ bad t x} * q ≤ k*t*d^t := by
  classical
  induction t with
  | zero =>
    have h₀ : IsEmpty {x // reach 0 x ∧ bad 0 x} := by
      exact ⟨fun x ↦ hgood ((hbase x.1 x.2.1).symm ▸ x.2.2)⟩
    have hc : Nat.card {x // reach 0 x} ≤ Nat.card Unit := by
      apply Nat.card_le_card_of_injective (fun _ ↦ ())
      exact fun x y _ ↦ Subtype.ext ((hbase x.1 x.2).symm.trans (hbase y.1 y.2))
    simpa using hc
  | succ t ih =>
    let A := {x // reach t x}
    let B := {x // reach t x ∧ bad t x}
    constructor
    · have hcov := cover (A := A) (reach (t+1)) (fun x y ↦ step x.1 y) 1 d
        (by
          intro y hy
          obtain ⟨x, hx, hxy⟩ := hstep t y hy
          exact ⟨⟨x,hx⟩, hxy⟩)
        (by intro x; simpa using hd x.1)
      rw [mul_one] at hcov
      rw [pow_succ]
      exact hcov.trans (Nat.mul_le_mul_right d ih.1)
    · let P (y : W) := ∃ x : B, step x.1 y
      let S (x : A) (y : W) := ¬bad t x.1 ∧ step x.1 y ∧ bad (t+1) y
      let Q (y : W) := ∃ x : A, S x y
      have hh := split (fun y ↦ reach (t+1) y ∧ bad (t+1) y) P Q (by
        rintro y ⟨hy, hby⟩
        obtain ⟨x, hx, hxy⟩ := hstep t y hy
        by_cases hx' : bad t x
        · exact Or.inl ⟨⟨x,hx,hx'⟩,hxy⟩
        · exact Or.inr ⟨⟨x,hx⟩,hx',hxy,hby⟩)
      have hp := cover (A := B) P (fun x y ↦ step x.1 y) 1 d (fun _ h ↦ h)
        (by intro x; simpa using hd x.1)
      rw [mul_one] at hp
      have hs := cover Q S q (k*d) (fun _ h ↦ h) (by
        intro x
        by_cases hx : bad t x.1
        · have : IsEmpty {y // S x y} := ⟨fun y ↦ y.2.1 hx⟩
          simp
        · simpa [S, hx] using hb t x.1 hx)
      have hpq : Nat.card {y // P y} * q ≤ k*t*d^t*d := by
        calc
          _ ≤ (Nat.card B * d)*q := Nat.mul_le_mul_right q hp
          _ = Nat.card B * q * d := by ring
          _ ≤ _ := Nat.mul_le_mul_right d ih.2
      calc
        _ ≤ (Nat.card {y // P y} + Nat.card {y // Q y}) * q :=
          Nat.mul_le_mul_right q hh
        _ ≤ k*t*d^t*d + d^t*(k*d) := by
          rw [add_mul]
          exact Nat.add_le_add hpq (hs.trans (Nat.mul_le_mul_right _ ih.1))
        _ = _ := by ring

end NCG.FlagCount
