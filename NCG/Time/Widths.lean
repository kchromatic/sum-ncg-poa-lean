import NCG.Time.Language

/-!
# Widths of stored values and arithmetic temporaries

Each value is represented recursively, one bounded register for each
numeric leaf. All loop counters, including the end sentinel of first,
fit in these same registers. Products, sums and all partial sums before
saturation fit in double width.
-/

namespace NCG.Time

open Finset

/-- Admissible contents of every register in a value of a given shape. -/
def Fits (n : ℕ) : (t : Ty) → Val n t → Prop
  | .bit, _ => True
  | .num, v => v ≤ cap n
  | .prod a b, v => Fits n a v.1 ∧ Fits n b v.2
  | .vec _ a, v => ∀ i, Fits n a (v i)

theorem fits_zero (n : ℕ) (t : Ty) : Fits n t (zero n t) := by
  induction t with
  | bit => trivial
  | num => exact Nat.zero_le _
  | prod _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | vec _ _ ih => exact fun _ => ih

theorem Span.len_le_cap (s : Span) (n : ℕ) : s.len n ≤ cap n := by
  apply le_trans _ (small_le_cap n)
  cases s with
  | v =>
    calc
      n ≤ (n + 3)^1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  | e =>
    calc
      n*n ≤ (n + 3)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem ten_le_cap (n : ℕ) : 10 ≤ cap n := by
  calc
    10 ≤ 3^5 := by decide
    _ ≤ (n+3)^5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := small_le_cap n

private theorem fits_iter {n : ℕ} {a : Ty} {f : ℕ → Val n a → Val n a} {z : Val n a}
    (hz : Fits n a z)
    (hf : ∀ i y, i ≤ cap n → Fits n a y → Fits n a (f i y)) (j : ℕ) (hj : j ≤ cap n) :
    Fits n a (iter f z j) := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [iter]
    exact hf _ _ (by omega) (ih (by omega))

/-- Uniform in the program, including composition and loop feedback. -/
theorem Term.fits {Γ a : Ty} (p : Term Γ a) (n : ℕ) (x : Val n Γ) (hx : Fits n Γ x) :
    Fits n a (p.eval n x) := by
  induction p with
  | arg => exact hx
  | num k => exact (min_le_right k 10).trans (ten_le_cap n)
  | size => exact Span.len_le_cap .v n
  | bool | eq | lt | le | and | or | not | any | all => trivial
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁ _ hx, ih₂ _ hx⟩
  | fst _ ih => exact (ih _ hx).1
  | snd _ ih => exact (ih _ hx).2
  | comp _ _ ih₁ ih₂ => exact ih₁ _ (ih₂ _ hx)
  | cond _ _ _ _ ih₁ ih₂ =>
    rw [eval]
    split
    · exact ih₁ _ hx
    · exact ih₂ _ hx
  | add | mul | sum => exact min_le_right _ _
  | sub _ _ ih _ => exact (Nat.sub_le _ _).trans (ih _ hx)
  | get _ _ ih _ =>
    rw [eval]
    split
    · exact ih _ hx _
    · exact fits_zero _ _
  | tab s _ ih =>
    exact fun i => ih (x,i.val) ⟨hx, i.isLt.le.trans (s.len_le_cap n)⟩
  | max s _ ih =>
    rw [eval, Fits]
    exact Finset.sup_le fun i _ => ih (x,i.val) ⟨hx, i.isLt.le.trans (s.len_le_cap n)⟩
  | first s _ _ =>
    rw [eval, Fits]
    split
    · exact (Fin.isLt _).le.trans (s.len_le_cap n)
    · exact s.len_le_cap n
  | loop s _ _ ih₁ ih₂ =>
    rw [eval]
    apply fits_iter (ih₁ _ hx) _ _ (s.len_le_cap n)
    exact fun i y hi hy => ih₂ (x,i,y) ⟨hx,hi,hy⟩

/-- The extra high bit allows the inclusive endpoint of the value range. -/
theorem register_bits {n a : ℕ} (ha : a ≤ cap n) : a < 2 ^ ((n+3)^5 + 1) :=
  ha.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem intermediate_bits {n a : ℕ} (ha : a ≤ cap n ^ 2) :
    a < 2 ^ (2*((n+3)^5) + 1) := by
  unfold cap at ha
  rw [← pow_mul, Nat.mul_comm _ 2] at ha
  exact ha.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem raw_mul_bound {n a b : ℕ} (ha : a ≤ cap n) (hb : b ≤ cap n) :
    a*b ≤ cap n ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul ha hb

theorem raw_add_bound {n a b : ℕ} (ha : a ≤ cap n) (hb : b ≤ cap n) :
    a+b ≤ cap n ^ 2 := by
  calc
    a+b ≤ cap n + cap n := Nat.add_le_add ha hb
    _ = 2 * cap n := (two_mul _).symm
    _ ≤ cap n ^ 2 := raw_mul_bound (le_trans (by decide : 2 ≤ 10) (ten_le_cap n)) le_rfl

/-- Applies to every partial sum, irrespective of the traversal order. -/
theorem raw_sum_bound {s : Span} {n : ℕ} (I : Finset (Fin (s.len n)))
    (f : Fin (s.len n) → ℕ) (hf : ∀ i, f i ≤ cap n) :
    ∑ i ∈ I, f i ≤ cap n ^ 2 := by
  have hI : I.card ≤ s.len n := by simpa using card_le_univ I
  have hh := sum_le_card_nsmul I f (cap n) (fun i _ => hf i)
  rw [smul_eq_mul] at hh
  exact hh.trans (raw_mul_bound (hI.trans (s.len_le_cap n)) le_rfl)

end NCG.Time
