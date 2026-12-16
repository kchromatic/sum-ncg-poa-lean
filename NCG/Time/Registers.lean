import NCG.Time.Execution

/-!
# Relating the charges of executed instructions to binary operations

For arbitrary child programs, these bounds include the cost of the
children. They apply whenever the input fits. In particular every matrix
of input bits fits. There is no assumption on graph distances here.
-/

namespace NCG.Time.Term
open Finset
variable {Γ a : Ty} {s : Span} {n : ℕ}

theorem executed_fits (p : Term Γ a) (x : Val n Γ) (hx : Fits n Γ x) :
    Fits n a (p.execute n x).1 := (execute_spec p n x hx).2.1

theorem executed_product (p q : Term Γ .num) (x : Val n Γ) (hx : Fits n Γ x) :
    let l := p.execute n x
    let r := q.execute n x
    let z := Gates.schoolbook (word n) (word n) l.1 r.1
    let out := (p.mul q).execute n x
    out.1 = clip n z.1 ∧ z.1 < 2 ^ (2*word n) ∧
      copyPrice n Γ .num + scalarPrice n + z.2 + l.2 + r.2 ≤ out.2 := by
  obtain ⟨he,hb,hc⟩ := schoolbook_allowance (n := n) (x := (p.execute n x).1)
    (y := (q.execute n x).1) Γ (p.executed_fits x hx) (q.executed_fits x hx)
  simp only [execute_eq, eval, bill] at he hb hc ⊢
  exact ⟨congrArg (clip n) he.symm, hb, Nat.add_le_add_right (Nat.add_le_add_right hc _) _⟩

theorem executed_add (p q : Term Γ .num) (x : Val n Γ) (hx : Fits n Γ x) :
    let l := p.execute n x
    let r := q.execute n x
    let z := Gates.ripple (word n) l.1 r.1 false
    let out := (p.add q).execute n x
    out.1 = clip n z.1 ∧ z.1 < 2 ^ (2*word n) ∧
      copyPrice n Γ .num + z.2 + l.2 + r.2 ≤ out.2 := by
  have hp : (p.execute n x).1 ≤ cap n := p.executed_fits x hx
  have hq : (q.execute n x).1 ≤ cap n := q.executed_fits x hx
  have h := Gates.ripple_spec (w := word n) (register_bits hp) (register_bits hq) false
  simp only [execute_eq, eval, bill] at h hp hq ⊢
  simp only [h, Bool.toNat_false, Nat.add_zero]
  have hc := scalar_allowance n Γ .num
  unfold scalarPrice at hc
  exact ⟨trivial, double_word_bits (raw_add_bound hp hq), by omega⟩

theorem executed_lookup (p : Term Γ (.vec s a)) (q : Term Γ .num)
    (x : Val n Γ) (hx : Fits n Γ x) :
    let l := p.execute n x
    let r := q.execute n x
    let z := Gates.scanPacket (m := s.len n) (b := bits n a) (word n)
      (pack n (.vec s a) l.1) r.1 (s.len n) le_rfl
    let out := (p.get q).execute n x
    z.1 = pack n a out.1 ∧ z.2.1 = s.len n ∧
      copyPrice n Γ a + z.2.2 + scalarPrice n + l.2 + r.2 ≤ out.2 := by
  simp only [execute_eq]
  exact p.packed_scan q n x hx

/-- The order-independent bound includes every prefix of the actual scan. -/
theorem executed_partial_sum (p : Term (.prod Γ .num) .num)
    (x : Val n Γ) (hx : Fits n Γ x) (I : Finset (Fin (s.len n))) :
    (∑ i ∈ I, (p.execute n (x,i.val)).1) < 2 ^ (2*word n) := by
  apply double_word_bits
  exact raw_sum_bound I _ fun i =>
    p.executed_fits (x,i.val) ⟨hx, i.isLt.le.trans (s.len_le_cap n)⟩

end NCG.Time.Term
