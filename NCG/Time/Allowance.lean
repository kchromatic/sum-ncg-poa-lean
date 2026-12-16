import NCG.Time.Packing

/-!
# Instruction allowances

The prices here are conventions of a bit-cost array machine. Reading or
writing a bit costs one, as does each two-input Boolean gate. A fixed wire
permutation, including shifting by one place when a zero wire is available,
has no gate cost. The numbers used as gate counters are meta-level counts.

We spell out the most expensive arithmetic primitive: a schoolbook
multiplier with w rows of w ANDs and 2w ripple-carry stages per row.
The natural numbers in the recurrences represent little-endian bit strings.
Taking the low bit, dropping it, and prepending an output bit describe
wiring. The proof below also checks that no significant bit is lost.
-/

namespace NCG.Time
namespace Gates

private def low (x : ℕ) := x.testBit 0

private theorem low_nat (x : ℕ) : (low x).toNat = x % 2 := by
  by_cases h : x % 2 = 1
  · simp [low, Nat.testBit_zero, h]
  · simp [low, Nat.testBit_zero, show x % 2 = 0 by omega]

/-- Two XORs, two ANDs and one OR. The first XOR feeds two gates. -/
def fullAdder (x y c : Bool) : Bool × Bool :=
  let p := xor x y
  (xor p c, (x && y) || (p && c))

theorem fullAdder_spec (x y c : Bool) :
    (fullAdder x y c).1.toNat + 2 * (fullAdder x y c).2.toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- Ripple-carry addition, keeping the final carry wire. -/
def ripple : ℕ → ℕ → ℕ → Bool → ℕ × ℕ
  | 0, _, _, c => (c.toNat, 0)
  | j+1, x, y, c =>
    let z := fullAdder (low x) (low y) c
    let r := ripple j (x / 2) (y / 2) z.2
    (z.1.toNat + 2*r.1, 5+r.2)

theorem ripple_spec {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (c : Bool) :
    ripple w x y c = (x+y+c.toNat, 5*w) := by
  induction w generalizing x y c with
  | zero =>
    rw [pow_zero] at hx hy
    simp [ripple, show x = 0 by omega, show y = 0 by omega]
  | succ w ih =>
    rw [pow_succ] at hx hy
    have step := fullAdder_spec (low x) (low y) c
    rw [low_nat, low_nat] at step
    rw [ripple]
    simp only [ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hy)]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- One row of partial products. -/
def mask (b : Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | j+1, y =>
    let r := mask b j (y / 2)
    ((b && low y).toNat + 2*r.1, 1+r.2)

theorem mask_spec {w y : ℕ} (hy : y < 2 ^ w) (b : Bool) :
    mask b w y = (b.toNat*y, w) := by
  induction w generalizing y with
  | zero =>
    rw [pow_zero] at hy
    simp [mask, show y = 0 by omega]
  | succ w ih =>
    rw [pow_succ] at hy
    rw [mask]
    simp only [ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hy)]
    cases b <;> simp [low_nat] <;> omega

/-- Add one masked row into the shifted product for the higher bits.
The first argument is the permanent column count. The second counts
the remaining rows. -/
def schoolbook (w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | j+1, x, y =>
    let prev := schoolbook w j (x / 2) y
    let row := mask (low x) w y
    let out := ripple (2*w) (2*prev.1) row.1 false
    (out.1, prev.2 + row.2 + out.2)

private theorem partial_product {w j x y : ℕ} (hj : j ≤ w)
    (hx : x < 2 ^ j) (hy : y < 2 ^ w) :
    schoolbook w j x y = (x*y, 11*w*j) := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [schoolbook, show x = 0 by omega]
  | succ j ih =>
    have hxy : x*y < 2^(2*w) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt
        (hx.trans_le (Nat.pow_le_pow_right (by decide) hj)) hy
    have hprev : 2*(x/2*y) < 2^(2*w) := by
      rw [← Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right y (by omega)) hxy
    have hrow : (low x).toNat*y < 2^(2*w) := by
      have h := hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 2*w))
      cases low x <;> simp
      omega
    rw [pow_succ] at hx
    have hh := ih (by omega) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hx)
    rw [schoolbook]
    simp only [hh, mask_spec hy, ripple_spec hprev hrow, Bool.toNat_false, Nat.add_zero]
    apply Prod.ext
    · dsimp only
      rw [low_nat, ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
    · dsimp only
      rw [Nat.mul_succ]
      omega

/-- Correctness and cost of the same multiplication. -/
theorem schoolbook_spec {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    schoolbook w w x y = (x*y, 11*w^2) := by
  rw [partial_product le_rfl hx hy, sq, Nat.mul_assoc]

end Gates

/-- Both iteration domains can be scanned with a word-sized counter. -/
theorem Span.len_le_word (s : Span) (n : ℕ) : s.len n ≤ word n := by
  apply le_trans _ (Nat.le_succ _)
  cases s with
  | v =>
    calc
      n ≤ (n + 3)^1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  | e =>
    calc
      n*n ≤ (n + 3)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- Read and write every bit of both records once. -/
def copyPrice (n : ℕ) (Γ a : Ty) := 2 * (bits n Γ + bits n a)

/-- Per entry allow a five-gate ripple step per index bit, an equality
test (XOR and OR), and a spare gate per index bit. For each data bit we
allow a read, a masked OR into the result, and a read and write of the
accumulator. Include two control gates per entry. -/
def scanPrice (n : ℕ) (s : Span) (a : Ty) :=
  s.len n * (8 * word n + 5 * bits n a + 2)

/-- A scalar operation or one reduction visit. Allow two double-width
ripple passes (arithmetic and comparison), one double-width selector,
and ten bit transfers per word bit. Four extra units cover Boolean control.
The quadratic multiplier is charged separately. -/
def scalarPrice (n : ℕ) := 36 * word n + 4

/-- All four allowances fit *together*. The inequality also applies to a
vector read when the array was produced by a subprogram, so its width may
exceed the width of the instruction's input context. -/
theorem fee_covers (n : ℕ) (Γ a : Ty) (s : Span) :
    copyPrice n Γ a + scanPrice n s a + scalarPrice n + 11 * word n ^ 2 ≤ fee n Γ a := by
  let d := word n + bits n Γ + bits n a + 1
  have hw : word n ≤ d := by unfold d; omega
  have hscan : scanPrice n s a ≤ 8*d^2 := by
    calc
      _ ≤ d * (8*d) := Nat.mul_le_mul ((s.len_le_word n).trans hw) (by unfold d; omega)
      _ = 8*d^2 := by rw [sq, Nat.mul_left_comm d 8]
  have hcopy : copyPrice n Γ a + scalarPrice n ≤ 36*d^2 := by
    calc
      _ ≤ 36*d := by unfold copyPrice scalarPrice d; omega
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        simpa only [pow_one] using Nat.pow_le_pow_right
          (show 0 < d by unfold d; omega) (by decide : 1 ≤ 2)
  have hsquare := Nat.pow_le_pow_left hw 2
  change _ ≤ 64*d^2
  omega

/-- The gate implementation of the arithmetic product returns the correct
double-width temporary, and the total allowance also pays for clipping. -/
theorem schoolbook_allowance {n x y : ℕ} (Γ : Ty) (hx : x ≤ cap n) (hy : y ≤ cap n) :
    let r := Gates.schoolbook (word n) (word n) x y
    r.1 = x*y ∧ r.1 < 2 ^ (2*word n) ∧
    copyPrice n Γ .num + scalarPrice n + r.2 ≤ fee n Γ .num := by
  rw [Gates.schoolbook_spec (w := word n) (register_bits hx) (register_bits hy)]
  refine ⟨rfl, double_word_bits (raw_mul_bound hx hy), ?_⟩
  have h := fee_covers n Γ .num .v
  dsimp only
  omega

/-- Full sequential access, including the movement of both records. -/
theorem scan_allowance (n : ℕ) (Γ a : Ty) (s : Span) :
    copyPrice n Γ a + scanPrice n s a ≤ fee n Γ a := by
  have h := fee_covers n Γ a s
  omega

theorem scalar_allowance (n : ℕ) (Γ a : Ty) :
    copyPrice n Γ a + scalarPrice n ≤ fee n Γ a := by
  have h := fee_covers n Γ a .v
  omega

theorem Term.copy_le_bill {Γ a : Ty} (p : Term Γ a) (n : ℕ) :
    copyPrice n Γ a ≤ p.bill n := by
  have h := scalar_allowance n Γ a
  cases p <;> rw [bill] <;> omega

/-- Even if the discarded component is large, the product-producing
child's fee pays for a full read of it. The outer fee pays for copying
the selected component. -/
theorem projection_allowance {Γ a b : Ty} (p : Term Γ (.prod a b)) (n : ℕ) :
    (bits n (.prod a b) + copyPrice n Γ a ≤ p.fst.bill n) ∧
    (bits n (.prod a b) + copyPrice n Γ b ≤ p.snd.bill n) := by
  have h := p.copy_le_bill n
  unfold copyPrice at h
  have ha := scalar_allowance n Γ a
  have hb := scalar_allowance n Γ b
  rw [Term.bill, Term.bill]
  omega

/-- Each combinator uses this same allowance per reduction step. This
covers a complete scan of the tabulated values with a scalar update at
every index, in addition to the work of producing the values. -/
theorem reduction_allowance (n : ℕ) (Γ a : Ty) (s : Span) (body : ℕ) :
    copyPrice n Γ a + s.len n * (copyPrice n Γ a + scalarPrice n + body) ≤
      fee n Γ a + s.len n * (fee n Γ a + body) := by
  have h := scalar_allowance n Γ a
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))

end NCG.Time
