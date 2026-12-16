import NCG.Time.Allowance

/-!
# Sequential array lookup

The scan visits every entry in order. The index being sought is used only
for equality tests. Each step takes the next entry and the old accumulator
as its two data inputs. The second component counts visits, including the
visits after a match. An empty array requires no visits.
-/

namespace NCG.Time

private def selectEntry {A : Type} (hit : Bool) (entry acc : A) :=
  if hit then entry else acc

private def scanPrefix {m : ℕ} {A : Type} (z : A) (f : Fin m → A) (i : ℕ) :
    (l : ℕ) → l ≤ m → A × ℕ
  | 0, _ => (z, 0)
  | j+1, h =>
    let p := scanPrefix z f i j (Nat.le_of_succ_le h)
    (selectEntry (decide (i = j)) (f ⟨j,h⟩) p.1, p.2 + 1)

def scanGet {m : ℕ} {A : Type} (z : A) (f : Fin m → A) (i : ℕ) : A × ℕ :=
  scanPrefix z f i m le_rfl

private theorem scanPrefix_eq {m : ℕ} {A : Type} (z : A) (f : Fin m → A)
    (i l : ℕ) (hl : l ≤ m) :
    scanPrefix z f i l hl = ((if h : i < l then f ⟨i,h.trans_le hl⟩ else z), l) := by
  induction l with
  | zero => simp [scanPrefix]
  | succ j ih =>
    rw [scanPrefix]
    simp only [ih, selectEntry, decide_eq_true_eq]
    by_cases h : i = j
    · subst i
      simp
    · by_cases e : i < j
      · simp only [if_neg h, dif_pos e, dif_pos (show i < j+1 by omega)]
      · simp only [if_neg h, dif_neg e, dif_neg (show ¬i < j+1 by omega)]

/-- The scan returns the specified default out of range and always costs
exactly one visit per array entry. -/
theorem scanGet_eq {m : ℕ} {A : Type} (z : A) (f : Fin m → A) (i : ℕ) :
    scanGet z f i = ((if h : i < m then f ⟨i,h⟩ else z), m) :=
  scanPrefix_eq z f i m le_rfl

/-- A scan of the already evaluated array implements the lookup instruction.
The charge includes the work of producing the two operands. -/
theorem Term.scanGet_spec {Γ a : Ty} {s : Span} (p : Term Γ (.vec s a)) (q : Term Γ .num)
    (n : ℕ) (x : Val n Γ) :
    let r := scanGet (zero n a) (p.eval n x) (q.eval n x)
    r.1 = (p.get q).eval n x ∧ r.2 = s.len n ∧
    copyPrice n Γ a + r.2 * (8 * word n + 5 * bits n a + 2) + p.bill n + q.bill n ≤
      (p.get q).bill n := by
  rw [scanGet_eq, eval, bill]
  exact ⟨rfl, rfl, Nat.add_le_add_right (Nat.add_le_add_right (scan_allowance n Γ a s) _) _⟩

private theorem pack_zero (n : ℕ) (a : Ty) : pack n a (zero n a) = fun _ => false := by
  induction a with
  | bit => rfl
  | num => exact funext fun _ => Nat.zero_testBit _
  | prod a b ih₁ ih₂ =>
    rw [zero, pack]
    simp only [ih₁, ih₂]
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i
  | vec _ _ ih =>
    rw [zero, pack]
    simp only [ih]
    rfl

namespace Gates

/-- XNOR on each pair of input wires and AND into the equality flag. -/
def wordEq : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _ => (true, 0)
  | j+1, x, y =>
    let r := wordEq j (x/2) (y/2)
    ((x.testBit 0 == y.testBit 0) && r.1, 2+r.2)

theorem wordEq_spec {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    wordEq w x y = (decide (x = y), 2*w) := by
  induction w generalizing x y with
  | zero =>
    rw [pow_zero] at hx hy
    simp [wordEq, show x = 0 by omega, show y = 0 by omega]
  | succ w ih =>
    rw [pow_succ] at hx hy
    rw [wordEq]
    simp only [ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hy)]
    apply Prod.ext
    · apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, beq_iff_eq, Bool.eq_iff_iff]
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      omega
    · dsimp only
      omega

/-- The scan in the bit model, on the concatenated input packet. Each
visit increments the index via the adder and compares the old index with
the query. The data path reads one entry bit and one accumulator bit,
applies AND then OR, and writes one bit. This costs five units per bit.
The result holds the packet, the current counter and the cumulative cost. -/
def scanPacket {m b : ℕ} (w : ℕ) (u : Fin (m*b) → Bool) (i : ℕ) :
    (l : ℕ) → l ≤ m → (Fin b → Bool) × ℕ × ℕ
  | 0, _ => (fun _ => false, 0, 0)
  | j+1, h =>
    let r := scanPacket w u i j (Nat.le_of_succ_le h)
    let hit := wordEq w i r.2.1
    let next := ripple w r.2.1 0 true
    (fun k => r.1 k || (hit.1 && u (finProdFinEquiv (⟨j,h⟩,k))),
      next.1, r.2.2 + hit.2 + next.2 + 5*b)

/-- After the first l entries, a hit leaves precisely the desired packet.
Before a hit the accumulator is zero, so a masked OR suffices. -/
theorem scanPacket_spec {m b w i : ℕ} (hm : m < 2 ^ w) (hi : i < 2 ^ w)
    (u : Fin (m*b) → Bool) (l : ℕ) (hl : l ≤ m) :
    scanPacket w u i l hl =
      ((if h : i < l then fun k => u (finProdFinEquiv (⟨i,h.trans_le hl⟩,k))
        else fun _ => false), l, l * (7*w + 5*b)) := by
  induction l with
  | zero => simp [scanPacket]
  | succ j ih =>
    have hj : j < 2 ^ w := Nat.lt_trans hl hm
    rw [scanPacket]
    simp only [ih, wordEq_spec hi hj, ripple_spec hj (Nat.two_pow_pos w), Bool.toNat_true,
      Nat.add_zero]
    apply Prod.ext
    · dsimp only
      by_cases h : i = j
      · subst i
        simp
      · by_cases e : i < j
        · simp [h, e, show i < j+1 by omega]
        · simp [h, e, show ¬i < j+1 by omega]
    · refine Prod.ext rfl ?_
      dsimp only
      rw [Nat.succ_mul j]
      omega

end Gates

/-- On the exact layout used by the machine, the bit scan returns the same
packet as the typed scan. Initialization and delivery are charged separately
by the record-copy and scalar allowances. -/
theorem packed_scan_spec (n : ℕ) (s : Span) (a : Ty) (v : Val n (.vec s a))
    {i : ℕ} (hi : i ≤ cap n) :
    let r := Gates.scanPacket (m := s.len n) (b := bits n a) (word n)
      (pack n (.vec s a) v) i (s.len n) le_rfl
    r.1 = pack n a (scanGet (zero n a) v i).1 ∧ r.2.1 = s.len n ∧
      r.2.2 ≤ scanPrice n s a := by
  rw [Gates.scanPacket_spec (w := word n) (b := bits n a)
    (register_bits (s.len_le_cap n)) (register_bits hi), scanGet_eq]
  refine ⟨?_, rfl, ?_⟩
  · dsimp only
    split
    · exact funext fun _ => blocks_apply _ _ _
    · exact (pack_zero n a).symm
  · exact Nat.mul_le_mul_left (s.len n) (by omega)

/-- End-to-end lookup, from the operand packets to the exact result
packet, including the two operand bills and the setup allowances. -/
theorem Term.packed_scan {Γ a : Ty} {s : Span} (p : Term Γ (.vec s a)) (q : Term Γ .num)
    (n : ℕ) (x : Val n Γ) (hx : Fits n Γ x) :
    let r := Gates.scanPacket (m := s.len n) (b := bits n a) (word n)
      (pack n (.vec s a) (p.eval n x)) (q.eval n x) (s.len n) le_rfl
    r.1 = pack n a ((p.get q).eval n x) ∧ r.2.1 = s.len n ∧
    copyPrice n Γ a + r.2.2 + scalarPrice n + p.bill n + q.bill n ≤ (p.get q).bill n := by
  obtain ⟨hout,hcount,hcost⟩ := packed_scan_spec n s a (p.eval n x) (i := q.eval n x) (q.fits n x hx)
  refine ⟨hout.trans (congrArg (pack n a) (p.scanGet_spec q n x).1), hcount, ?_⟩
  rw [bill]
  have h := fee_covers n Γ a s
  omega

end NCG.Time
