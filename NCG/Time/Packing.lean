import NCG.Time.Widths
import NCG.Time.Prices

/-!
# Lossless bit representation of values

The static dimensions of records and array entries determine their offsets.
One bit is stored for each Boolean, and one fixed-width binary word for each
number, least significant bit first. The same layout covers the zero-length
arrays that arise when there are no vertices.
-/

namespace NCG.Time

/-- The low w bits of a natural number. -/
def packNat (w a : ℕ) : Fin w → Bool := fun i => a.testBit i.val

def unpackNat : (w : ℕ) → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | w+1, x => 2 * unpackNat w (fun i => x i.succ) + (x 0).toNat

theorem unpackNat_packNat {a w : ℕ} (h : a < 2 ^ w) :
    unpackNat w (packNat w a) = a := by
  induction w generalizing a with
  | zero =>
    rw [pow_zero] at h
    rw [unpackNat]
    omega
  | succ w ih =>
    rw [pow_succ] at h
    have h' : a / 2 < 2 ^ w := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    have bits : (fun i : Fin w => packNat (w+1) a i.succ) = packNat w (a / 2) := by
      exact funext fun i => Nat.testBit_succ a i.val
    have last : (packNat (w+1) a 0).toNat = a % 2 := by
      simp only [packNat, Fin.val_zero, Nat.testBit_zero]
      by_cases eq : a % 2 = 1
      · simp [eq]
      · simp [show a % 2 = 0 by omega]
    rw [unpackNat, bits, ih h', last, Nat.div_add_mod]

/-- Every arithmetic temporary, including intermediate sums and products
before saturation, admits an exact double-word representation. -/
theorem double_word_bits {n a : ℕ} (h : a ≤ cap n ^ 2) : a < 2 ^ (2 * word n) := by
  have hn := intermediate_bits h
  exact hn.trans_le (Nat.pow_le_pow_right (by decide) (by unfold word; omega))

theorem unpackNat_double {n a : ℕ} (h : a ≤ cap n ^ 2) :
    unpackNat (2 * word n) (packNat (2 * word n) a) = a :=
  unpackNat_packNat (double_word_bits h)

/-- Concatenate the fixed-width blocks for the array entries. -/
def blocks {m w : ℕ} (f : Fin m → Fin w → Bool) (i : Fin (m*w)) : Bool :=
  let ij := finProdFinEquiv.symm i
  f ij.1 ij.2

theorem blocks_apply {m w : ℕ} (f : Fin m → Fin w → Bool) (i : Fin m) (j : Fin w) :
    blocks f (finProdFinEquiv (i,j)) = f i j := by
  simp only [blocks, Equiv.symm_apply_apply]

/-- A packet contains exactly the number of bits used in the charge. -/
def pack (n : ℕ) : (t : Ty) → Val n t → Fin (bits n t) → Bool
  | .bit, b => fun _ => b
  | .num, v => packNat (word n) v
  | .prod a b, v => Fin.append (pack n a v.1) (pack n b v.2)
  | .vec _ a, v => blocks (fun i => pack n a (v i))

def unpack (n : ℕ) : (t : Ty) → (Fin (bits n t) → Bool) → Val n t
  | .bit, x => x ⟨0, by rw [bits]; exact Nat.zero_lt_one⟩
  | .num, x => unpackNat (word n) x
  | .prod a b, x =>
    (unpack n a (fun i => x (Fin.castAdd (bits n b) i)),
      unpack n b (fun j => x (Fin.natAdd (bits n a) j)))
  | .vec _ a, x => fun i => unpack n a (fun j => x (finProdFinEquiv (i,j)))

theorem unpack_pack {n : ℕ} {t : Ty} {x : Val n t} (hx : Fits n t x) :
    unpack n t (pack n t x) = x := by
  induction t with
  | bit => rfl
  | num => exact unpackNat_packNat (register_bits hx)
  | prod a b ih₁ ih₂ =>
    rw [pack, unpack]
    simp only [Fin.append_left, Fin.append_right]
    exact Prod.ext (ih₁ hx.1) (ih₂ hx.2)
  | vec s a ih =>
    rw [pack, unpack]
    funext i
    simp only [blocks_apply]
    exact ih (hx i)

theorem pack_injective {n : ℕ} {t : Ty} {x y : Val n t}
    (hx : Fits n t x) (hy : Fits n t y) (h : pack n t x = pack n t y) : x = y := by
  exact (unpack_pack hx).symm.trans ((congrArg (unpack n t) h).trans (unpack_pack hy))

/-- The typed input and output packets are sufficient to realize any term. -/
def Term.packed {Γ a : Ty} (p : Term Γ a) (n : ℕ) (u : Fin (bits n Γ) → Bool) :
    Fin (bits n a) → Bool :=
  pack n a (p.eval n (unpack n Γ u))

theorem Term.packed_correct {Γ a : Ty} (p : Term Γ a) (n : ℕ)
    (x : Val n Γ) (hx : Fits n Γ x) :
    unpack n a (p.packed n (pack n Γ x)) = p.eval n x := by
  rw [packed, unpack_pack hx, unpack_pack (p.fits n x hx)]

end NCG.Time
