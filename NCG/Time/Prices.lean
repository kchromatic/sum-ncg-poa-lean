import NCG.Time.Language

/-!
# Bit costs of the bounded-array machine

A number has (n+3)^5 + 1 bits, including the saturation threshold itself.
All arrays are dense and all products are stored as records. Span lengths
are implicit in the program and n. A flat array with m entries costs m
times the width of one entry.
-/
namespace NCG.Time

def word (n : ℕ) := (n+3)^5 + 1

def bits (n : ℕ) : Ty → ℕ
  | .bit => 1
  | .num => word n
  | .prod a b => bits n a + bits n b
  | .vec s a => s.len n * bits n a

/-- Conservative bit charge for one instruction with input Γ and output a.
It includes moving the operands to the instruction and delivering its answer
to its consumer, including a sequential scan to read an array. The square
allows schoolbook multiplication, comparisons and overflow checks. -/
def fee (n : ℕ) (Γ a : Ty) := 64 * (word n + bits n Γ + bits n a + 1)^2

/-- Exact charge for eager traversal. Each bounded combinator pays once
for setup, once per index for visiting or accumulating, and for all body
calls. Both branches of a conditional are evaluated. -/
def Term.bill {Γ a : Ty} (t : Term Γ a) (n : ℕ) : ℕ :=
  match t with
  | .arg => fee n Γ a
  | .num _ => fee n Γ a
  | .size => fee n Γ a
  | .bool _ => fee n Γ a
  | .pair p q => fee n Γ a + p.bill n + q.bill n
  | .fst p => fee n Γ a + p.bill n
  | .snd p => fee n Γ a + p.bill n
  | .comp p q => fee n Γ a + p.bill n + q.bill n
  | .cond b p q => fee n Γ a + b.bill n + p.bill n + q.bill n
  | .eq p q => fee n Γ a + p.bill n + q.bill n
  | .lt p q => fee n Γ a + p.bill n + q.bill n
  | .le p q => fee n Γ a + p.bill n + q.bill n
  | .and p q => fee n Γ a + p.bill n + q.bill n
  | .or p q => fee n Γ a + p.bill n + q.bill n
  | .not p => fee n Γ a + p.bill n
  | .add p q => fee n Γ a + p.bill n + q.bill n
  | .mul p q => fee n Γ a + p.bill n + q.bill n
  | .sub p q => fee n Γ a + p.bill n + q.bill n
  | .get p q => fee n Γ a + p.bill n + q.bill n
  | .tab s p => fee n Γ a + s.len n * (fee n Γ a + p.bill n)
  | .any s p => fee n Γ a + s.len n * (fee n Γ a + p.bill n)
  | .all s p => fee n Γ a + s.len n * (fee n Γ a + p.bill n)
  | .sum s p => fee n Γ a + s.len n * (fee n Γ a + p.bill n)
  | .max s p => fee n Γ a + s.len n * (fee n Γ a + p.bill n)
  | .first s p => fee n Γ a + s.len n * (fee n Γ a + p.bill n)
  | .loop s p q => fee n Γ a + p.bill n + s.len n * (fee n Γ a + q.bill n)

end NCG.Time
