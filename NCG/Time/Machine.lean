import NCG.Time.Lookup
import NCG.Time.Scans
import NCG.Time.Arrays

/-!
# Eager execution with an explicit cost semantics

The second component is a mathematical counter for the work of the
first, not a register read by the program. A sweep evaluates the body at
each index and stores the resulting array before proceeding. A loop
threads a *value* through successive steps. It never calls its prefix
again as a subroutine when accessing a register.
-/

namespace NCG.Time
open Finset

/-- State and accounting for one pass through a bounded loop. -/
def runLoop {A : Type} (step : ℕ → A → A × ℕ) (init : A × ℕ) (visit : ℕ) :
    ℕ → A × ℕ
  | 0 => init
  | i+1 =>
    let state := runLoop step init visit i
    let out := step i state.1
    (out.1, state.2 + (visit + out.2))

theorem runLoop_spec {A : Type} (step : ℕ → A → A × ℕ) (init : A × ℕ)
    (visit : ℕ) (f : ℕ → A → A) (w : ℕ)
    (h : ∀ i y, step i y = (f i y, w)) (m : ℕ) :
    runLoop step init visit m = (iter f init.1 m, init.2 + m * (visit + w)) := by
  induction m with
  | zero => simp [runLoop, iter]
  | succ i ih => simp only [runLoop, ih, h, iter, Nat.succ_mul, Nat.add_assoc]

/-- Evaluate each index exactly once, then consume the materialized array.
The cost of reduction is one visit per entry plus the initial instruction. -/
def reduce {A B : Type} (m : ℕ) (c : ℕ) (f : Fin m → A × ℕ)
    (read : (Fin m → A) → B × ℕ) : B × ℕ :=
  let v := sweep f
  let r := read v.1
  (r.1, c + (r.2*c + v.2))

theorem reduce_spec {A B : Type} (m c : ℕ) (f : Fin m → A × ℕ)
    (read : (Fin m → A) → B × ℕ) (g : Fin m → A) (w : ℕ) {y : B}
    (h : ∀ i, f i = (g i,w)) (hs : read g = (y, m)) :
    reduce m c f read = (y, c + m*(c + w)) := by
  simp only [reduce, sweep_val, sweep_cost, h, hs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.mul_add]

/-- Cover the actual number of scan visits even for an invalid index. -/
def lookupCharge (n : ℕ) (Γ a : Ty) (visits : ℕ) :=
  max (fee n Γ a) (copyPrice n Γ a + visits * (8 * word n + 5 * bits n a + 2))

theorem lookupCharge_eq (n : ℕ) (Γ a : Ty) (s : Span) :
    lookupCharge n Γ a (s.len n) = fee n Γ a :=
  max_eq_left (scan_allowance n Γ a s)

namespace Term

/-- Instruction semantics. The only possible reductions are the six
built into the language. There is no constructor for invoking Lean code. -/
def execute {Γ a : Ty} (p : Term Γ a) (n : ℕ) (x : Val n Γ) : Val n a × ℕ :=
  let c := fee n Γ a
  match p with
  | .arg => (x,c)
  | .num k => (min k 10,c)
  | .size => (n,c)
  | .bool b => (b,c)
  | .pair p q =>
    let u := p.execute n x
    let v := q.execute n x
    ((u.1,v.1), c + u.2 + v.2)
  | .fst p =>
    let u := p.execute n x
    (u.1.1,c + u.2)
  | .snd p =>
    let u := p.execute n x
    (u.1.2,c + u.2)
  | .comp p q =>
    let v := q.execute n x
    let u := p.execute n v.1
    (u.1,c + u.2 + v.2)
  | .cond b p q =>
    let z := b.execute n x
    let u := p.execute n x
    let v := q.execute n x
    (if z.1 = true then u.1 else v.1,c + z.2 + u.2 + v.2)
  | .eq p q =>
    let u := p.execute n x
    let v := q.execute n x
    (decide (u.1 = v.1),c + u.2 + v.2)
  | .lt p q =>
    let u := p.execute n x
    let v := q.execute n x
    (decide (u.1 < v.1),c + u.2 + v.2)
  | .le p q =>
    let u := p.execute n x
    let v := q.execute n x
    (decide (u.1 ≤ v.1),c + u.2 + v.2)
  | .and p q =>
    let u := p.execute n x
    let v := q.execute n x
    (u.1 && v.1,c + u.2 + v.2)
  | .or p q =>
    let u := p.execute n x
    let v := q.execute n x
    (u.1 || v.1,c + u.2 + v.2)
  | .not p =>
    let u := p.execute n x
    (!u.1,c + u.2)
  | .add p q =>
    let u := p.execute n x
    let v := q.execute n x
    (clip n (u.1+v.1),c + u.2 + v.2)
  | .mul p q =>
    let u := p.execute n x
    let v := q.execute n x
    (clip n (u.1*v.1),c + u.2 + v.2)
  | .sub p q =>
    let u := p.execute n x
    let v := q.execute n x
    (u.1-v.1,c + u.2 + v.2)
  | @get _ _ a p q =>
    let u := p.execute n x
    let v := q.execute n x
    let r := scanGet (zero n a) u.1 v.1
    (r.1, lookupCharge n Γ a r.2 + u.2 + v.2)
  | .tab s p => reduce (s.len n) c (fun i => p.execute n (x,i.val)) (fun t => (t,s.len n))
  | .any s p => reduce (s.len n) c (fun i => p.execute n (x,i.val)) scanAny
  | .all s p => reduce (s.len n) c (fun i => p.execute n (x,i.val)) scanAll
  | .sum s p => reduce (s.len n) c (fun i => p.execute n (x,i.val))
      (fun t => let r := scanSum t; (clip n r.1, r.2))
  | .max s p => reduce (s.len n) c (fun i => p.execute n (x,i.val)) scanMax
  | .first s p => reduce (s.len n) c (fun i => p.execute n (x,i.val)) scanFirst
  | .loop s init step =>
    let u := init.execute n x
    runLoop (fun i y => step.execute n (x,i,y)) (u.1,c + u.2) c (s.len n)

end Term
end NCG.Time
