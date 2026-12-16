import NCG.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# A uniform language of finite arrays and bounded loops

A program is a fixed syntax tree, independent of the number of vertices.
The input is data, never a procedure. Indices are natural numbers and the two
iteration domains are vertices and ordered pairs. Array reads out of bounds
return zero. Addition, multiplication and summation saturate above a fixed
word capacity. Separate correctness proofs show that the computed purchases
agree exactly with the unbounded-integer algorithm.
-/

namespace NCG.Time
open Finset

inductive Span where
  | v
  | e

abbrev Span.len : Span → ℕ → ℕ
  | .v, n => n
  | .e, n => n*n

inductive Ty where
  | bit
  | num
  | prod (a b : Ty)
  | vec (s : Span) (a : Ty)

abbrev Val (n : ℕ) : Ty → Type
  | .bit => Bool
  | .num => ℕ
  | .prod a b => Val n a × Val n b
  | .vec s a => Fin (s.len n) → Val n a

def zero (n : ℕ) : (t : Ty) → Val n t
  | .bit => false
  | .num => 0
  | .prod a b => (zero n a, zero n b)
  | .vec _ a => fun _ => zero n a

abbrev Mat (a : Ty) : Ty := .vec .v (.vec .v a)
abbrev BM := Mat .bit
abbrev NM := Mat .num
abbrev Pieces := Ty.vec .e BM
abbrev Bits := Ty.vec .e .bit
abbrev Matrix (n : ℕ) (A : Type) := Fin n → Fin n → A

def rel {n : ℕ} (g : Matrix n Bool) (u v : Fin n) : Prop := g u v = true
instance relDecidable {n : ℕ} (g : Matrix n Bool) : DecidableRel (rel g) :=
  fun u v => inferInstanceAs (Decidable (g u v = true))

def cap (n : ℕ) := 2 ^ ((n+3)^5)
def clip (n x : ℕ) := min x (cap n)

theorem small_le_cap (n : ℕ) : (n+3)^5 ≤ cap n :=
  (Nat.lt_two_pow_self).le

theorem clip_eq {n a : ℕ} (h : a ≤ cap n) : clip n a = a := min_eq_left h

def iter {A : Type} (f : ℕ → A → A) (a : A) : ℕ → A
  | 0 => a
  | i+1 => f i (iter f a i)

inductive Term : Ty → Ty → Type where
  | arg {Γ} : Term Γ Γ
  | num {Γ} (k : ℕ) : Term Γ .num
  | size {Γ} : Term Γ .num
  | bool {Γ} (b : Bool) : Term Γ .bit
  | pair {Γ a b} (x : Term Γ a) (y : Term Γ b) : Term Γ (.prod a b)
  | fst {Γ a b} (p : Term Γ (.prod a b)) : Term Γ a
  | snd {Γ a b} (p : Term Γ (.prod a b)) : Term Γ b
  | comp {Γ Δ a} (p : Term Δ a) (q : Term Γ Δ) : Term Γ a
  | cond {Γ a} (b : Term Γ .bit) (t e : Term Γ a) : Term Γ a
  | eq {Γ} (x y : Term Γ .num) : Term Γ .bit
  | lt {Γ} (x y : Term Γ .num) : Term Γ .bit
  | le {Γ} (x y : Term Γ .num) : Term Γ .bit
  | and {Γ} (x y : Term Γ .bit) : Term Γ .bit
  | or {Γ} (x y : Term Γ .bit) : Term Γ .bit
  | not {Γ} (x : Term Γ .bit) : Term Γ .bit
  | add {Γ} (x y : Term Γ .num) : Term Γ .num
  | mul {Γ} (x y : Term Γ .num) : Term Γ .num
  | sub {Γ} (x y : Term Γ .num) : Term Γ .num
  | get {Γ s a} (x : Term Γ (.vec s a)) (i : Term Γ .num) : Term Γ a
  | tab {Γ a} (s : Span) (body : Term (.prod Γ .num) a) : Term Γ (.vec s a)
  | any {Γ} (s : Span) (body : Term (.prod Γ .num) .bit) : Term Γ .bit
  | all {Γ} (s : Span) (body : Term (.prod Γ .num) .bit) : Term Γ .bit
  | sum {Γ} (s : Span) (body : Term (.prod Γ .num) .num) : Term Γ .num
  | max {Γ} (s : Span) (body : Term (.prod Γ .num) .num) : Term Γ .num
  | first {Γ} (s : Span) (body : Term (.prod Γ .num) .bit) : Term Γ .num
  | loop {Γ a} (s : Span) (init : Term Γ a)
      (step : Term (.prod Γ (.prod .num a)) a) : Term Γ a

namespace Term

variable {Γ Δ a b : Ty}

def up {B : Ty} (p : Term Γ a) : Term (.prod Γ B) a := p.comp (.fst .arg)
def ix : Term (.prod Γ .num) .num := .snd .arg
def at2 (g : Term Γ (Mat a)) (i j : Term Γ .num) := (g.get i).get j

def eval : {Γ a : Ty} → Term Γ a → (n : ℕ) → Val n Γ → Val n a
  | _, _, .arg, _, x => x
  | _, _, .num k, _, _ => min k 10
  | _, _, .size, n, _ => n
  | _, _, .bool b, _, _ => b
  | _, _, .pair p q, n, x => (eval p n x, eval q n x)
  | _, _, .fst p, n, x => (eval p n x).1
  | _, _, .snd p, n, x => (eval p n x).2
  | _, _, .comp p q, n, x => eval p n (eval q n x)
  | _, _, .cond b t e, n, x => if eval b n x = true then eval t n x else eval e n x
  | _, _, .eq p q, n, x => decide (eval p n x = eval q n x)
  | _, _, .lt p q, n, x => decide ((eval p n x : ℕ) < eval q n x)
  | _, _, .le p q, n, x => decide ((eval p n x : ℕ) ≤ eval q n x)
  | _, _, .and p q, n, x => eval p n x && eval q n x
  | _, _, .or p q, n, x => eval p n x || eval q n x
  | _, _, .not p, n, x => !(eval p n x)
  | _, _, .add p q, n, x => clip n (eval p n x + eval q n x)
  | _, _, .mul p q, n, x => clip n (eval p n x * eval q n x)
  | _, _, .sub p q, n, x => (eval p n x : ℕ) - eval q n x
  | _, _, @get _ s a p q, n, x =>
    if h : (eval q n x : ℕ) < s.len n then (eval p n x) ⟨_,h⟩ else zero n a
  | _, _, .tab _ p, n, x => fun i => eval p n (x,i.val)
  | _, _, .any s p, n, x => decide (∃ i : Fin (s.len n), eval p n (x,i.val) = true)
  | _, _, .all s p, n, x => decide (∀ i : Fin (s.len n), eval p n (x,i.val) = true)
  | _, _, .sum s p, n, x => clip n (∑ i : Fin (s.len n), (eval p n (x,i.val) : ℕ))
  | _, _, .max s p, n, x => univ.sup (fun i : Fin (s.len n) => (eval p n (x,i.val) : ℕ))
  | _, _, .first s p, n, x =>
    let q := univ.filter (fun i : Fin (s.len n) => eval p n (x,i.val) = true)
    if h : q.Nonempty then (q.min' h).val else s.len n
  | _, _, .loop s init step, n, x =>
    iter (fun i a => eval step n (x,i,a)) (eval init n x) (s.len n)
end Term
end NCG.Time
