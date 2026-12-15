import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Game definitions. The finite cost formulas are used only on connected graphs. -/
namespace NCG
noncomputable section
open Finset
open scoped Classical
variable {V : Type}

def steps (R : V → V → Prop) : ℕ → V → V → Prop
 | 0, x, y => x = y
 | n+1, x, y => ∃ z, R x z ∧ steps R n z y

def conn (G : V → V → Prop) : Prop := ∀ x y, ∃ n, steps G n x y

def dist (G : V → V → Prop) (x y : V) : ℕ :=
  if h : ∃ n, steps G n x y then Nat.find h else 0

theorem dist_steps {G : V → V → Prop} (hc : conn G) (x y : V) :
    steps G (dist G x y) x y := by
  rw [dist, dif_pos (hc x y)]
  exact Nat.find_spec (hc x y)

theorem dist_le {G : V → V → Prop} {n : ℕ} {x y : V} (h : steps G n x y) :
    dist G x y ≤ n := by
  have he : ∃ m, steps G m x y := ⟨_, h⟩
  rw [dist, dif_pos he]
  exact Nat.find_min' he h

@[simp] theorem dist_self (G : V → V → Prop) (x : V) : dist G x x = 0 :=
  Nat.eq_zero_of_le_zero (dist_le (by rw [steps]))

def eraseLoops (R : V → V → Prop) (x y : V) : Prop := R x y ∧ x ≠ y
def graph (S : V → Finset V) (x y : V) : Prop := y ∈ S x ∨ x ∈ S y
def valid (S : V → Finset V) : Prop := ∀ x, x ∉ S x

def swap (G : V → V → Prop) (u v z : V) (a b : V) : Prop :=
  (G a b ∧ ¬(a = u ∧ b = v) ∧ ¬(a = v ∧ b = u)) ∨
    (a = u ∧ b = z) ∨ (a = z ∧ b = u)

def delete (G : V → V → Prop) (u v : V) (a b : V) : Prop :=
  G a b ∧ ¬(a = u ∧ b = v) ∧ ¬(a = v ∧ b = u)

variable [Fintype V]

def nbr (G : V → V → Prop) (x : V) : Finset V := univ.filter (G x)
def ball (G : V → V → Prop) (L : ℕ) (z : V) : Finset V :=
  univ.filter (fun x => dist G z x < L)
def priv (G : V → V → Prop) (L : ℕ) (u v : V) : Finset V :=
  univ.filter (fun x => dist G u x = L ∧ ∀ z, G u z → dist G z x < L → z = v)

def sigma (G : V → V → Prop) (u : V) : ℝ := ∑ x, (dist G u x : ℝ)
def cost (S : V → Finset V) (α : ℝ) (u : V) : ℝ :=
  α * (S u).card + sigma (graph S) u
def social (S : V → Finset V) (α : ℝ) : ℝ := ∑ u, cost S α u

/-- A disconnected deviation has infinite cost, hence is automatically strictly worse. -/
def strictNE (S : V → Finset V) (α : ℝ) : Prop :=
  valid S ∧ conn (graph S) ∧ ∀ u (T : Finset V), u ∉ T → T ≠ S u →
    conn (graph (Function.update S u T)) →
    cost S α u < cost (Function.update S u T) α u

def strictSwap (G : V → V → Prop) : Prop :=
  conn G ∧ ∀ u v, G u v →
    (conn (delete G u v) → sigma G u < sigma (delete G u v) u) ∧
    ∀ z, z ≠ u → z ≠ v → ¬G u z → conn (swap G u v z) →
      sigma G u < sigma (swap G u v z) u

