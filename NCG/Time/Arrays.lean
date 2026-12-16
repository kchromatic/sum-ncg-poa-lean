import NCG.Time.Language

/-!
# Materialized array sweeps

The evaluator uses the pairs returned by a body both for the resulting
values and to sum the costs. Build a single vector of these pairs first.
In particular, reading a value does not rerun its generating program.
-/

namespace NCG.Time

variable {m : ℕ} {A : Type}

/-- A separate compiler boundary returning data, not a partially applied
indexing function. -/
@[noinline] private def buildVector (f : Fin m → A) : Vector A m :=
  Vector.ofFn f

/-- Capturing the completed vector in a closure gives subsequent reads
the same extensional type as the semantic array. Macro inlining expands
the let at the call site before eta expansion can put it inside the read. -/
@[macro_inline] def materialize (f : Fin m → A) : Fin m → A :=
  let v := buildVector f
  fun i => v[i.val]

theorem materialize_eq (f : Fin m → A) : materialize f = f := by
  funext i
  simp [materialize, buildVector]

/-- Force the table once, then use its first projection as a vector and
sum its second projection. The product return type fixes the evaluation
boundary before the vector can be queried. -/
@[noinline] def sweep (f : Fin m → A × ℕ) : (Fin m → A) × ℕ :=
  let v := buildVector f
  (fun i => v[i.val].1, ∑ i : Fin m, v[i.val].2)

theorem sweep_val (f : Fin m → A × ℕ) :
    (sweep f).1 = (fun i => (f i).1) := by
  funext i
  simp [sweep, buildVector]

theorem sweep_cost (f : Fin m → A × ℕ) :
    (sweep f).2 = ∑ i, (f i).2 := by
  simp [sweep, buildVector]

end NCG.Time
