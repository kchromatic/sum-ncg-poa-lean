import NCG.PayerAlgorithm

/-!
Run the implementation on every simple graph on four labelled vertices.
Small graphs test the combinatorial invariants independently of the size and
overlap hypotheses. There is no equilibrium claim for these graphs.
-/

open Finset NCG.Deterministic
namespace FourVertices

abbrev V := Fin 4

/-- Edge {i,j}, i < j, gets index j(j-1)/2+i. -/
def edgeBit (mask : ℕ) (u v : V) : Bool :=
  let i := min u.val v.val
  let j := max u.val v.val
  decide (i < j) && mask.testBit (j * (j-1) / 2 + i)

def check (mask : ℕ) : Bool :=
  let G := fun u v => edgeBit mask u v = true
  let out := assign G 2
  let S := out.1
  decide (out.2 ≤ 2 * 4^4) &&
    (List.finRange 4).all fun u =>
      let d := (univ.filter (G u)).card
      decide (d ≤ 2 * (S u).card + 1 ∧ 2 * (S u).card ≤ d + 1) &&
        (List.finRange 4).all fun v =>
          decide ((v ∈ S u ∨ u ∈ S v) ↔ G u v) &&
          decide (v ∈ S u → u ∉ S v)

#eval show IO Unit from do
  for mask in List.range 64 do
    unless check mask do throw (IO.userError s!"failed at graph {mask}")
  IO.println "Passed all 64 graphs on four labelled vertices."

end FourVertices
