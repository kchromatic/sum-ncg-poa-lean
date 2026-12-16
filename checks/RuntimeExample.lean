import NCG.Time.Runtime
/-!
Executable sanity tests. They do not enter any proofs. Compare the entire
purchase matrix against the original implementation, using its own distance
algorithm for the diameter. Test every time count, including on disconnected
graphs, and separately exercise the low-level arithmetic.
-/
namespace RuntimeExample
open NCG NCG.Time NCG.Deterministic Finset

def graphOf (mask : ℕ) (u v : Fin 3) : Bool :=
  let i := min u.val v.val
  let j := max u.val v.val
  decide (i < j) && mask.testBit (j * (j-1) / 2 + i)

def agreesWithAssign {n : ℕ} (g : Matrix n Bool) (L : ℕ) (b : Matrix n Bool) : Bool :=
  let old := (assign (rel g) L).1
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j => b i j == decide (j ∈ old i)

#eval show IO Unit from do
  for x in List.range 32 do
    for y in List.range 32 do
      unless Gates.schoolbook 5 5 x y == (x*y,275) do
        throw (IO.userError s!"bad multiplication at {x},{y}")
  IO.println "Passed all 1024 pairs of five-bit factors and their gate counts."
  let mut connected := 0
  for mask in List.range 8 do
    let g := graphOf mask
    let r := buyer.execute 3 g
    unless r.2 == buyer.bill 3 && decide (r.2 ≤ 7678306039040 * 9^11) do
      throw (IO.userError s!"bad charge at graph {mask}")
    let D := distanceTable (rel g)
    let L := univ.sup (fun i => univ.sup (D i))
    if L < 3 then
      connected := connected + 1
      unless agreesWithAssign g L r.1 do throw (IO.userError s!"purchase mismatch at graph {mask}")
  unless connected == 4 do throw (IO.userError s!"unexpected connected count {connected}")
  IO.println "Time checked on all 8 simple graphs of order 3. Purchases match on all 4 connected ones."
  for n in [0,1,2] do
    let g := fun i j : Fin n => decide (i.val+1 = j.val ∨ j.val+1 = i.val)
    let r := buyer.execute n g
    unless r.2 == buyer.bill n do throw (IO.userError s!"bad charge at size {n}")
    if 1 < n then
      unless agreesWithAssign g (n-1) r.1 do throw (IO.userError s!"path mismatch at size {n}")
  IO.println "Boundary cases n=0,1 and the two-vertex path passed."

end RuntimeExample
