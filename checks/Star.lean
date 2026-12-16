import NCG.Time.Runtime
/-!
Optional slower execution test of the bit-cost program. The labelled
four-vertex star has two pieces. At least one of the forward directions
is rejected. Compare every purchase and check this branch was reached.
The star is only a test of code, outside the geometric hypotheses.
-/
namespace RuntimeStar
open NCG NCG.Time NCG.Deterministic
def g (u v : Fin 4) : Bool := decide (u = 0 ∧ v ≠ 0 ∨ v = 0 ∧ u ≠ 0)
#eval show IO Unit from do
  let pieces := Budget.pieceTable Budget.findPiece (rel g)
  let r := buyer.execute 4 g
  let S := (assign (rel g) 2).1
  unless pieces.1 == 2 && r.2 == buyer.bill 4 &&
      decide (r.2 ≤ 7678306039040 * 16^11) do throw (IO.userError "bad shape or charge")
  let mut reversed := false
  for i in List.finRange 4 do
    for j in List.finRange 4 do
      unless r.1 i j == decide (j ∈ S i) do throw (IO.userError "purchase mismatch")
      if r.1 i j && (List.finRange pieces.1).any (fun k => decide (i ∈ pieces.2 k j true)) then
        reversed := true
  unless reversed do throw (IO.userError "expected a reversed piece")
  IO.println s!"Four-vertex star passed. Two pieces, a reversal, all purchases agree. Charge {r.2}."
end RuntimeStar
