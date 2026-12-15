import NCG
import DegreeDiameter

/-! Independent diagnostic file. Nothing in the proofs imports this module.
A missing headline declaration or any unexpected axiom makes this check fail.
We visit every declaration in the two local module trees, including private
lemmas, definitions and compiler-generated declarations. -/

#print axioms NCG.Statement.finite
#print axioms NCG.Statement.unbounded
#print axioms NCG.Statement.fixedPrice
#print axioms NCG.Statement.nonvacuous
#print axioms NCG.Statement.maximum
#print axioms NCG.Fold.covering
#print axioms NCG.Steering.one_step
#print axioms NCG.Steering.nested
#print axioms NCG.Steering.toward
#print axioms NCG.Steering.away
#print axioms NCG.Steering.joint_choice
#print axioms NCG.Paper.numberOfFlags
#print axioms NCG.Paper.flags
#print axioms NCG.Paper.finite
#print axioms NCG.Paper.sequence
#print axioms NCG.Paper.unbounded
#print axioms NCG.Paper.fixedPrice
#print axioms NCG.Paper.fixedPriceStrict
#print axioms NCG.Paper.growth
#print axioms NCG.Paper.extensions
#print axioms NCG.Budget.Penalty.transfer_strict
#print axioms NCG.Budget.Penalty.uniform
#print axioms NCG.Paper.positiveBudgetFlags
#print axioms NCG.Paper.positiveBudgets
#print axioms NCG.overlap
#print axioms NCG.geometry_exists
#print axioms NCG.Transfer.firstStepsAndBalls
#print axioms NCG.sufficient
#print axioms NCG.starOptimal
#print axioms NCG.centerStar_strict
#print axioms NCG.MathlibGame.strictNE_iff
#print axioms NCG.MathlibGame.poa_eq
#print axioms NCG.PoA_attained
#print axioms NCG.copying_gain
#print axioms NCG.balancedPayerProfile

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut theoremCount : Nat := 0
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`NCG).isPrefixOf m || (`DegreeDiameter).isPrefixOf m do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for c in data.constNames do
      let some info := env.find? c | throwError "could not find imported declaration {c}"
      if info.isAxiom then throwError "local axiom {c}"
      if info.isUnsafe then throwError "unsafe declaration {c}"
      let axs ← collectAxioms c
      for a in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected axiom {a} in {c}"
      count := count + 1
      if info.isTheorem then theoremCount := theoremCount + 1
  unless count > 0 ∧ theoremCount > 0 ∧ modules > 0 do
    throwError "the project audit was empty"
  logInfo m!"Checked {count} local declarations ({theoremCount} theorem declarations) from {modules} modules."
  logInfo "Transitive axiom allowlist passed. No local axioms or unsafe declarations."

